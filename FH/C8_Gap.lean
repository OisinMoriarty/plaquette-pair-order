/-
A quantitative exceptional set independent of the inner datum. All the bounds use only the nominal side, the fixed constants and the given mesh.
-/
import FH.C8_Scale
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {Pal : Palette} {lam : Record} {v : Face → ℝ} {c₁ θ : ℝ}
def delta (s : ℝ) : ℝ := (s^6)⁻¹
def exc (P : Params) (Q : Box) (lam : Record) (k : ℕ) :=
  excluded Q lam k (dep P Q k) (delta Q.s)

structure Fine (P : Params) (c : DConst) (Q : Box) (k : ℕ) : Prop where
  near : Near c Q
  d1 : D1 P c
  large : 2 * P.B * (c.k₀ + 1) ≤ size Q k
  hk : 5 ≤ k

namespace Fine
variable (g : Fine P c Q k)
include g

theorem b8 : (8192 : ℝ) ≤ P.B := B8 g.d1
theorem k0 : 1024 ≤ c.k₀ := by
  have := g.d1.cPb
  norm_num [b₀] at this
  linarith [g.b8,g.d1.k0]
theorem bpos : 0 < P.B := by exact_mod_cast (show (0:ℝ)<P.B by linarith [g.b8])
theorem wide : 32 * c.k₀ ≤ size Q k := by nlinarith [g.large,g.k0,g.b8]
theorem bs : (P.B:ℝ) ≤ size Q k := by nlinarith [g.large,g.k0,g.b8]
theorem last : lastLevel P.B Q.s = k + dep P Q k := levels g.bpos g.bs
theorem uq : (P.B:ℝ) ≤ unit P Q k ∧ unit P Q k < 2 * P.B := by
  rw [unit,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  exact lvl g.b8 g.bs
theorem root : NQ Q c.k₀ (lastLevel P.B Q.s) (unit P Q k) := by
  have n := g.near
  refine ⟨n.1,n.2.1.trans (min_le_left _ _),n.2.2.1.trans (min_le_left _ _),
    n.2.2.2.trans (min_le_left _ _),?_,?_,g.b8.trans g.uq.1⟩
  · have hx : size Q k < 2 * P.B * 2 ^ dep P Q k := (lvl g.b8 g.bs).2
    have hn : (0:ℝ) < 2 * P.B := by linarith [g.b8]
    have := (mul_lt_mul_iff_right₀ hn).mp (g.large.trans_lt hx)
    rw [g.last]
    exact le_trans (by linarith : c.k₀ ≤ 2 ^ dep P Q k) (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [g.last,unit,size,pow_add];field_simp
theorem one : 1 ≤ Q.s := by
  have e := (le_div_iff₀ (by positivity : (0:ℝ)<2^k)).mp (g.b8.trans g.bs)
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
theorem limit : (2:ℝ) ^ lastLevel P.B Q.s ≤ Q.s := by
  have e : (P.B:ℝ) * 2 ^ lastLevel P.B Q.s ≤ Q.s :=
    (lvl g.b8 (g.bs.trans (div_le_self (by linarith [g.one]) (one_le_pow₀ (by norm_num))))).1
  nlinarith [g.b8,show (0:ℝ) < 2 ^ lastLevel P.B Q.s by positivity]
theorem dep_limit : (2:ℝ) ^ dep P Q k ≤ Q.s := by
  refine le_trans ?_ g.limit
  rw [g.last]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
theorem act (hR : Regular Pal P Q lam v) (hv : ∀ f, |v f| * (2 * P.B) ^ 2 ≤ 1) :
    (lam.acts.length:ℝ) ≤ 28 * Q.s ^ 2 := by
  refine (acts_n g.root rfl hR fun f => le_trans ?_ (hv f)).trans ?_
  · have := g.b8.trans g.uq.1
    have := g.uq.2
    gcongr
  · gcongr; exact g.limit

theorem ex (hR : Regular Pal P Q lam v) (hv : ∀ f, |v f| * (2 * P.B) ^ 2 ≤ 1)
    (hs : 112 * ((2:ℝ) ^ k + 1) ^ 2 < c₁ * Q.s ^ 2) :
    volume (exc P Q lam k) < er c₁ := by
  have h0 : 0 < Q.s := by linarith [g.one]
  have hδ : 0 ≤ delta Q.s := by unfold delta;positivity
  refine (excluded_m Q lam k (dep P Q k) hδ).trans_lt ?_
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  have h2 : (2:ℝ) ^ dep P Q k + 1 ≤ 2 * Q.s := by linarith [g.one,g.dep_limit]
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity))
    (g.act hR hv) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left g.dep_limit (by positivity)) (by positivity) (by positivity)) ?_
  rw [delta]
  field_simp
  linarith
theorem mesh (h : Fit c Q V k) : Mesh P c Q V k :=
  ⟨h,g.d1,by rw [size,← h.same];exact g.large⟩
theorem ends (fit : Pal.Fits P.B) (hR : Regular Pal P Q lam v) (hd : delta Q.s ≤ Pal.gap) :
    ∀ b ∈ lam.acts, delta Q.s ≤ |b.t - Q.t0| ∧ delta Q.s ≤ |b.t - Q.t1| := by
  intro b hb
  have hf : Pal.lo Pal.N ≤ unit P Q k - 257 :=
    fit.trans (by linarith [g.uq.1,g.b8])
  have H := edge g.root rfl hR hf hb
  exact ⟨hd.trans H.1,hd.trans H.2⟩
end Fine
end FH.C8
#print axioms FH.C8.Fine.ex

