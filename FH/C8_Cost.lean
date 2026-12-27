/-
A shell can be priced by the infimum of its piece products. No measurability of an optimizing schedule is used.
-/
import FH.C8_Outer
import FH.QF_Glue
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
variable {J : Type} [Fintype J] {B : Option J → Box} {T₀ : Set ℝ} {lev : Option J → ℕ}
  {Q : Box} {d : CoreDatum} {ts : Fin d.n → ℝ} {S : State} {e : Ext} {lam : Record}
  {W : ℝ → Word} {M : ℕ} {p : Fin M → FreeEvent} {Sl : Set (Fin M → ℝ)}
  {b c s L : ℝ}

def extra (S : State) (e : Ext) (Q Qc : Box) (lam : Record)
    (d : CoreDatum) (ts : Fin d.n → ℝ) (Y : ℝ≥0∞) : Prop :=
  Y * mass S Qc d ts ≤ rest S e Q Qc lam (lst ts (moves d))

def value (S : State) (B : Option J → Box) (r : J → (Fin M → ℝ) → Record)
    (Sl : Set (Fin M → ℝ)) := ⨅ t ∈ Sl, ∏ j, Zfree S 0 .open_ (B (some j)) (r j t)

def shellRc (B : Option J → Box) (lam : Record) (W : ℝ → Word)
    (d : CoreDatum) (ts : Fin d.n → ℝ) (p : Fin M → FreeEvent) (j : J) (t : Fin M → ℝ) :=
  endpoints W lam (lst ts (moves d) ++ lst t p) (B (some j))

def pay (L : ℝ) (Y : ℝ≥0∞) := er (Real.exp (-L)) * Y

theorem fee (hP : PotOk S.P S.Φ) (hs : 1 ≤ s)
    (hb : (((∑ i, (bdC (B i)).card : ℕ)):ℝ) ≤ b * s^2)
    (hc : (M:ℝ) ≤ c * s^2) (hL : Eg S.P.τ b c * (s^2 * (1 + Real.log s)^2) ≤ L)
    (hvl : er (((s^6)⁻¹)^M) ≤ volume Sl)
    (n : ℕ) (Y Z : ℝ≥0∞) :
    pay L Y * (er ((S.P.τ / 2) ^ n) * Z) ≤
    er (Real.exp (-loss S Finset.univ B)) * er ((S.P.τ / 2) ^ (n + M)) *
      (Z * Y) * volume Sl := by
  have hτ := S.P.hτ
  have h := gl_exp (X := 0) hs hτ hP.small hb hc
  rw [zero_sub, Real.exp_zero, mul_one] at h
  have he : er (Real.exp (-L)) ≤ er (Real.exp (-loss S Finset.univ B)) *
      er ((S.P.τ / 2) ^ M) * volume Sl := by
    refine le_trans (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr (neg_le_neg hL)).trans h)) ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left' hvl _
  rw [pow_add, ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right' (mul_le_mul_right' he _) _).trans (le_of_eq ?_)
  ac_rfl

theorem extra_of (T : Lay Finset.univ B Q T₀ lev) (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ)
    (hE : Supp S.Φ) (he : e.ok Q lam)
    (w0 : ∀ x ∈ Q.sites, W Q.t0 x = lam.wlo x) (w1 : ∀ x ∈ Q.sites, W Q.t1 x = lam.whi x)
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ∉ T₀)
    (hd : d.Ok (B none)) (h : WellFormed (B none) (d.rcd ts))
    (ha : ∀ a ∈ lam.acts, ¬ inB (B none) a)
    (lo : ∀ x ∈ (B none).sites, W (B none).t0 x = d.wlo x)
    (hi : ∀ x ∈ (B none).sites, W (B none).t1 x = d.whi x)
    (a : StrictMono ts) (hk : ∀ i, passes Finset.univ B Q T₀ (ts i) (moves d i))
    (hSl : MeasurableSet Sl)
    (hp : ∀ t ∈ Sl, StrictMono t ∧ ∀ j, passes Finset.univ B Q T₀ (t j) (p j) ∧
      ¬ Kc (B none) (t j) (p j) ∧ ∀ i, t j ≠ ts i)
    (hs : 1 ≤ s) (hb : (((∑ i, (bdC (B i)).card : ℕ)):ℝ) ≤ b * s^2)
    (hc : (M:ℝ) ≤ c * s^2) (hL : Eg S.P.τ b c * (s^2 * (1 + Real.log s)^2) ≤ L)
    (hvl : er (((s^6)⁻¹)^M) ≤ volume Sl) :
    extra S e Q (B none) lam d ts (pay L (value S B (shellRc B lam W d ts p) Sl)) := by
  refine (fee hP hs hb hc hL hvl d.n _ _).trans
    (split T (Finset.mem_univ none) hP hM hE w0 w1 hU he a hk p hSl hp _ ?_)
  intro t ht
  rw [Fintype.prod_option,z_core hP hd h ha lo hi
    ((lst_forall (p := fun y => ¬ Kc (B none) y.1 y.2)).2 fun j => ((hp t ht).2 j).2.1)]
  refine mul_le_mul_left' ?_ _
  unfold value
  refine iInf_le_of_le t ?_
  exact iInf_le_of_le ht le_rfl
end FH.C8
#print axioms FH.C8.extra_of
