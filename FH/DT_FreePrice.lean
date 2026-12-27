/-
Uniform pressure on ordinary boxes yields the checkerboard input on every leaf, with the field scale retained.
-/
import FH.DT_FreeResolve
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}
variable {a D Cp Cb M H r w0 σ : ℝ}

def Extent (Q : Box) (w : ℝ) : Prop := w ≤ Q.L1 ∧ w ≤ Q.L2 ∧ w ≤ Q.len

def Price (z : State) (a D Cp : ℝ) : Prop :=
  ∀ w : ℝ, 1 ≤ w → w ≤ D → ∀ b : V3_D, n3 b ≤ 1 →
  ∀ Q : Box, Extent Q w → ∀ lam, Unrestricted 16 Q lam →
    Zfree z b .open_ Q lam ≤ er (Real.exp
      ((z.P.p + Cp * (a ^ 2 + n3 b ^ 2 + w ^ (-1+z.P.σ))) * Q.vol))

theorem domain_data (h : PieceDomain k Q) (hk : 1 ≤ k) :
    (1 ≤ Q.s ∧ Q.s ≤ k) ∧ Extent Q Q.s ∧ Q.vol = Q.s^3 := by
  have hs : 1 ≤ Q.s := by rw [← domain_dur h]; exact domain_len h
  rcases h with h | ⟨w,hw,r,b⟩
  · rw [h.2.1,h.1]
    have hv := h.1
    rw [Box.vol,h.2.2,mul_one] at hv
    have hu : Q.L1 * Q.L2 = 1 := by exact_mod_cast hv
    have h1 : 1 ≤ Q.L1 := Nat.pos_of_ne_zero (fun e => by simp [e] at hu)
    have h2 : 1 ≤ Q.L2 := Nat.pos_of_ne_zero (fun e => by simp [e] at hu)
    exact ⟨⟨le_rfl,Nat.one_le_cast.mpr hk⟩,⟨Nat.one_le_cast.mpr h1,
      Nat.one_le_cast.mpr h2,h.2.2.ge⟩,by norm_num⟩
  · have e : (Q.L1 : ℝ) = Q.s := r.2.2.1.trans r.2.1.symm
    have f : (Q.L2 : ℝ) = Q.s := by rw [← r.1.2.1,e]
    exact ⟨⟨hs,b⟩,⟨e.ge,f.ge,r.1.2.2.2.ge⟩,by rw [Box.vol,e,f,r.1.2.2.2]; ring⟩

def drift (σ w : ℝ) := w ^ (σ-1)
def adjust (Cp a j : ℝ) := Cp * (1+a^2 / j)

theorem drift_pos (σ : ℝ) (h : 0 < r) : 0 < drift σ r :=
  Real.rpow_pos_of_pos h _

theorem adjusted (Cp a : ℝ) (hr : 0 < r) :
    adjust Cp a r * r = Cp * (a^2+r) := by
  unfold adjust
  field_simp
  ring

theorem adjust_nn (hp : 0 ≤ Cp) (a : ℝ) (hr : 0 ≤ r) : 0 ≤ adjust Cp a r := by
  unfold adjust
  positivity

theorem drift_cube (σ : ℝ) (h : 0 < r) :
    drift σ r * r^3 = r ^ (2+σ) := by
  rw [drift, show (2:ℝ)+σ = σ-1+3 by ring,Real.rpow_add h]
  norm_num

theorem adjust_le (hp : 0 ≤ Cp) (a : ℝ) (hr : 0 < r) (hb : r ≤ w0) :
    Cp * (a^2+w0) ≤ adjust Cp a r * w0 := by
  have h : Cp ≤ adjust Cp a r := by
    unfold adjust
    exact le_mul_of_one_le_right hp (le_add_of_nonneg_right (by positivity))
  linarith [adjusted Cp a hr, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hb)]

theorem leaf_price (h : Price z a D Cp) (hp : 0 ≤ Cp) (hσ : z.P.σ ≤ 1)
    (hk : 1 ≤ k) (hd : (k:ℝ) ≤ D) :
    Cubic z k 16 Cp (adjust Cp a (drift z.P.σ k)) := by
  intro Q b r hb
  obtain ⟨⟨ho,hk'⟩,ex,hv⟩ := domain_data r hk
  have hx := h Q.s ho (hk'.trans hd) b hb Q ex
  have hs : 0 < Q.s := lt_of_lt_of_le zero_lt_one ho
  have hq : drift z.P.σ k ≤ drift z.P.σ Q.s :=
    Real.rpow_le_rpow_of_nonpos hs hk' (by linarith)
  have hy := adjust_le hp a (drift_pos z.P.σ (hs.trans_le hk')) hq
  have hw := mul_le_mul_of_nonneg_right hy (show 0 ≤ Q.s^3 by positivity)
  rw [mul_assoc (adjust _ _ _),drift_cube _ hs] at hw
  unfold openSup
  refine iSup₂_le fun lam wall => FH.K.up_iff.mpr ((hx lam wall).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,hv, show -(1:ℝ)+z.P.σ = z.P.σ-1 by ring]
  unfold drift at *
  linarith


theorem doubled (h : Price z a D Cp) (hp : 0 ≤ Cp)
    (hk : 1 ≤ k) (hd : (k:ℝ) ≤ D) (hQ : Extent Q k) (wall : Unrestricted 16 Q lam)
    (hb : n3 b ≤ Cb*a) (hb' : n3 b ≤ 1/2) (hH : Cp*(1+4*Cb^2) ≤ H) :
    Zfree z ((2:ℝ) • b) .open_ Q lam ≤
      er (Real.exp (z.P.p*Q.vol + H*((a^2+drift z.P.σ k)*Q.vol))) := by
  have ht : n3 ((2:ℝ) • b) ≤ 1 := by
    rw [n3_smul (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  apply le_trans (h k (Nat.one_le_cast.mpr hk) hd _ ht Q hQ lam wall)
  apply ENNReal.ofReal_le_ofReal
  have hs : n3 b ^ 2 ≤ (Cb*a)^2 := by
    have h0 : 0 ≤ n3 b := Real.sqrt_nonneg _
    exact pow_le_pow_left₀ h0 hb _
  have hr := drift_pos z.P.σ (show (0:ℝ) < k by exact_mod_cast hk)
  have hv : 0 ≤ Q.vol := by have := Q.hlen; unfold Box.vol; positivity
  rw [Real.exp_le_exp, n3_smul (by norm_num : (0:ℝ) ≤ 2),show -(1:ℝ)+z.P.σ = z.P.σ-1 by ring,
    ← show drift z.P.σ k = (k:ℝ)^(z.P.σ-1) by rfl, add_mul, ← mul_assoc H]
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ?_ hv)
  apply le_trans _ (mul_le_mul_of_nonneg_right hH (by positivity))
  rw [mul_assoc Cp]
  apply mul_le_mul_of_nonneg_left _ hp
  linarith [show 0 ≤ Cb^2 * drift z.P.σ k by positivity]

end Free
end FH.DT
#print axioms FH.DT.Free.leaf_price
#print axioms FH.DT.Free.doubled

