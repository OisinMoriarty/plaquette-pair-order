/- Total crossing/word measure, without a kernel. No cap on the
   number of crossing times is used. -/
import FH.J8_Label
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR
local notation "er" => ENNReal.ofReal
variable {Q : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
variable {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}

open HX.Cu HX.Sh

def raw (P : Params) (Q : Box) (n : ℕ) : ℝ≥0∞ :=
  er ((P.τ/2)^n) * volume (simplex Q n)

def fee (P : Params) (Q : Box) : ℝ :=
  16 * Q.sites.card + 768 * ((Q.L1 : ℝ) + Q.L2) * P.τ * Q.len

lemma mark_price (P : Params) (Q : Box) :
    (∑' _ : Mark Q, er (P.τ/2)) ≤ er (768 * ((Q.L1 : ℝ) + Q.L2) * P.τ) := by
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  simp only [Mark, Fintype.card_prod,Fintype.card_fin,
    show Fintype.card Face = 6 from rfl, show Fintype.card Letter = 4 from rfl]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  exact le_of_eq (congrArg _ (by ring))

lemma raw_sum (P : Params) (Q : Box) :
    (∑' e : Labels Q, raw P Q e.2.1) ≤ er (Real.exp (fee P Q)) := by
  have hτ := P.hτ
  have h := Q.hlen
  have ht : Q.t0 < Q.t1 := by unfold Box.t1; linarith
  have ks := exp_sum (fun _ : Mark Q => er (P.τ/2)) ht (by positivity) (mark_price P Q) 1
  have he : Q.t1 - Q.t0 = Q.len := by unfold Box.t1; ring
  simp only [one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← ENNReal.ofReal_pow (show 0 ≤ P.τ/2 by positivity),setLIntegral_const,he] at ks
  rw [ENNReal.tsum_prod (f := fun (_ : Wd Q.sites) (m : Σ n, Fin n → Mark Q) => raw P Q m.1)]
  refine (Wd_sum _ _).trans ?_
  rw [ENNReal.tsum_sigma']
  refine (mul_le_mul_left' ks _).trans ?_
  unfold fee
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply mul_le_mul_right'
  rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  exact pow_le_pow_left₀ (zero_le _) (by
    have t := ENNReal.ofReal_le_ofReal (show (16:ℝ) ≤ Real.exp 16 by
      linarith [Real.add_one_le_exp (16:ℝ)])
    simpa using t) _

lemma finite_raw (P : Params)
    (inj : ∀ i ∈ F, ∀ j ∈ F, dat i = dat j → i = j)
    (ok : ∀ i ∈ F, (dat i).Ok Q) :
    (∑ i ∈ F, raw P Q (dat i).n) ≤ er (Real.exp (fee P Q)) := by
  let e : F → Labels Q := fun i => label (ok i i.2)
  have hi : Function.Injective e := by
    intro i j h
    exact Subtype.ext (inj i i.2 j j.2 (label_inj (ok i i.2) (ok j j.2) h))
  refine le_trans ?_ (raw_sum P Q)
  rw [← Finset.sum_attach F (fun i => raw P Q (dat i).n)]
  exact (tsum_fintype (fun i : F => raw P Q (dat i).n)).symm.le.trans
    (ENNReal.tsum_comp_le_tsum_of_injective hi (fun e => raw P Q e.2.1))

end FH.J8
#print axioms FH.J8.finite_raw
