/- Mean length of the parent list. -/
import FH.J14_Sample
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J14
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}


def rate (P₀ : Params) (c : DConst) (C : ℝ) :=
  |bill P₀ c| + |c.Mp| + |C| + 1

lemma rate_low (P₀ : Params) (c : DConst) (C : ℝ) : 1 ≤ rate P₀ c C :=
  le_add_of_nonneg_left (by positivity)

lemma Sample.one (h : Sample P₀ c S Q a b lam C) : 1 ≤ Q.vol :=
  h.low.trans (mul_le_of_le_one_left (F8.volume_nn Q) (pow_le_one₀ h.ap.le h.au))

lemma Sample.vol (h : Sample P₀ c S Q a b lam C) : Q.vol = Q.s^3 := by
  simp only [Box.vol,h.cube.s1,h.cube.s2,h.cube.s3]
  ring

lemma Sample.size (h : Sample P₀ c S Q a b lam C) : 1 ≤ Q.s :=
  h.len.trans_eq h.cube.s3

lemma Sample.num (h : Sample P₀ c S Q a b lam C) :
    bill P₀ c * Q.vol ≤ rate P₀ c C * Q.vol +
      (S.P.p * Q.vol - C*(a^2*Q.vol)) := by
  have p := zero_le_one.trans h.one
  have h₁ := mul_le_of_le_one_left p (pow_le_one₀ h.ap.le h.au (n:=2))
  have h₂ : bill P₀ c + C - S.P.p ≤ rate P₀ c C := by
    unfold rate
    linarith [h.ok.pr,neg_le_abs S.P.p,le_abs_self (bill P₀ c),le_abs_self C,le_abs_self c.Mp]
  linarith only [mul_le_mul_of_nonneg_left h₁ h.price,mul_le_mul_of_nonneg_right h₂ p]

def length (ℓ : List Ev) := er ℓ.length

lemma Sample.mean (h : Sample P₀ c S Q a b lam C) :
    hist S b Q lam length ≤ er (2 * (rate P₀ c C * Q.s^3)) * Zfree S b .open_ Q lam := by
  obtain ⟨Φ,sup⟩ := h.rep
  have h1 := one_le_mul_of_one_le_of_one_le (rate_low P₀ c C) h.one
  rw [← h.vol]
  refine exp_to_first sup (zero_le_one.trans h1) (t:=1) (by rwa [one_mul])
    (fun ℓ => ℓ.length) ?_
  simp only [one_mul]
  refine (activity h.ok h.pos sup h.tilt h.len lam).trans
    (le_trans ?_ (mul_le_mul_left' h.mass _))
  rw [er_exp]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h.num)

end FH.J14
#print axioms FH.J14.Sample.mean
