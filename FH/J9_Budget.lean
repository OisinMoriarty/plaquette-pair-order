/- Vanishing relative costs at fixed j. The difference q - q_j is
   instead charged against the actual volume of the parent cube. -/
import FH.J9_Seq
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.DR FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {Ok : State → ℝ → Prop}
    {R : Run A P₀ c} {cper Cq : ℝ} {j k : ℕ} {z v : V3_D} {D δ : ℝ}


lemma small (s0 : 0 < P₀.σ) (g1 : 50 * P₀.σ < 1 - 2 * P₀.γ)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ D : ℝ in atTop, 4 * allowance P₀ D ≤ ε * TR P₀ D := by
  let y := 1 - 2 * P₀.γ - 3 * P₀.σ
  have hy : 0 < y := by unfold y; linarith
  filter_upwards [(tendsto_rpow_atTop hy).eventually_ge_atTop (4 / ε),
    eventually_gt_atTop 0] with D h1 h2
  rw [div_le_iff₀ he] at h1
  have e : TR P₀ D = D^y * allowance P₀ D := by
    unfold TR aR y allowance
    rw [← Real.rpow_natCast (D ^ (-P₀.γ)), ← Real.rpow_natCast D, ← Real.rpow_mul h2.le,
      ← Real.rpow_add h2, ← Real.rpow_add h2]; congr 1; push_cast; ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ allowance P₀ D by unfold allowance; positivity)]

lemma expenses (R : Run A P₀ c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, let S := R.S n; let D := R.D n
    J9.seam S.P.τ * D^2 + 5 ≤ ε * TR S.P D ∧
    ∀ d : ℝ, 0 < d → d ≤ D → 4 * allowance S.P d ≤ ε * TR S.P D := by
  obtain ⟨_,_,s0,g1⟩ := exps R
  filter_upwards [seam_ev R (J9.seam P₀.τ + 5) he,
    R.top.eventually (small s0 g1 he)] with n s x
  dsimp only
  constructor
  · rw [(R.ok n).same.τ]
    nlinarith only [s,R.one n]
  · intro d hd le
    unfold allowance TR aR at x ⊢
    rw [(R.ok n).same.σ, (R.ok n).same.γ]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd.le le (show 0 ≤ 2+3*P₀.σ by positivity)) (by norm_num)) x

def fee (j : ℕ) (δ : ℝ) := δ/100 * (ratio j)^3

lemma fee_pos (j : ℕ) (hd : 0 < δ) : 0 < J9.fee j δ := by
  have := ratio_pos j
  unfold J9.fee; positivity

lemma arithmetic {p a r g x y e s L : ℝ}
    (hd : 0 < δ) (hx : 0 ≤ x) (hxy : x ≤ 8*y)
    (g0 : r - δ/100 ≤ g)
    (e0 : e ≤ δ/100 * (a^2*y)) (s0 : s+5 ≤ e) (l0 : L ≤ e) :
    4 + ((p + a^2*r)*(x-y) + 26*e + s + L) + (p*y + a^2*y*(r-δ))
      ≤ p*x + a^2*x*(g-δ/100) - 1 := by
  linarith only [mul_le_mul_of_nonneg_left g0 (show 0 ≤ a^2*x by positivity),
    mul_le_mul_of_nonneg_left hxy (show 0 ≤ a^2*δ by positivity),
    show 0 ≤ a^2*δ*x by positivity,e0,s0,l0]

end FH.J9
#print axioms FH.J9.arithmetic
#print axioms FH.J9.expenses
