/-
The change of the ordinary prefix on a common torus. Absolute values are paid
before taking sums through a cell. This avoids any injectivity assumption on img.
-/
import FH.Plus_Change
import FH.Plus_Open
import FH.R6_MG
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R6.CN
open FH.C FH.HI FH.PA FH.PB Classical
open FHG (Fix3 Par)
variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m g A : ℝ}
variable {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool} {k : ℕ}


local notation "Y" => FHG.Fld.zero
local notation "H0" => FHG.Fld.zero.hor
local notation "𝐜" => cq cst F q

set_option maxHeartbeats 1000000 in
theorem inc_torus
    (hc : 𝐜.Ok) (h1 : 1 ≤ q.R₀)
    {n i : ℕ} [NeZero n] {ok : Finset (RC n n) → Finset (MkB n n) → Prop}
    (p₀ : FH.R6.Pre5 (mGB n n) ok agB 𝐜 q.R₀ i
      (FH.R6.stB D b cst F q μ m n n H0 g i).1 (FH.R6.stB D b cst F q μ m n n H0 g i).2)
    (p₁ : FH.R6.Pre5 (mGB n n) ok agB 𝐜 q.R₀ (i+1)
      (FH.R6.stB D b cst F q μ m n n H0 g (i+1)).1 (FH.R6.stB D b cst F q μ m n n H0 g (i+1)).2)
    (hn : 1 + (n : ℝ) ≤ 211 * 𝐜.ϱ * 𝐜.Rj q.R₀ i)
    (ω : History) (z : Cell) (T : Finset (Finset Cell)) (ht : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |FH.R6.prefTB D b cst F q μ m n n (i+1) Y g X ω [] -
      FH.R6.prefTB D b cst F q μ m n n i Y g X ω []| ≤
      charge 𝐜 * (xj 𝐜 q.R₀ i * 𝐜.Rj q.R₀ i ^ 12) := by
  let β : Finset Cell → ℝ := fun X => if fits n n X then
    (FH.R6.AB D b cst F q μ m n n H0 g i (img n n X)).toReal else 0
  have ha (X : Finset Cell) : |FH.R6.prefTB D b cst F q μ m n n (i+1) Y g X ω [] -
      FH.R6.prefTB D b cst F q μ m n n i Y g X ω []| ≤ β X := by
    unfold FH.R6.prefTB β
    by_cases h0 : g = 0 ∧ pinIn X ω
    · rw [if_pos h0,if_pos h0,sub_self,abs_zero]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [if_neg h0,if_neg h0]
    by_cases hf : fits n n X
    · rw [if_pos hf,if_pos hf,if_pos hf]
      exact FH.R6.valB_diff hc h1 p₀ p₁ (cx_zero_le hc h1 _) ((hf.1.image _).image _) _ _
    · rw [if_neg hf,if_neg hf,if_neg hf,sub_self,abs_zero]
  have hx := xj0 hc h1 i
  have hb : ∑ X ∈ T, (1 + (FH.cdiam X : ℝ)) ^ 6 * β X ≤
      4 * (1 + (n:ℝ)) ^ 12 * xj 𝐜 q.R₀ i :=
    FH.R6.fib_sum p₁ hx (n:=n) le_rfl le_rfl z T ht
  refine le_trans (Finset.sum_le_sum fun X _ => (ha X).trans ?_) (hb.trans ?_)
  · exact le_mul_of_one_le_left ((abs_nonneg _).trans (ha X)) (one_le_pow₀ (by simp))
  calc
    _ ≤ 4 * (211 * 𝐜.ϱ * 𝐜.Rj q.R₀ i) ^ 12 * xj 𝐜 q.R₀ i := by gcongr
    _ = _ := by unfold charge; ring

theorem sid_bound {c : Cst} (hc : c.Ok) {R₀ : ℝ} (h1 : 1 ≤ R₀) (i : ℕ) :
    1 + (sid (c.Rj R₀ (i + 1)) : ℝ) ≤ 211 * c.ϱ * c.Rj R₀ i := by
  have r := Rj1 hc h1 i
  have hρ := rh4 hc h1
  have hl : 1 ≤ c.ϱ * c.Rj R₀ i := one_le_mul_of_one_le_of_one_le (by linarith) r
  rw [Rj_succ' hc h1]
  have hn := Nat.ceil_lt_add_one (show 0 ≤ 100 * (c.ϱ * c.Rj R₀ i) by positivity)
  unfold sid
  push_cast
  linarith

end FH.R6.CN
#print axioms FH.R6.CN.inc_torus

