/-
The ordinary increment estimate at arbitrary marks uses the same history and
torus chart as at no marks. All bounds are uniform in the inserted list.
-/
import FH.Plus_Induction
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
theorem inc_torus_marks (mk : FHG.Marks)
    (hc : 𝐜.Ok) (h1 : 1 ≤ q.R₀)
    {n i : ℕ} [NeZero n] {ok : Finset (RC n n) → Finset (MkB n n) → Prop}
    (p₀ : FH.R6.Pre5 (mGB n n) ok agB 𝐜 q.R₀ i
      (FH.R6.stB D b cst F q μ m n n H0 g i).1 (FH.R6.stB D b cst F q μ m n n H0 g i).2)
    (p₁ : FH.R6.Pre5 (mGB n n) ok agB 𝐜 q.R₀ (i+1)
      (FH.R6.stB D b cst F q μ m n n H0 g (i+1)).1 (FH.R6.stB D b cst F q μ m n n H0 g (i+1)).2)
    (hn : 1 + (n : ℝ) ≤ 211 * 𝐜.ϱ * 𝐜.Rj q.R₀ i)
    (ω : History) (z : Cell) (T : Finset (Finset Cell)) (ht : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |FH.R6.prefTB D b cst F q μ m n n (i+1) Y g X ω mk -
      FH.R6.prefTB D b cst F q μ m n n i Y g X ω mk| ≤
      charge 𝐜 * (xj 𝐜 q.R₀ i * 𝐜.Rj q.R₀ i ^ 12) := by
  let β : Finset Cell → ℝ := fun X => if fits n n X then
    (FH.R6.AB D b cst F q μ m n n H0 g i (img n n X)).toReal else 0
  have ha (X : Finset Cell) : |FH.R6.prefTB D b cst F q μ m n n (i+1) Y g X ω mk -
      FH.R6.prefTB D b cst F q μ m n n i Y g X ω mk| ≤ β X := by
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


namespace Data
variable {s : Data}
theorem Valid.inc_marks (mk : FHG.Marks) (hv : s.Valid) (prev : ∀ j < k, s.Good j) :
    Steps s.c s.q.R₀ (fun i X w _ => s.Φ i X w mk) k := by
  intro i hi ω z T ht
  let n := sid (s.R (i + 1))
  obtain ⟨hn,he⟩ := sid_ge (s.R (i+1))
  have hp : s.Period (i+1) n n := ⟨he,he,hn,hn⟩
  have hp' := hp.lower hv (Nat.le_succ i)
  have p₀ := hv.prior hp' FHG.Fld.zero.hor (fun j hj => prev j (by omega))
  have p₁ := hv.prior hp FHG.Fld.zero.hor (fun j hj => prev j (by omega))
  dsimp only
  rw [← hv.rep _ _ _ hp, ← hv.rep _ _ _ hp']
  have h := inc_torus_marks mk (cst:=narrow s.cst (s.A + 1))
    (thin_ok hv.hc hv.hA) hv.h1 (pre_narrow p₀) (pre_narrow p₁)
    (sid_bound hv.hc hv.h1 i) ω z T ht
  rw [prefTB_narrow,prefTB_narrow] at h
  exact h


theorem Valid.through (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (mk : FHG.Marks) (ω : History) (z : Cell) (T : Finset (Finset Cell))
    (ht : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |s.Φ k X ω mk| ≤ 1 / 40 :=
  through_cell (Φ:=fun i X w _ => s.Φ i X w mk) hv.hc hv.h1 hv.ho
    (fun _ _ => FH.R6.prefB_zero ..) (hv.inc_marks mk prev) ω z T ht

end Data
end FH.R6.CN
#print axioms FH.R6.CN.Data.Valid.through
