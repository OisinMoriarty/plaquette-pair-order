/-
The prefix increment for every ordinary input uses the very same prefB
as the unrestricted model. No support restriction is put on that input.
-/
import FH.Clip_NP_Inset_Eval
import FH.Clip_NP_Inset_Fibre
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part FH.RiskH.NP.General FH.RiskH.General Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}

open FH.HI
local notation "Y" => FHG.Fld.zero
local notation "H0" => FHG.Fld.zero.hor

theorem torus (hv : s.Valid) {n : ℕ} [NeZero n] (hp : s.Period (k+1) n n)
    (prev : ∀ j < k+1, General.Good s j) (hn : 1 + (n : ℝ) ≤ 211 * s.c.ϱ * s.R k)
    (ω : History) (z : Cell) (T : Finset (Finset Cell)) (ht : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |s.ΦT n n (k+1) X ω [] - s.ΦT n n k X ω []| ≤
      charge s.c * (xj s.c s.q.R₀ k * s.R k ^ 12) := by
  let β : Finset Cell → ℝ := fun X => if fits n n X then
    (budget s n n H0 k (img n n X)).toReal else 0
  have ha (X : Finset Cell) : |s.ΦT n n (k+1) X ω [] - s.ΦT n n k X ω []| ≤ β X := by
    unfold Data.ΦT FH.R6.prefTB β
    by_cases h0 : s.g = 0 ∧ pinIn X ω
    · rw [if_pos h0,if_pos h0,sub_self,abs_zero]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [if_neg h0,if_neg h0]
    by_cases hf : fits n n X
    · rw [if_pos hf,if_pos hf,if_pos hf]
      exact valB_diff hv hp prev (cx_zero_le (thin_ok hv.hc hv.hA) hv.h1 _) hf _
        (fun p => h0 ⟨p.1,General.pin_shift _ _ p.2⟩) _
    · rw [if_neg hf,if_neg hf,if_neg hf,sub_self,abs_zero]
  have hb : ∑ X ∈ T, (1 + (FH.cdiam X : ℝ)) ^ 6 * β X ≤
      4 * (1 + (n:ℝ)) ^ 12 * xj s.c s.q.R₀ k :=
    fibre (prior hv hp H0 false prev) (xj0 hv.hc hv.h1 k) le_rfl le_rfl z T ht
  refine le_trans (Finset.sum_le_sum fun X _ => (ha X).trans ?_) (hb.trans ?_)
  · exact le_mul_of_one_le_left ((abs_nonneg _).trans (ha X)) (one_le_pow₀ (by simp))
  calc
    _ ≤ 4 * (211 * s.c.ϱ * s.R k) ^ 12 * xj s.c s.q.R₀ k := by
      have := xj0 hv.hc hv.h1 k
      gcongr
    _ = _ := by unfold charge; ring

theorem inc (hv : s.Valid) (prev : ∀ j < k, General.Good s j) :
    Steps s.c s.q.R₀ s.Φ k := by
  intro i hi ω z T ht
  let n := sid (s.R (i+1))
  obtain ⟨hn,he⟩ := sid_ge (s.R (i+1))
  have hp : s.Period (i+1) n n := ⟨he,he,hn,hn⟩
  rw [← hv.rep _ _ _ hp,← hv.rep _ _ _ (hp.lower hv (Nat.le_succ i))]
  exact torus hv hp (fun j hj => prev j (by omega)) (sid_bound hv.hc hv.h1 i) ω z T ht

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.inc
