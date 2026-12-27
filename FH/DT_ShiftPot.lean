/-
Only the cells seen by the changed entries contribute to the potential difference.
-/
import FH.DT_Touch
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

open Classical FHG
variable {m n : ℕ} {w : Word} {ts us : Fin n → ℝ} {ev : Fin n → FreeEvent} {T : Finset (Fin n)}

open FH.P FH.BR
theorem phi_diff {ε : ℝ} {Φ : MPot} (pf : FHG.PotOkM ε Φ)
    (m : ℕ) (w : Word) (l l' : List Timed) (H : Finset Cell)
    (ha : ∀ X : Finset Cell, (∀ z ∈ X, z ∉ H) → AgreeOn X (liftH m m w l) (liftH m m w l')) :
    PhiT Φ m m w l [] - PhiT Φ m m w l' [] ≤ 2 * (H.card * ε) := by
  have s := fun l => sum_ok pf (tcells m m) (liftH m m w l) (liftM m m []) _ (cT_le m m)
    (fun Y _ h0 => cT_mem m m Y h0)
  obtain ⟨β,b,i⟩ := pf.norm
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b X (liftH m m w l) [])
  obtain ⟨sr,br⟩ : Summable (hit H β) ∧ ∑' X, hit H β X ≤ H.card * ε := supp_sum b0 i H
  rw [PhiT_eq,PhiT_eq,← (s l).tsum_sub (s l')]
  refine le_trans (b := ∑' X, 2 * hit H β X)
    (((s l).sub (s l')).tsum_le_tsum ?_ (sr.mul_left _)) ?_
  · intro X
    change cT m m X * Φ X _ _ - cT m m X * Φ X _ _ ≤ 2 * hit H β X
    rw [← mul_sub]
    unfold hit
    split_ifs with h
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (cT_le _ _ _)).trans ?_
      exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (b _ _ _) (b _ _ _))
    · rw [pf.reads X _ _ _ _ (ha X (fun z hz e => h ⟨z,e,hz⟩)) rfl,sub_self,mul_zero,mul_zero]
  · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left br (by norm_num)

def costTime : ℝ := 2 * pcost
theorem costTime_nn : 0 ≤ costTime := by unfold costTime; exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)

theorem tor_diff {ε : ℝ} {Φp : State → ℕ → MPot} {S : State}
    (pf : FHG.PotOkM ε (Φp S m)) (hm : 2 ≤ m)
    (r : Retime m ts us T) (D : Dt m m (wp m w) ts ev) (D' : Dt m m (wp m w) us ev) (mv : ∀ i, Mv m (ev i)) :
    tor Φp S m ⟨w,(tH w ts ev).timed m⟩ - tor Φp S m ⟨w,(tH w us ev).timed m⟩ ≤
      costTime * T.card := by
  rw [tor_eq _ _ hm _ D.mono mv,tor_eq _ _ hm _ D'.mono mv]
  refine (phi_diff pf m (wp m w) _ _ (hitT m ts ev T)
    (fun _ => retime_agree r D hm D')).trans ?_
  have k : ((hitT m ts ev T).card:ℝ) ≤ (T.card:ℝ) * pcost := by exact_mod_cast hitT_card
  rw [costTime,mul_assoc,mul_comm (pcost:ℝ)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (Nat.cast_nonneg _) pf.small).trans k) (by norm_num)

end FH.DT
#print axioms FH.DT.tor_diff
