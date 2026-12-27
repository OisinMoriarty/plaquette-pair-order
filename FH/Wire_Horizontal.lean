/-
Route the integer change by a minimum flow, using precisely the sum of
absolute current magnitudes. An absent bond incurs no null tether.
-/
import FH.Wire_Flow
import FH.Wire_Tree
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

open FH.P
variable {X : Finset (Sl d)} {j : Fin J}

def atN (j : Fin J) (x : Sl d) : ℤ →+ MapQ d J where
  toFun c := atV (.ps x j) (c,0)
  map_zero' := map_zero _
  map_add' c f := by rw [← map_add];simp

omit [NeZero d] [NeZero J] in
theorem one_sum (j : Fin J) (x : Sl d) (n : ℤ) (hn : n ≠ 0 → x ∈ X) :
    (∑ y ∈ X, atN j y (if x = y then n else 0)) = atN j x n := by
  by_cases hz : n = 0
  · simp [hz]
  simp [apply_ite (atN j _),Finset.sum_ite_eq,hn hz]

omit [NeZero d] [NeZero J] in
theorem net_sum {φ : Bd (FHG.tor d) → ℤ} (hi : internal X φ) (j : Fin J) :
    (∑ e : Bd (FHG.tor d), (atN (d:=d) j (bsn e) (φ e) - atN (d:=d) j (bfs e) (φ e))) = ∑ x ∈ X, atN j x (dv φ x) := by
  have ht (x : Sl d) : dv φ x =
      (∑ e : Bd (FHG.tor d), if (bsn e : Sl d) = x then φ e else 0) -
      (∑ e : Bd (FHG.tor d), if (bfs e : Sl d) = x then φ e else 0) := by unfold dv;congr!
  simp only [ht,map_sub,map_sum,Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm (s:=X)]
    refine Finset.sum_congr rfl fun (e: Bd (FHG.tor d)) _ => ((one_sum (d:=d) j (bsn e) _ (fun hn => (hi e hn).2)).symm.trans ?_)
    congr!
  · rw [Finset.sum_comm (s:=X)]
    refine Finset.sum_congr rfl fun (e: Bd (FHG.tor d)) _ => ((one_sum (d:=d) j (bfs e) _ (fun hn => (hi e hn).1)).symm.trans ?_)
    congr!

theorem particle {φ : Bd (FHG.tor d) → ℤ} (hi : internal X φ)
    (hG : ∀ x ∈ X, MkB.ps x j ∈ G) :
    Route G ∅ (∑ x ∈ X, atN j x (dv φ x)) (mass φ) := by
  rw [← net_sum hi]
  refine route_cost (K:=fun e => (φ e).natAbs) fun e _ => ?_
  by_cases hz : φ e = 0
  · simpa [hz] using zero_route G
  have hl := (hi e hz).1
  have hr := (hi e hz).2
  have h := route_one (hG _ hl) (hG _ hr)
    (.cross _ _ j (FH.PE.nbS_e e)) (φ e,0) (Finset.empty_subset _)
  exact h.convert (Finset.empty_subset _) rfl (max_le (by simp;omega) le_rfl)
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.particle

