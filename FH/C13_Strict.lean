/-
Control of the boundary strip and strict cells for a torus, with no side alignment requirement.
-/
import FH.C13_SeamClean
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FHG FH.RiskC
variable {L Ml : List Ev}

theorem tor_bd (hd : 2 ≤ d) : ((bd (tbox d d)).card:ℝ) ≤ 240000*(d:ℝ)^2 := by
  have pos : 0 < d := by omega
  have p : 1 ≤ (tbox d d).len := by
    simp only [tbox,if_pos pos];exact_mod_cast pos
  have u := bdC_card p
  simp only [FH.B.bArea,tbox,if_pos pos] at u
  have m : ((bd (tbox d d)).card:ℝ) ≤ 4913*(bdC (tbox d d)).card := by
    exact_mod_cast bd_size (tbox d d)
  simp only [tbox,if_pos pos] at m ⊢
  linarith [sq_nonneg (d:ℝ)]

theorem tor_str (hd : 2 ≤ d) (hc : FH.B.Conn X) (meet : hits (tcells d d) X)
    (off : ¬hits (bd (tbox d d) ∪ mask [] ts ev) X) : Str (tbox d d) X := by
  have z0 : (tbox d d).t0 = 0 := rfl
  have z1 : (tbox d d).t1 = d := by simp [tbox, Box.t1,show 0 < d by omega]
  have cmt : ∀ z : Cell, z ∈ tcells d d → cm (tbox d d) z := by
    intro z hz
    rw [tcells,Finset.mem_product,Finset.mem_Ico] at hz
    rw [cm,z0,z1]
    have t : (0:ℝ) ≤ z.2 := by exact_mod_cast hz.2.1
    exact ⟨hz.1,by linarith,by exact_mod_cast hz.2.2⟩
  obtain ⟨z,hz,hx⟩ := meet
  have e : ∀ y ∈ X, y ∉ bdC (tbox d d) := fun y k h =>
    off ⟨y,Finset.mem_union_left _ (covered h),k⟩
  exact cm_str (cm_all hc e hx (cmt z hz)) e

theorem tor_blocks (hd : 2 ≤ d) :
    (((bd (tbox d d) ∪ mask [] ts ev).card:ℝ)) ≤
      240000*(d:ℝ)^2 + (FHG.nPins ⟨n,ts,ev⟩:ℝ) := by
  have hm : (mask [] ts ev).card ≤ FHG.nPins ⟨n,ts,ev⟩ := by
    simpa using (mask_size (pres:=[]) (ts:=ts) (ev:=ev))
  have h := (Finset.card_union_le (bd (tbox d d)) (mask [] ts ev)).trans (Nat.add_le_add_left hm _)
  exact le_trans (by exact_mod_cast h : (((bd (tbox d d) ∪ mask [] ts ev).card:ℝ)) ≤
    (bd (tbox d d)).card + (FHG.nPins ⟨n,ts,ev⟩:ℝ)) (add_le_add (tor_bd hd) le_rfl)
end FH.C13
