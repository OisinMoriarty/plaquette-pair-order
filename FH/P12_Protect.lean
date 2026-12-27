/- Every edge touching the candidate is full in the parent. Deep here is the original candidate condition. -/
import FH.P12_Wire
import FH.BP_Room
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}

def Protected (Q V : Box) := ∀ z ∈ V.set, Q.deep z 16

theorem protect (h : ∀ z ∈ V.set, Q.deep z D) (hd : 16 ≤ D) :
    Protected Q V := fun z hz _ hw => h z hz (q3mono hw hd)

theorem q3symm (h : u₁ ∈ Q3 v₁ D) : v₁ ∈ Q3 u₁ D := by
  simp only [Q3,Set.mem_setOf_eq] at h ⊢
  simpa only [abs_sub_comm] using h

theorem pt_inside (h : u.In V) : FH.pt u ∈ V.set := by
  have hs := (site_mem _ _).mp h.1
  have hx : (V.x1:ℝ) ≤ u.site.1 := by exact_mod_cast hs.1.1
  have hy : (V.x2:ℝ) ≤ u.site.2 := by exact_mod_cast hs.2.1
  have hx' : (u.site.1:ℝ)+1 ≤ V.x1+V.L1 :=
    by exact_mod_cast (show u.site.1+1 ≤ V.x1+V.L1 by omega)
  have hy' : (u.site.2:ℝ)+1 ≤ V.x2+V.L2 :=
    by exact_mod_cast (show u.site.2+1 ≤ V.x2+V.L2 by omega)
  simp only [Box.set,Set.mem_setOf_eq,FH.pt]
  exact ⟨by linarith,by linarith,by linarith,by linarith,h.2.1.le,h.2.2.le⟩

theorem Protected.node (h : Protected Q V) (hz : u₁ ∈ V.set) (hu : FH.pt u ∈ Q3 u₁ 4) :
    u.In Q := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,he,hf⟩ := BP.deep_faces (by norm_num) (h u₁ hz)
  simp only [Q3,Set.mem_setOf_eq,FH.pt,abs_le] at hu
  rw [Node.In,site_mem]
  exact ⟨⟨⟨by exact_mod_cast (show (Q.x1:ℝ) ≤ u.site.1 by linarith),
    by exact_mod_cast (show (u.site.1:ℝ)<Q.x1+Q.L1 by linarith)⟩,
    by exact_mod_cast (show (Q.x2:ℝ) ≤ u.site.2 by linarith),
    by exact_mod_cast (show (u.site.2:ℝ)<Q.x2+Q.L2 by linarith)⟩,by linarith,by linarith⟩

theorem Protected.cross (h : Protected Q V) (hg : GraphOk Q G) (hc : Crossing V G e) :
    Full Q G e := by
  have ht := edges_short hg e
  by_cases hh : (head G e).In V
  · exact ⟨h.node (pt_inside hh) (head_close (back_short ht) le_rfl),
      h.node (pt_inside hh) (by simp [Q3,head])⟩
  have hh' : (tail G e).In V := by by_contra hh';exact hc (iff_of_false hh' hh)
  exact ⟨h.node (pt_inside hh') (by simp [Q3,tail]),h.node (pt_inside hh') (head_close ht le_rfl)⟩

#print axioms Protected.cross
end FH.QG.SH.MF.Tr.R12
