/-
  A test function supported far from every wall cannot detect a crossing edge or a wall action.
-/
import FH.SH_HHop
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}


def Deep (Q : Box) (x : Site) (t : ℝ) : Prop :=
  ∀ f : Face, 16 < faceDepth Q f x t

def Inner (Q : Box) (x : Site) (κ : ℝ → ℝ) : Prop :=
  ∀ t, κ t ≠ 0 → Deep Q x t

theorem Deep.admits {v d : Node} (h : Deep Q v.site v.time) (he : Short v d) :
    d.In Q := by
  have h1 : Q.x1 + 16 < v.site.1 := by
    have hx := h .x1lo
    simp only [faceDepth] at hx
    exact_mod_cast (show (Q.x1:ℝ) + 16 < v.site.1 by linarith)
  have h2 : v.site.1 + 16 < Q.x1 + Q.L1 - 1 := by
    have hx := h .x1hi
    simp only [faceDepth] at hx
    exact_mod_cast (show (v.site.1:ℝ) + 16 < Q.x1 + Q.L1 - 1 by linarith)
  have h3 : Q.x2 + 16 < v.site.2 := by
    have hy := h .x2lo
    simp only [faceDepth] at hy
    exact_mod_cast (show (Q.x2:ℝ) + 16 < v.site.2 by linarith)
  have h4 : v.site.2 + 16 < Q.x2 + Q.L2 - 1 := by
    have hy := h .x2hi
    simp only [faceDepth] at hy
    exact_mod_cast (show (v.site.2:ℝ) + 16 < Q.x2 + Q.L2 - 1 by linarith)
  have h5 := h .tlo
  have h6 := h .thi
  simp only [faceDepth] at h5 h6
  obtain ⟨h7,h8,h9⟩ := he
  simp only [abs_le] at h7 h8 h9
  refine ⟨?_,by linarith,by linarith⟩
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico]
  omega

theorem Deep.contains {v : Node} (h : Deep Q v.site v.time) : v.In Q :=
  h.admits (by constructor <;> simp)

theorem Inner.detect {x : Site} {v : Node} (h : Inner Q x κ) (he : lead x κ v ≠ 0) :
    Deep Q v.site v.time := by
  simp only [lead,mark] at he
  split at he
  · rename_i e
    rw [e]
    exact h _ (by simpa using he)
  · simp at he

theorem Inner.drive_zero {x : Site} (h : Inner Q x κ) (hg : GraphOk Q G)
    {e : Fin G.E} (he : ¬ Full Q G e) : drive x κ G e = 0 := by
  have hs := edges_short hg e
  have h1 : lead x κ (G.node (G.edge e).tl) = 0 := by
    by_contra hn
    have hd := h.detect hn
    exact he ⟨hd.contains,hd.admits hs⟩
  have h2 : lead x κ (G.node (G.edge e).hd) = 0 := by
    by_contra hn
    have hd := h.detect hn
    exact he ⟨hd.admits (by constructor <;> rw [abs_sub_comm];exact hs.x;exact hs.y;exact hs.t),
      hd.contains⟩
  simp [drive,h1,h2]

#print axioms Inner.drive_zero
end FH.QG.SH.MF.Tr
