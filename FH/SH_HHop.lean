/-
  The spatial jump accounts exactly for the change of site between the two vertical half edges.
-/
import FH.SH_HMove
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


theorem close_bond {a d : Site} (h : adjacent a d) :
    d = nbr a true ∨ d = nbr a false ∨ a = nbr d true ∨ a = nbr d false := by
  simp [nbr,Prod.ext_iff]
  unfold adjacent at h
  omega

def joint (x a d : Site) : ℝ :=
  (mark (upperEnd a d) (nbr x true) - mark (upperEnd a d) x) * ((d.1-a.1:ℤ):ℝ) +
  (mark (upperEnd a d) (nbr x false) - mark (upperEnd a d) x) * ((d.2-a.2:ℤ):ℝ)

theorem joint_rev (x a d : Site) : joint x d a = -joint x a d := by
  have he : upperEnd d a = upperEnd a d := by simp [upperEnd,max_comm]
  rw [joint,he,joint];push_cast;ring

theorem joint_next (x a : Site) (b : Bool) : joint x a (nbr a b) = mark a x - mark (nbr a b) x := by
  have he : upperEnd a (nbr a b) = nbr a b := by
    cases b <;> simp [upperEnd,nbr]
  rw [joint,he]
  cases b
  · have he' : (nbr a false).2 - a.2 = 1 := by simp [nbr]
    rw [show (nbr a false).1 - a.1 = 0 from sub_self _,he',mark_nbr]
    simp
  · have he' : (nbr a true).1 - a.1 = 1 := by simp [nbr]
    rw [show (nbr a true).2 - a.2 = 0 from sub_self _,he',mark_nbr]
    simp

theorem joint_edge (hg : GraphOk Q G) (e : Fin G.E) (x : Site) :
    let a := (G.node (G.edge e).tl).site
    let d := (G.node (G.edge e).hd).site
    joint x a d = mark a x - mark d x := by
  dsimp only
  rw [(hg.ends e).1,(hg.ends e).2.1]
  rcases hg.kind e with ⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩
  · rcases close_bond h with h|h|h|h
    · rw [h,joint_next]
    · rw [h,joint_next]
    · rw [h,joint_rev,joint_next,neg_sub]
    · rw [h,joint_rev,joint_next,neg_sub]
  all_goals rw [h];simp [joint]

def lead (x : Site) (κ : ℝ → ℝ) (v : Node) := mark v.site x * κ v.time

def drive (x : Site) (κ : ℝ → ℝ) (G : Graph) (e : Fin G.E) :=
  let E := G.edge e
  (E.ne:ℝ) * (lead x κ (G.node E.tl) - lead x κ (G.node E.hd))

theorem hop_src (hg : GraphOk Q G) (e : Fin G.E) (x : Site) (κ : ℝ → ℝ) :
    stem x κ G e + span x true κ (hop 0 G e) + span x false κ (hop 1 G e) = drive x κ G e := by
  let a := G.node (G.edge e).tl
  let d := G.node (G.edge e).hd
  have he : joint x a.site d.site = mark a.site x - mark d.site x := joint_edge hg e x
  have e' : span x true κ (hop 0 G e) + span x false κ (hop 1 G e) =
      ((G.edge e).ne:ℝ) * joint x a.site d.site * κ (mid a d) := by
    simp [span,hop,displacement,axis,joint,a,d]
    ring
  rw [add_assoc,e',he]
  simp only [stem,wireVal,drive,lead,a,d]
  ring

#print axioms hop_src
end FH.QG.SH.MF.Tr
