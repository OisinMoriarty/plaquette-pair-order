/- Express the source part of the real-time registration in the same jump notation as horizontal moves. -/
import FH.P12_Season
import FH.SH_UCover
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v : ℕ}
variable {f g e : Sheet} {S : Finset Pos}
variable {F : Field} {P : Sheet}
variable {H : Observer} {o : Fin 3} {Q : Box}
variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ} {hb : 0 < R.b}
variable {test : Test} {d : Depth} {x : Sheet}

namespace Layer
open FH.HX.Cu

def source (y : Ev) : Jump :=
  match y.2 with
  | .move .. => ⟨(0,0),y.1,0⟩
  | .pin z a b => ⟨z,y.1,(b.n-a.n:ℤ)⟩

def node (n : Node) : Jump := ⟨n.site,n.time,n.src⟩

open Classical in
def prescribed (H : Observer) : Finset (Fin H.G.N) :=
  Finset.univ.filter fun i => (H.G.node i).In H.Q ∧ (H.G.node i).src ≠ 0

def pins (H : Observer) (fl : FreeList) (u : Jump → ℝ) :=
  (∑ i ∈ Finset.univ.filter (fun i => (fl.2.2 i).isPin), u (source (fl.2.1 i,fl.2.2 i))) +
    ∑ i ∈ prescribed H, u (node (H.G.node i))

def readMark (z : Site) (φ : ℝ → ℝ) (j : Jump) := mark j.site z * j.w * φ j.t

theorem free (y : Ev) (z : Site) (φ : ℝ → ℝ) :
    localSrc z φ y = if y.2.isPin then readMark z φ (source y) else 0 := by
  rcases y with ⟨t,u⟩
  cases u <;> simp [localSrc,source,readMark,FreeEvent.isPin,impact,FH.B.siteDn,tmE,FreeEvent.units,
    mark,Unit1.dn]

theorem pins_eq (H : Observer) (fl : FreeList) (z : Site) (φ : ℝ → ℝ) :
    srcAt H fl z φ = pins H fl (readMark z φ) := by
  classical
  rw [srcAt,pins,prescribed,Finset.sum_filter,Finset.sum_filter]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => free _ _ _) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (H.G.node i).In H.Q
  · by_cases g : (H.G.node i).src = 0
    · simp [g]
    · simp [h,g,readMark,node,lead];ring
  · simp [h]

theorem pins_total (H : Observer) (fl : FreeList) (hg : GraphOk H.Q H.G) (hf : good H fl)
    (f : Jump → ℝ) (h : ∀ j, f j ≤ |j.w|) :
    pins H fl f ≤ ((H.hist fl).M:ℝ) := by
  rw [MHist.M,Nat.cast_add]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => (h _).trans ?_).trans_eq ?_
    · have hi := hf i
      cases he : fl.2.2 i with
      | move => simp [source]
      | pin _ a b =>
        rw [he] at hi
        rcases (pinMove_spec a b hi.2).1 with h|h <;> simp [source,h]
    · rw [Finset.sum_const,nsmul_eq_mul,mul_one];rfl
  · refine (Finset.sum_le_sum fun i _ => (h _).trans (Thin.label_src hg i)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_one];rfl

end Layer
#print axioms Layer.pins_eq
#print axioms Layer.pins_total
end FH.QG.SH.MF.Tr
