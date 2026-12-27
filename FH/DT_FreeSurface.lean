/-
In pieces missing the fixed boundary actions the induced surface prescription consists solely of one half of each crossing move. The empty observation remains legal for all pieces.
-/
import FH.DT_FreeSum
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


namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}


def quiet (lam : Record) (R : Box) := ∀ a ∈ lam.acts, ¬ inB R a

def boundary (lam : Record) (R : Box) (L : List Ev) :=
  (recP R lam L lam.wlo lam.whi).timed

theorem surface_legal (d : Dv I B Q S) (h : i ∈ I) (a : Unrestricted 16 Q lam) :
    legal (B i) (boundary lam (B i) L) :=
  fun w v => ⟨recP (B i) lam L w v,recP_str (by norm_num) d h a _ _ _,rfl,rfl,rfl⟩

theorem only_cross (a : quiet lam R) : (recP R lam L w v).acts = hv R L := by
  have k : (lam.acts.filter fun x => inB R x) = [] :=
    List.filter_eq_nil_iff.2 (fun x hx h => a x hx (of_decide_eq_true h))
  simp [recP,k]

theorem hall (d : Dv I B Q S) (h : i ∈ I) (a : quiet lam (B i)) :
    Unrestricted 0 (B i) (recP (B i) lam L w v) := by
  intro x hx
  rw [only_cross a] at hx
  have k : Unrestricted 0 Q ⟨w,v,[]⟩ := by intro y hy; cases hy
  exact recP_str le_rfl d h k L w v x hx

theorem different (R : Box) (s : L.Pairwise fun x y => x.1 ≠ y.1) : Distinct (hv R L) := by
  rw [Distinct,hv,List.pairwise_flatMap]
  refine ⟨fun _ _ => (one_cut ..).1,?_⟩
  refine s.imp fun {e e'} t x hx y hy => ?_
  rw [(one_cut _ _).2 _ hx,(one_cut _ _).2 _ hy]
  exact t

theorem crossing (a : quiet lam R) {x : Action} (h : x ∈ (recP R lam L w v).acts) :
    ∃ y ∈ L, x.t = y.1 := by
  rw [only_cross a] at h
  obtain ⟨y,hy,u⟩ := List.mem_flatMap.1 h
  exact ⟨y,hy,(one_cut ..).2 x u⟩

theorem legal_probe (d : Dv I B Q S) (h : i ∈ I) (a : quiet lam (B i))
    (n : blind m τ u l ⊆ S) (s : L.Pairwise fun x y => x.1 ≠ y.1)
    (k : ∀ y ∈ L, 0 < y.1 ∧ y.1 < m ∧ y.1 ∉ S) (p : T ⊆ ticks (B i) u l) :
    good τ (B i) (boundary lam (B i) L) u T := by
  have c (x : Action) (hx : x ∈ (recP (B i) lam L lam.wlo lam.whi).acts) :
      0 < x.t ∧ x.t < m ∧ x.t ∉ blind m τ u l := by
    obtain ⟨y,hy,rfl'⟩ := crossing a hx
    rw [rfl']
    exact ⟨(k _ hy).1,(k _ hy).2.1,fun w => (k _ hy).2.2 (n w)⟩
  refine ⟨made (hall d h a) (by rw [only_cross a]; exact different _ s) ?_,?_⟩
  · intro x hx j e
    obtain ⟨f,g,v⟩ := c _ hx
    apply v
    apply Or.inl
    rw [e] at f g
    exact ⟨j,⟨by exact_mod_cast f.le,by exact_mod_cast g.le⟩,e.symm⟩
  intro j hj q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hq
  have h1 : j < l := Finset.mem_range.1 (Finset.mem_filter.1 (p hj)).1
  exact ⟨fun e => (c _ hx).2.2 (Or.inr (Or.inl ⟨j,h1,e.symm⟩)),
    fun e => (c _ hx).2.2 (Or.inr (Or.inr ⟨j,h1,e.symm⟩))⟩

end Free
end FH.DT
#print axioms FH.DT.Free.legal_probe

