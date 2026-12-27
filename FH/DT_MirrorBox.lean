/-
Gluing a side prescription to its reflection in the bottom time face creates a legal side prescription of double duration.
-/
import FH.DT_MirrorIntegral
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


namespace Mirror
open Classical FH.F4 FH.BR Transfer Temporal
variable {Q B : Box} {P : Params} {Φ : FHG.MPot} {ε : ℝ} {X : Finset Cell}
variable {s t r : ℝ} {j : ℤ} {a : Site} {h h' : History} {L : List Ev} {l π : List Timed} {w v : Word}


def twice (Q : Box) : Box :=
  {Q with t0 := Q.t0-Q.len, len := 2*Q.len, hlen := by linarith [Q.hlen]}

@[simp] theorem twice_end (Q : Box) : (twice Q).t1 = Q.t1 := by simp [twice,Box.t1]; ring
@[simp] theorem twice_vol (Q : Box) : (twice Q).vol = 2*Q.vol := by simp [twice,Box.vol]; ring

theorem mid (Q : Box) : Interior (twice Q) Q.t0 := by
  constructor
  · exact sub_lt_self _ Q.hlen
  rw [twice_end, Box.t1]
  exact lt_add_of_pos_right _ Q.hlen

theorem halves (j : ℤ) (u : (j:ℝ) = 2*Q.t0) :
    first (twice Q) (mid Q) = flipBox j Q ∧ last (twice Q) (mid Q) = Q := by
  constructor
  · simp only [first,slab,flipBox,twice,Box.t1,u]
    congr 1 <;> ring
  · simp only [last,slab,twice,Box.t1]
    congr 1
    ring

def doubled (j : ℤ) (π : List Timed) := π.map (act j) ++ π

theorem splice (p : Side Q π) (j : ℤ) (u : (j:ℝ) = 2*Q.t0) :
    Side (twice Q) (doubled j π) ∧
    (∀ q ∈ doubled j π, q.t ≠ Q.t0) ∧
    before Q.t0 (doubled j π) = π.map (act j) ∧ after Q.t0 (doubled j π) = π := by
  have m (q) (hq : q ∈ π.map (act j)) : (twice Q).t0 < q.t ∧ q.t < Q.t0 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hq
    have e := p.live x hx
    unfold Box.t1 at e
    simp only [act,twice]
    constructor <;> linarith
  have h : Thin (π.map (act j)) := by
    intro q hq
    exact back_thin p.thin j q (List.mem_reverse.2 hq)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro q hq x hx
    rcases List.mem_append.1 hq with a|a
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 a
      obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hx
      exact p.loc y hy z hz
    exact p.loc q a x hx
  · intro q hq
    rcases List.mem_append.1 hq with a|a
    · exact ⟨(m q a).1,(m q a).2.trans (mid Q).2⟩
    exact ⟨(mid Q).1.trans (p.live q a).1,(p.live q a).2.trans_eq (twice_end Q).symm⟩
  · rw [doubled,List.pairwise_append,List.pairwise_map]
    refine ⟨p.ne.imp ?_,p.ne,fun q a x b => ((m q a).2.trans (p.live x b).1).ne⟩
    intro x y e
    simp [act,e]
  · intro q hq n
    rcases List.mem_append.1 hq with a|a
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 a
      intro k
      apply p.nint _ hy (j-n)
      dsimp [act] at k
      push_cast
      linarith
    exact p.nint _ a n
  · exact fun q hq => (List.mem_append.1 hq).elim (h q) (p.thin q)
  · exact fun q hq => (List.mem_append.1 hq).elim (fun a => (m _ a).2.ne)
      (fun a => (p.live q a).1.ne')
  · rw [before,doubled,List.filter_append,
      List.filter_eq_self.2 (fun q hq => decide_eq_true (m q hq).2),
      List.filter_eq_nil_iff.2 (fun q hq e => (p.live q hq).1.not_ge (of_decide_eq_true e).le),
      List.append_nil]
  · rw [after,doubled,List.filter_append,
      List.filter_eq_nil_iff.2 (fun q hq e => (m q hq).2.not_ge (of_decide_eq_true e).le),
      List.filter_eq_self.2 (fun q hq => decide_eq_true (p.live q hq).1),
      List.nil_append]

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.splice

