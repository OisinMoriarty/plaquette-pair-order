/-
Each uncharged move contributes its physical displacement. The remaining terms are exactly the mark gains.
-/
import FH.CY_TSteps
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

def stride (v : Fin 3 → ℝ) : Ac d → ℝ
  | .inl e => v 0 * dpl true e.1 + v 1 * dpl false e.1
  | .inr _ => 0

omit [NeZero J] in
set_option maxHeartbeats 1300000 in
theorem move_step (v : Fin 3 → ℝ) {a : ℝ × Ac d} (m : inA V.1 J a)
    (p : gd a.2) (k : ¬charged a.2) (q : isMk a.2 ≠ true) :
    cost V.1 J v a = stride v a.2 := by
  have h := ordinary_zero p k q
  rw [cost_in v m p]
  rcases a with ⟨t,⟨e,he⟩|b⟩
  · cases e with
    | pin => exact False.elim (k rfl)
    | move x o a b a' b' =>
      have l : inS V.1 (tp d x) := m.2 (tp d x,a,a') List.mem_cons_self
      have r : inS V.1 (tp d (nbr x o)) :=
        m.2 (tp d (nbr x o),b,b') (List.mem_cons_of_mem (tp d x,a,a')
          (List.mem_singleton_self (tp d (nbr x o),b,b')))
      simp only [dnA,uo,FreeEvent.units,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero] at h ⊢
      have e : ((b'.n:ℝ)-b.n) = (a.n:ℝ)-a'.n := by
        exact_mod_cast (show b'.n-b.n=a.n-a'.n by linarith)
      have j : lifted V.1 v (tp d (nbr x o)) = axis v o + lifted V.1 v (tp d x) :=
        sub_eq_iff_eq_add.mp (lift_step l r)
      rw [e,j]
      cases o <;> simp [stride,dpl,axis] <;> ring
  obtain ⟨x,l,r,s,rfl⟩ := p
  exact False.elim (q rfl)

theorem mark_step (v : Fin 3 → ℝ) {z : MkB d J} (h : 0 < dep V.1 z.cell) :
    z.act.elim 0 (cost V.1 J v) = gain V.1 v z := by
  cases z with
  | ed | ps => rfl
  | un x t b b' s =>
    let z : MkB d J := .un x t b b' s
    let a : ℝ × Ac d := (t.1,.inr ([(x,b,b')],some s,decide (s ≠ 0)))
    have m : inA V.1 J a := mark_in (z:=z) rfl h (dep_in V.1)
    change cost V.1 J v a = _
    rw [cost_in v m (show gd a.2 from ⟨x,b,b',s,rfl⟩)]
    simp [a,uo,gain]

theorem InTrial.sum_marks (r : InTrial V.1 e G ω) (v : Fin 3 → ℝ) :
    (∑ i, if inA V.1 J (ω.2 i,ω.1.2.2 i) ∧ isMk (ω.1.2.2 i) = true
      then cost V.1 J v (ω.2 i,ω.1.2.2 i) else 0) = ∑ z ∈ G, gain V.1 v z := by
  have h := (r.list.map (cost V.1 J v)).sum_eq
  rw [acs_sum,unB_real] at h
  simp only [decide_eq_true_eq] at h
  exact h.trans (Finset.sum_congr rfl fun z hz => mark_step v (r.dep _ hz))

#print axioms InTrial.sum_marks
end FH.CY
