/-
FH.S8_Local. With pins available, any letter can be brought
to a prescribed site using a single neighbor and at most five events.
-/
import FH.R7_Prog
noncomputable section
namespace FH.S8
open FH FH.R7
variable {R T : Finset Site} {x y : Site} {w v : Word} {k p : ℕ}

theorem enlarge (h : Reach T k p w v) (sub : T ⊆ R) : Reach R k p w v := by
  obtain ⟨L,t,l,r,g⟩ := h
  refine ⟨L,fun e he => ?_,l,r,g⟩
  have u := t e he
  cases e
  · exact ⟨sub u.1,sub u.2.1,u.2.2⟩
  · exact ⟨sub u.1,u.2⟩

theorem prep (hx : x ∈ R) (hy : y ∈ R) (a : adj x y) (w : Word) (b : Letter) :
    ∃ v : Word, Reach R 5 5 w v ∧ v x = b := by
  have ne := adj_ne a
  by_cases s : w x = .s
  · by_cases p : b = .s
    · exact ⟨w,(Reach.refl w).mono (by decide) (by decide),s.trans p.symm⟩
    have get : ∃ u : Word, Reach R 3 2 w u ∧ u x = .e := by
      by_cases sy : w y = .s
      · have m := mv (w := w) (a := .e) (b := .d) hx hy a (by rw [s,sy];rfl)
        exact ⟨_, m.mono (by decide) (by decide), by simp [set2,ne]⟩
      · have t := pinTo (w := w) (a := .e) hy sy (by decide)
        have m := mv (w := Function.update w y .e) (a := .e) (b := .s) hx hy a
          (by simp [ne,s,ordMove,Letter.single,Letter.blank])
        exact ⟨_, t.trans m, by simp [set2,ne]⟩
    obtain ⟨u,t,e⟩ := get
    have m := pinTo hx (show u x ≠ .s by rw [e];decide) p
    exact ⟨_, (t.trans m).mono (by decide) (by decide),Function.update_self _ _ _⟩
  · by_cases p : b = .s
    · have t := pinTo (w := w) (a := .e) hx s (by decide)
      let u := Function.update w x Letter.e
      have u1 : u x = .e := Function.update_self _ _ _
      by_cases sy : u y = .s
      · have m := mv (w := u) (a := .s) (b := .e) hx hy a (by rw [u1,sy];rfl)
        exact ⟨_, (t.trans m).mono (by decide) (by decide),by simp [set2,ne,p]⟩
      · have m := pinTo (w := u) (a := .d) hy sy (by decide)
        have n := mv (w := Function.update u y .d) (a := .s) (b := .s) hx hy a
          (by rw [Function.update_of_ne ne,Function.update_self,u1];rfl)
        exact ⟨_, ((t.trans m).trans n).mono (by decide) (by decide),by simp [set2,ne,p]⟩
    · exact ⟨_, (pinTo hx s p).mono (by decide) (by decide),Function.update_self _ _ _⟩

#print axioms prep
end FH.S8
