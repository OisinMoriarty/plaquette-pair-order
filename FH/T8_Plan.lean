/-
Concatenation of complete schedules. The count is needed only at the beginning of each group.
-/
import FH.T8_Schedule
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

variable {t T δ : ℝ} {w : Word} {G : List (List Action)} {K : ℕ}

theorem gap_end (hd : 0 < δ) (h : gaps δ t T G) : t + δ ≤ T := by
  induction G generalizing t with
  | nil => exact h
  | cons g G ih =>
    obtain ⟨u,hu,_,rest⟩ := h
    linarith [ih rest]

theorem plan (h : R7.Rect R D) (hm : 16 ≤ R.card) (hk : moves R.card D ≤ K)
    (hd : 0 < δ) (hw : Mobile R w) (z : Word) (hz : Mobile R z)
    (inv : stock R (count R w) G) (small : ∀ g ∈ G, 8 * g.length ≤ R.card)
    (diff : ∀ g ∈ G, g.Pairwise fun a b => a.u.x ≠ b.u.x)
    (inside : ∀ b ∈ G.flatten, b.u.x ∈ R) (gap : gaps δ t T G)
    (net : count R w + sumDn G.flatten = count R z) (par : parity R w + dp G.flatten = parity R z) :
    ∃ p v, Block R (width δ K) t T w v G.flatten ((G.length + 1) * K) p ∧ ∀ x ∈ R, v x = z x := by
  induction G generalizing w t with
  | nil =>
    simp only [List.flatten_nil,List.length_nil,zero_add,one_mul]
    simp [sumDn] at net
    simp [dp] at par
    have reach : Reach R (moves R.card D) 0 w (pat R w z) :=
      connect h hw (mob_pat hz) (by rw [count_pat,net]) (by rw [parity_pat,par])
        (fun x hx => by simp [pat,hx])
    obtain ⟨p,free⟩ := moves_block (reach.mono hk le_rfl) (width_pos hd K).le
      (le_trans (add_le_add_left (budget hd K).le t) (gap_end hd gap))
    exact ⟨p,_,free,fun x hx => pat_in hx⟩
  | cons g G ih =>
    obtain ⟨u,hu,hg,rest⟩ := gap
    rw [List.flatten_cons] at inside net par ⊢
    obtain ⟨v,p,seg,nv,pv,mv⟩ := one h hm hk hw (by simpa [sumDn] using inv 0)
      (small g List.mem_cons_self) (diff g List.mem_cons_self)
      (fun a ha => inside a (List.mem_append_left _ ha)) hd hu hg
    have stk : stock R (count R v) G := by
      intro j
      rw [nv]
      simpa [sumDn,add_assoc] using inv (j+1)
    have nn : count R v + sumDn G.flatten = count R z := by
      rw [nv]; simpa [sumDn,add_assoc] using net
    have pp : parity R v + dp G.flatten = parity R z := by
      rw [pv]; simpa [dp,add_assoc] using par
    obtain ⟨q,v',seg',e⟩ := ih mv stk (fun a ha => small a (List.mem_cons_of_mem _ ha))
      (fun a ha => diff a (List.mem_cons_of_mem _ ha))
      (fun a ha => inside a (List.mem_append_right _ ha)) rest nn pp
    have join := seg.cat seg' (by linarith) (by linarith [gap_end hd rest])
    rw [List.length_cons, Nat.add_mul (G.length + 1), one_mul, Nat.add_comm _ K]
    exact ⟨_,_,join,e⟩

end FH.T8
