/-
Successive gaps are unchanged as a multiset, allowing coincident
clocks. The wall exclusion margin is preserved by the same integer
affine action.
-/
import FH.P84S_Numbers
import FH.DT_FB
open scoped ENNReal
noncomputable section
namespace FH.P84S

private def delays (l : List ℝ) := (l.zip l.tail).map fun q => q.2 - q.1

private lemma delays_cons (x y : ℝ) (t : List ℝ) :
    delays (x::y::t) = (y-x) :: delays (y::t) := by rfl

private lemma delays_append (x y : ℝ) (l : List ℝ) :
    delays (l ++ [x,y]) = delays (l ++ [x]) ++ [y-x] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      change delays (a :: b :: (t ++ [x,y])) = delays (a :: b :: (t ++ [x])) ++ _
      rw [delays_cons,delays_cons,List.cons_append,← List.cons_append,ih]
      simp

private lemma delays_reverse (z : ℝ) :
    ∀ l : List ℝ, delays (l.map (z - ·)).reverse = (delays l).reverse
  | [] => rfl
  | [_] => rfl
  | x::y::t => by
    have h := delays_reverse z (y::t)
    simp only [List.map_cons,List.reverse_cons] at h ⊢
    rw [List.append_assoc,List.singleton_append,delays_append,h,delays_cons,List.reverse_cons,
      sub_sub_sub_cancel_left]

theorem Sign.gaps_map (σ : Sign) (l : List ℝ) : (gaps (l.map σ.real)).Perm (gaps l) := by
  cases σ with
  | keep =>
    change (gaps (l.map id)).Perm (gaps l)
    simp
  | turn c =>
    let s := l.mergeSort (fun x y => decide (x ≤ y))
    have hp : s.Perm l := List.mergeSort_perm _ _
    have hs : s.Pairwise (· ≤ ·) := List.sorted_mergeSort' _ _
    let f := ((c : ℝ) - ·)
    have hr : (s.map f).reverse.Pairwise (· ≤ ·) := by
      rw [List.pairwise_reverse,List.pairwise_map]
      exact hs.imp fun h => sub_le_sub_left h (c : ℝ)
    have he : (s.map f).reverse.Perm (l.map (Sign.turn c).real) :=
      (List.reverse_perm _).trans (hp.map f)
    rw [← DT.gaps_perm he,← DT.gaps_perm hp,DT.gaps_srt hr,DT.gaps_srt hs]
    change (delays (s.map f).reverse).Perm (delays s)
    rw [delays_reverse]
    exact List.reverse_perm _

namespace Motion.Walls
variable {m : Motion} {r r' : Record} {Q : Box} {P : Params} {H : ℝ≥0∞} {c : Tol}
    (h : m.Walls r r')
include h

theorem clocks : r'.clock.Perm (r.clock.map m.t.real) := by
  unfold Record.clock
  refine ((h.actions.filter _).map _).trans ?_
  rw [List.filter_map,List.map_map,List.map_map]
  exact List.Perm.refl _

theorem gaps_perm : (gaps r'.clock).Perm (gaps r.clock) := by
  rw [DT.gaps_perm h.clocks]
  exact m.t.gaps_map _

theorem not_excluded (hn : NotExcluded Q r) : NotExcluded (m.box Q) r' := by
  have hi : Function.Injective m.t.real := Function.LeftInverse.injective m.t.real_real
  constructor
  · intro j
    have e (x : ℝ) : |m.t.real x - j| = |x - m.t.idx 0 j| := by
      rw [← Sign.int_idx,← m.t.difference x (m.t.real j),Sign.real_real]
    cases et : m.t.rev
    · rw [(m.endpoints_same Q et).1,(m.endpoints_same Q et).2,e,e]
      exact hn.1 _
    · rw [(m.endpoints_swap Q et).1,(m.endpoints_swap Q et).2,e,e]
      exact (hn.1 _).symm
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := h.get ha
    obtain ⟨l,u⟩ := hn.2 b hb
    cases et : m.t.rev
    · rw [(m.endpoints_same Q et).1,(m.endpoints_same Q et).2]
      exact ⟨hi.ne l, hi.ne u⟩
    · rw [(m.endpoints_swap Q et).1,(m.endpoints_swap Q et).2]
      exact ⟨hi.ne u, hi.ne l⟩

theorem first (ht : test1 H Q r) : test1 H (m.box Q) r' := by
  have hv : r'.caps = [] := List.filter_eq_nil_iff.mpr fun a ha => by simp [h.halves' a ha]
  refine ⟨h.not_excluded ht.1,by rw [hv]; exact Nat.zero_le _,?_,?_⟩
  · rw [h.net_par,ht.2.2.1]; simp
  · intro e; rw [h.net,ht.2.2.2 e,sign_zero]

theorem third (ht : test3 P Q r) : test3 P (m.box Q) r' := by
  have hi : Function.Injective m.t.real := Function.LeftInverse.injective m.t.real_real
  refine ⟨⟨h.clocks.nodup_iff.mpr (ht.1.1.map hi),capOrd_of_nocap ?_⟩,?_⟩
  · intro a ha; simp [h.halves' a ha]
  · intro u hu k hk
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp (h.clocks.mem_iff.mp hu)
    change k ≤ 2 ^ lastLevel P.B Q.s at hk
    have he := m.time_plane Q (m.t.cut_bound hk)
    rw [Sign.cut_cut _ hk] at he
    rw [show (m.box Q).s = Q.s by rfl,he,Sign.difference]
    exact ht.2 t ht' _ (m.t.cut_bound hk)

theorem fourth (ht : test4 P c H Q r) : test4 P c H (m.box Q) r' := by
  unfold test4
  rw [(h.gaps_perm.map _).sum_eq]
  exact ht

end Motion.Walls
end FH.P84S
#print axioms FH.P84S.Sign.gaps_map
#print axioms FH.P84S.Motion.Walls.not_excluded
#print axioms FH.P84S.Motion.Walls.first
#print axioms FH.P84S.Motion.Walls.third
#print axioms FH.P84S.Motion.Walls.fourth
