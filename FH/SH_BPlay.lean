/-
  Keeping one order on the set of times. New half-actions are at
  distinct times even though inherited times need not be distinct.
-/
import FH.SH_BMove
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset Classical
variable {J : Type} {E : J → CutEv} {s : J → ℝ} {Q W : Box} {L : List Ev}
    {lam : Record} {w : ℝ → Word} {a : Action}

def layer (W : Box) (lam : Record) (w : ℝ → Word) (L : List Ev) :=
  recP W lam L (w W.t0) (w W.t1)

def old (W : Box) (lam : Record) : List Action := lam.acts.filter fun b => inB W b

structure Play (E : J → CutEv) (s : J → ℝ) (L : List Ev) : Prop where
  mem : ∀ y, y ∈ L ↔ ∃ i, y = (s i, event (E i))
  diff : L.Pairwise fun x y => x.1 ≠ y.1

theorem play_of {M : ℕ} (e : Fin M ≃ J) {t : Fin M → ℝ} (h : StrictMono t) :
    Play E (fun i => t (e.symm i)) (lst t fun i => event (E (e i))) := by
  constructor
  · intro y
    rw [lst, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨e i, by simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨e.symm i, by simp⟩
  · rw [lst, List.pairwise_ofFn]
    exact fun i j hij => (h hij).ne

theorem mem_old : a ∈ old W lam ↔ a ∈ lam.acts ∧ inB W a := by simp [old]
theorem mem_layer : a ∈ (layer W lam w L).acts ↔ a ∈ old W lam ∨ a ∈ hv W L := List.mem_append
theorem mem_side {l : Record} {f : Face} : a ∈ side l f ↔ a ∈ l.acts ∧ a.f = f := by simp [side]

theorem hv_time {y : Ev} (h : a ∈ hv1 W y) : a.t = y.1 := by
  unfold hv1 at h
  split at h <;> (try split_ifs at h) <;> simp only [List.not_mem_nil, List.mem_singleton] at h <;> first | contradiction | rw [h]

namespace Play
variable (p : Play E s L)
include p
theorem fresh : a ∈ hv W L ↔ ∃ i, a ∈ hv1 W (s i, event (E i)) := by
  rw [hv, List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨i, rfl⟩ := (p.mem _).1 hy
    exact ⟨i, h⟩
  · rintro ⟨i, hi⟩; exact ⟨_, (p.mem _).2 ⟨i, rfl⟩, hi⟩

theorem diff_time (W : Box) : (hv W L).Pairwise fun a b => a.t ≠ b.t := by
  refine List.pairwise_flatMap.2 ⟨fun y _ => ?_, p.diff.imp fun {y z} h a ha b hb => ?_⟩
  · have h := hv1_len W y
    match hv1 W y, h with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _
  · rw [hv_time ha, hv_time hb]; exact h

theorem rd (W : Box) : (hv W L).Pairwise Rd := (p.diff_time W).imp fun h he => (h he).elim

theorem fresh_nd (W : Box) : (hv W L).Nodup :=
  (p.diff_time W).imp fun h e => h (congrArg Action.t e)

theorem halves (hok : ∀ i, (event (E i)).ok Q.sites)
    (h : ∀ a ∈ old W lam, Good W a) (w : ℝ → Word) :
    WellFormed W (layer W lam w L) ∧ ∀ a ∈ (layer W lam w L).acts, a.kind = .half := by
  refine good_rec fun a ha => ?_
  rcases mem_layer.1 ha with ha | ha
  · exact h a ha
  obtain ⟨i, hi⟩ := p.fresh.1 ha
  exact hv_good (hok i) hi

theorem each (R : Action → Action → Prop)
    (h1 : (old W lam).Pairwise R)
    (h2 : ∀ i a, a ∈ hv1 W (s i, event (E i)) → ∀ b ∈ old W lam, R b a)
    (h3 : ∀ i j, i ≠ j → ∀ a ∈ hv1 W (s i, event (E i)), ∀ b ∈ hv1 W (s j, event (E j)), R a b)
    (w : ℝ → Word) : (layer W lam w L).acts.Pairwise R := by
  refine List.pairwise_append.2 ⟨h1, ?_, fun b hb a ha => ?_⟩
  · refine (p.diff_time W).imp_of_mem fun {a b} ha hb hne => ?_
    obtain ⟨i, hi⟩ := p.fresh.1 ha
    obtain ⟨j, hj⟩ := p.fresh.1 hb
    rw [hv_time hi, hv_time hj] at hne
    exact h3 i j (fun h => hne (congrArg s h)) a hi b hj
  · obtain ⟨i, hi⟩ := p.fresh.1 ha
    exact h2 i a hi b hb

theorem side_nd (f : Face) (w : ℝ → Word) (h : ∀ a ∈ old W lam, a.f ≠ f) :
    (side (layer W lam w L) f).Nodup := by
  have hn : ((old W lam).filter fun b => decide (b.f = f)) = [] :=
    List.filter_eq_nil_iff.2 fun b hb => by simp [h b hb]
  change ((old W lam ++ hv W L).filter fun b => decide (b.f = f)).Nodup
  rw [List.filter_append, hn, List.nil_append]
  exact (p.fresh_nd W).filter _

end Play

#print axioms play_of
#print axioms Play.each
#print axioms Play.halves
end FH.QG.SH.B
