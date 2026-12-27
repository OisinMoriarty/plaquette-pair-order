/-
H.8. Right-continuous words, half-open increments, and clipping to an open cube.
A lower-face action has already happened. An upper-face action is still exterior.
No exclusion of actions at integer times.
-/
import FH.R6_Net

open FH.PA FH.PB FH.R6 Filter Topology
noncomputable section
namespace FH.C86B

variable {d J : ℕ} [NeZero d] [NeZero J] {ω : Hs d} {x : Pl d}
variable {s t a b u : ℝ}

/-- Consistency restricted to the events at one site in a given time set. -/
def Fits (ω : Hs d) (x : Pl d) (T : Set ℝ) : Prop :=
  ∀ i, ω.2 i ∈ T → R6.At ω x i → vm ω x (ω.2 i) = inL ω x i

lemma fits_of_cons {S : Pl d → ℝ → Prop} (h : Cons ω S) {T : Set ℝ}
    (hT : ∀ i, ω.2 i ∈ T → S x (ω.2 i)) : Fits ω x T := by
  intro i hi hA
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.1 hA
  rw [h i x p hp (hT i hi)]
  unfold inL
  rw [hp]
  rfl

/-- Exact charge at an atom, allowing simultaneous actions at other sites. -/
lemma right_jump (hc : Can J ω) (h : Fits ω x {t}) :
    (vl ω x t).n - (vm ω x t).n = ∑ i, if ω.2 i = t then dnx ω x i else 0 := by
  by_cases hs : ∃ i, ω.2 i = t ∧ R6.At ω x i
  · obtain ⟨m,hm,ha⟩ := hs
    have hv : vl ω x t = outL ω x m := hm ▸ vl_at hc ha
    have hw : vm ω x t = inL ω x m := hm ▸ h m hm ha
    rw [hv, hw, Finset.sum_eq_single m]
    · rw [if_pos hm, dnx, if_pos ha]
    · intro i _ him
      by_cases eq : ω.2 i = t
      · rw [if_pos eq, dnx, if_neg fun hit => him (at_uniq hc (eq.trans hm.symm) hit ha)]
      · rw [if_neg eq]
    · exact fun hn => absurd (Finset.mem_univ m) hn
  · push_neg at hs
    have hv : vl ω x t = vm ω x t := by
      by_cases hex : ∃ i, ω.2 i ≤ t ∧ R6.At ω x i
      · obtain ⟨i,h1,h2,h3⟩ := last_ex (· ≤ t) hex
        rw [vl_last h1 h2 h3, vm_last (lt_of_le_of_ne h1 fun he => hs i he h2)
          h2 fun j hj => h3 j hj.le]
      · push_neg at hex
        rw [vl_none hex, vm_none fun j hj => hex j hj.le]
    rw [hv, sub_self]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    split_ifs with hi
    · exact if_neg (hs i hi)
    · rfl

/-- The microscopic interval identity at one site, without taking limits in either time. -/
theorem vl_interval (hc : Can J ω) (hst : s ≤ t) (h : Fits ω x (Set.Ioc s t)) :
    (vl ω x t).n - (vl ω x s).n =
      ∑ i, if s < ω.2 i ∧ ω.2 i ≤ t then dnx ω x i else 0 := by
  rcases hst.eq_or_lt with he | hl
  · subst t
    rw [sub_self]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun hi => (not_lt_of_ge hi.2) hi.1).symm
  have hoo := tele hc (x := x) _ hl rfl fun i hi hj => h i ⟨hi, hj.le⟩
  have hat := right_jump hc (x := x) (t := t) fun i he =>
    h i ⟨he.symm ▸ hl, le_of_eq he⟩
  rw [← sub_add_sub_cancel (vl ω x t).n (vm ω x t).n (vl ω x s).n,
    hat, hoo, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (ω.2 i) t with hi | hi | hi
  · simp only [hi.ne, if_false, hi, hi.le, zero_add]
  · simp [hi, hl]
  · simp [hi.ne', not_lt_of_ge hi.le, not_le_of_gt hi]

/-- Applied to a full consistent history in the cell numbered k. -/
theorem cell_word (hc : Can J ω) (h : cls J ω) (x : Pl d) (k : Fin J)
    (s t : ℝ) (_hs : 0 ≤ s) (hst : s ≤ t) (_ht : t ≤ 1) :
    (vl ω x (k + t)).n - (vl ω x (k + s)).n =
      ∑ i, if (k : ℝ) + s < ω.2 i ∧ ω.2 i ≤ k + t then R6.dA (ω.1.2.2 i) x else 0 := by
  rw [vl_interval hc (x := x) (add_le_add_left hst (k : ℝ)) (fits_of_cons h.1 fun _ _ => trivial)]
  simp only [dnx_eq]

/-- Every finite word is constant on some right neighbourhood of each time. -/
theorem vl_right (ω : Hs d) (x : Pl d) (u : ℝ) :
    ∀ᶠ t in 𝓝[≥] u, vl ω x t = vl ω x u := by
  have ev : ∀ᶠ t in 𝓝[≥] u, ∀ i, ω.2 i ≤ t ↔ ω.2 i ≤ u := by
    refine eventually_all.mpr fun i => ?_
    rcases le_or_gt (ω.2 i) u with hi | hi
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_true (hi.trans ht) hi
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)] with t ht
      exact iff_of_false (not_le_of_gt ht) (not_le_of_gt hi)
  filter_upwards [ev] with t ht
  unfold vl
  simp only [ht]

/-- Contribution from the open interval (a,b), cut off at a right-continuous sample u.
The lower face uses the right word and the upper face uses the left word. -/
theorem clipped (hc : Can J ω) (hab : a < b) (h : Fits ω x (Set.Ioo a b)) (u : ℝ) :
    (∑ i, if (a < ω.2 i ∧ ω.2 i < b) ∧ ω.2 i ≤ u then dnx ω x i else 0) =
      (if a < u ∧ u < b then (vl ω x u).n else 0) -
      (if a < u then (vl ω x a).n else 0) + (if b ≤ u then (vm ω x b).n else 0) := by
  rcases le_or_gt u a with hua | hau
  · rw [if_neg (fun q => (not_lt_of_ge hua) q.1), if_neg (not_lt_of_ge hua),
      if_neg (not_le_of_gt (hua.trans_lt hab)), sub_zero, add_zero]
    exact Finset.sum_eq_zero fun i _ => if_neg fun q => (not_lt_of_ge (q.2.trans hua)) q.1.1
  rcases lt_or_ge u b with hub | hbu
  · have hh : Fits ω x (Set.Ioc a u) :=
      fun i hi => h i ⟨hi.1, hi.2.trans_lt hub⟩
    rw [if_pos ⟨hau,hub⟩, if_pos hau, if_neg (not_le_of_gt hub),
      add_zero, vl_interval hc hau.le hh]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr ⟨fun q => ⟨q.1.1,q.2⟩, fun q => ⟨⟨q.1,q.2.trans_lt hub⟩,q.2⟩⟩ rfl rfl
  · rw [if_neg (fun q => (not_lt_of_ge hbu) q.2), if_pos hau, if_pos hbu,
      zero_sub, add_comm, ← sub_eq_add_neg, tele hc (x := x) _ hab rfl fun i hi hj => h i ⟨hi,hj⟩]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr ⟨And.left, fun q => ⟨q,q.2.le.trans hbu⟩⟩ rfl rfl

end FH.C86B
#print axioms FH.C86B.fits_of_cons
#print axioms FH.C86B.right_jump
#print axioms FH.C86B.vl_interval
#print axioms FH.C86B.cell_word
#print axioms FH.C86B.vl_right
#print axioms FH.C86B.clipped
