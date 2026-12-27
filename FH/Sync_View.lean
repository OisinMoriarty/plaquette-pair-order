/-
The outgoing letter at every lower endpoint and the incoming letter at
the high endpoint are preserved exactly. At undisturbed intermediate
times both one-sided letters agree.
-/
import FH.Sync_Legal
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Sync
open Classical Lens General
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box}
  {a b : HB d J} {r s t H : ℝ} {x y : Pl d} {X : Finset ℝ}
  {c : ℝ → Pl d → ℝ}

variable (S : Setup a X H c)
include S

theorem high (hh : H ∈ X) (hJ : H < J) (x : Pl d) : vm (play S).1 x H = vm a.1 x H := by
  refine left S hJ.le ?_ ?_
  · intro s hs h
    exact lt_of_le_of_lt (stop_upper _ _ _ _)
      ((S.plan.sep s hs _ hh h x x).trans_le (min_le_left _ _))
  · intro s hs e
    rcases e.eq_or_lt with p|p
    · rw [← p]
      exact (S.plan.late x).le
    exact (le_max_left _ _).trans ((S.plan.sep _ hh _ hs p x x).le.trans (min_le_right _ _))

theorem low (hr : r ∈ X) (ne : r ≠ H) (hJ : r < J) (x : Pl d) :
    vl (play S).1 x r = vl a.1 x r := by
  have le : stop a c r x ≤ r :=
    (stop_upper _ _ _ _).trans (max_le le_rfl (S.plan.early _ hr ne x).le)
  have value := at_end S hr x
  rw [finalL,if_neg hJ.ne] at value
  rcases le.eq_or_lt with eq|lt
  · rw [eq] at value
    exact value
  have free : ∀ i, stop a c r x < (play S).1.2 i → (play S).1.2 i ≤ r → ¬ R6.At (play S).1 x i := by
    intro i u v he
    obtain ⟨s,hs,h1,h2⟩ := at_bounds S he
    have sr : s ≤ r := le_of_not_gt fun h =>
      (lt_of_le_of_lt (le_max_left _ _)
        ((S.plan.sep _ hr _ hs h x x).trans_le (min_le_right _ _))).not_ge (h1.trans v)
    exact u.not_ge (h2.trans (sr.eq_or_lt.elim (fun p => by rw [p])
      fun p => (gap S hs hr p x).le.trans (stop_lower S r x)))
  rw [vl_pre (le_refl r) (fun i l v => free i (lt.trans_le l) v),
    vm_eq_vl lt (fun i l v => free i l v.le),value]

def Safe (X : Finset ℝ) (c : ℝ → Pl d → ℝ) : Set ℝ :=
  {t | ∀ r ∈ X, ∀ x, max r (c r x) < t ∨ t < min r (c r x)}

omit S [NeZero d] [NeZero J] in
theorem Safe.left {t : ℝ} (h : t ∈ Safe X c) (hr : r ∈ X) (lt : r < t) (x : Pl d) :
    max r (c r x) < t := by
  refine (h r hr x).resolve_right ?_
  exact fun q => lt.not_ge (q.trans_le (min_le_left _ _)).le

omit S [NeZero d] [NeZero J] in
theorem Safe.right {t : ℝ} (h : t ∈ Safe X c) (hr : r ∈ X) (le : t ≤ r) (x : Pl d) :
    t < min r (c r x) := by
  refine (h r hr x).resolve_left ?_
  exact fun q => q.not_ge (le.trans (le_max_left _ _))

theorem view (h : t ∈ Safe X c) (ht : t < J) (x : Pl d) :
    vl a.1 x t = vl (play S).1 x t ∧ vm a.1 x t = vm (play S).1 x t := by
  have lo : ∀ s ∈ X, s < t → stop a c s x < t :=
    fun s hs lt => lt_of_le_of_lt (stop_upper _ _ _ _) (Safe.left h hs lt x)
  have hi : ∀ s ∈ X, t ≤ s → t < c s x :=
    fun s hs le => (Safe.right h hs le x).trans_le (min_le_right _ _)
  have eq := (left S ht.le lo (fun s hs p => (hi s hs p).le)).symm
  refine ⟨?_,eq⟩
  have old : vl a.1 x t = vm a.1 x t := by
    refine vl_pre le_rfl (fun i l u _ => ?_)
    exact ((Safe.right h (point S i) l x).trans_le (min_le_left _ _)).not_ge u
  have new : vl (play S).1 x t = vm (play S).1 x t := by
    refine vl_pre le_rfl (fun i l u he => ?_)
    obtain ⟨s,hs,p,q⟩ := at_bounds S he
    rcases lt_or_ge s t with k|k
    · exact (lo s hs k).not_ge (l.trans q)
    · exact (hi s hs k).not_ge (p.trans u)
  rw [old,new,eq]

theorem compare : Compare Finset.univ (Safe X c) a (play S) := by
  refine ⟨?_,fun x t _ ht _ h => view S h ht x⟩
  intro x t _ _ _ u f _
  cases u with
  | inl e => exact (keep S e).symm
  | inr p =>
    have impossible : ∀ w : HB d J, (t,.inr p) ∉ acs w.1 := by
      intro w ha
      obtain ⟨i,hi⟩ := mem_acs'.mp ha
      have hg := w.2.gd i
      rw [(Prod.mk.inj hi).2] at hg
      obtain ⟨e,he⟩ := Rim.move_is_free hg f
      cases he
    exact iff_of_false (impossible a) (impossible _)

end FH.RiskH.Sync
#print axioms FH.RiskH.Sync.compare
#print axioms FH.RiskH.Sync.high
#print axioms FH.RiskH.Sync.low
