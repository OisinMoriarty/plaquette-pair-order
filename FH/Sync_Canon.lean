/-
Sort by the unchanged torus key. Every free action keeps its time, and
every new prescribed action is alone on its clock.
-/
import FH.Sync_Core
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

omit [NeZero J] in
theorem ticket_lt (hr : r ∈ X) (hs : s ∈ X) (h : r < s) (x y : Pl d) :
    c r x < c s y :=
  lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le (S.plan.sep r hr s hs h x y) (min_le_right _ _))

omit [NeZero J] in
theorem distinct (hr : r ∈ X) (hs : s ∈ X) (h : c r x = c s y) : r = s ∧ x = y := by
  rcases lt_trichotomy r s with lt|rfl|gt
  · exact ((ticket_lt S hr hs lt x y).ne h).elim
  · exact ⟨rfl,S.plan.inj _ hr h⟩
  · exact ((ticket_lt S hs hr gt y x).ne h.symm).elim

omit [NeZero J] in
theorem avoid (hr : r ∈ X) (hs : s ∈ X) (x : Pl d) : c r x ≠ s := by
  rcases lt_trichotomy r s with lt|rfl|gt
  · exact ne_of_lt (lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le (S.plan.sep _ hr _ hs lt x x) (min_le_left _ _)))
  · by_cases eq : r = H
    · subst r; exact ne_of_gt (S.plan.late x)
    exact ne_of_lt (S.plan.early _ hr eq x)
  · exact ne_of_gt (lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le (S.plan.sep _ hs _ hr gt x x) (min_le_right _ _)))

omit [NeZero J] in
theorem single {u v : Ac d} (hu : (t,u) ∈ acts a X c) (hv : (t,v) ∈ acts a X c) :
    u = v := by
  rcases (acts_iff _).1 hu with ⟨e,he,rfl⟩|⟨r,hr,x,et,rfl⟩ <;>
    rcases (acts_iff _).1 hv with ⟨f,hf,rfl⟩|⟨s,hs,y,ew,rfl⟩
  · rw [S.simple t e f trivial trivial he hf]
  · exact (avoid S hs (S.full _ _ he) y ew.symm).elim
  · exact (avoid S hr (S.full _ _ hf) x et.symm).elim
  · obtain ⟨rfl,rfl⟩ := distinct S hr hs (et.symm.trans ew)
    rfl

def scene (a : HB d J) (X : Finset ℝ) (c : ℝ → Pl d → ℝ) : Hs d :=
  mkH a.1.1.2.1 (skt (acts a X c).toList)

theorem canon : Can J (scene a X c) := by
  refine can_mk (Finset.nodup_toList _) ?_ ?_ ?_
  · rintro ⟨t,z⟩ hp
    rcases (acts_iff _).mp (Finset.mem_toList.mp hp) with ⟨e,he,_⟩|⟨r,hr,x,rfl,_⟩
    · exact time_mem he
    · exact ⟨S.plan.pos _ hr x,S.plan.lim _ hr x⟩
  · rintro ⟨t,z⟩ hp
    rcases (acts_iff _).mp (Finset.mem_toList.mp hp) with ⟨e,_,rfl⟩|⟨r,hr,x,_,rfl⟩
    · exact trivial
    · exact ⟨x,_,_,0,rfl⟩
  · rintro ⟨t,u⟩ hu ⟨s,v⟩ hv hne he
    change t = s at he
    subst s
    exact (hne (Prod.ext rfl (single S (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hv)))).elim

def play (S : Setup a X H c) : HB d J := ⟨scene a X c,canon S⟩

theorem played (z : Ac d) :
    (t,z) ∈ acs (play S).1 ↔
      (∃ e : EvT d, (t,.inl e) ∈ acs a.1 ∧ z = .inl e) ∨
      ∃ r ∈ X, ∃ x : Pl d, t = c r x ∧ z = prescribe a r x := by
  rw [← acts_iff]
  unfold play scene
  rw [acs_mkH',(skt_pm _).mem_iff,Finset.mem_toList]

theorem keep (e : EvT d) : (r,.inl e) ∈ acs (play S).1 ↔ (r,.inl e) ∈ acs a.1 := by
  rw [played]
  simp [prescribe]

theorem simple : Simple (play S).1 :=
  fun t e f _ _ he hf => S.simple t e f trivial trivial ((keep S e).mp he) ((keep S f).mp hf)

theorem tick (hr : r ∈ X) (x : Pl d) : (c r x,prescribe a r x) ∈ acs (play S).1 :=
  (played S _).mpr (.inr ⟨r,hr,x,rfl,rfl⟩)

end FH.RiskH.Sync
#print axioms FH.RiskH.Sync.canon
#print axioms FH.RiskH.Sync.simple
