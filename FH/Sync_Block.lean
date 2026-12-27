/-
The first action in a block is the prescribed correction. At an active site
the last action is the retained free event. Otherwise these agree.
-/
import FH.Sync_Canon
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

def stop (a : HB d J) (c : ℝ → Pl d → ℝ) (r : ℝ) (x : Pl d) :=
  if ∃ p, Active a r x p then r else c r x

omit S [NeZero J] in
theorem stop_upper (a : HB d J) (c : ℝ → Pl d → ℝ) (r : ℝ) (x : Pl d) :
    stop a c r x ≤ max r (c r x) := by unfold stop; split <;> simp

omit [NeZero J] in
theorem stop_lower (r : ℝ) (x : Pl d) : c r x ≤ stop a c r x := by
  unfold stop
  split
  · rename_i h
    obtain ⟨p,e,he,_⟩ := h
    exact (before S he x).le
  · exact le_rfl

omit [NeZero J] in
theorem gap (hr : r ∈ X) (hs : s ∈ X) (hrs : r < s) (x : Pl d) :
    stop a c r x < c s x :=
  lt_of_le_of_lt (stop_upper _ _ _ _) ((S.plan.sep _ hr _ hs hrs x x).trans_le (min_le_right _ _))

theorem modes {z : Ac d} {p} (hm : (t,z) ∈ acs (play S).1) (hu : tu z x = some p) :
    ∃ r ∈ X, (t = c r x ∧ p.1 = vm a.1 x r) ∨ (t = stop a c r x ∧ t = r ∧ Active a r x p) := by
  rcases (played S _).mp hm with ⟨e,he,rfl⟩|⟨r,hr,y,ht,rfl⟩
  · have u : Active a t x p := ⟨e,he,hu⟩
    refine ⟨t,S.full _ _ he,.inr ⟨?_,rfl,u⟩⟩
    exact (if_pos (show ∃ q, Active a t x q from ⟨p,u⟩)).symm
  · obtain ⟨rfl,rfl⟩ := pres_only hu
    exact ⟨r,hr,.inl ⟨ht,rfl⟩⟩

theorem at_block {i} (hi : R6.At (play S).1 x i) :
    ∃ r ∈ X, (play S).1.2 i = c r x ∨ (play S).1.2 i = stop a c r x := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨r,hr,h⟩ := modes S (mem_acs'.mpr ⟨i,rfl⟩) hp
  exact ⟨r,hr,h.imp And.left And.left⟩

theorem at_bounds {i} (hi : R6.At (play S).1 x i) :
    ∃ r ∈ X, c r x ≤ (play S).1.2 i ∧ (play S).1.2 i ≤ stop a c r x := by
  obtain ⟨r,hr,h⟩ := at_block S hi
  exact ⟨r,hr,h.elim (fun p => p.symm ▸ ⟨le_rfl,stop_lower S _ _⟩)
    (fun p => p.symm ▸ ⟨stop_lower S _ _,le_rfl⟩)⟩

theorem at_end (hr : r ∈ X) (x : Pl d) :
    vl (play S).1 x (stop a c r x) = finalL a r x := by
  unfold stop
  split
  · rename_i h
    obtain ⟨p,hp⟩ := h
    have eq := (active_value S hp).2
    obtain ⟨e,he,hu⟩ := hp
    exact (output ((keep S e).mpr he) hu).trans eq.symm
  · rename_i h
    exact (output (tick S hr x) (pres_at _ _ _)).trans (dif_neg h)

theorem before_event {p} (h : Active a r x p) : vm (play S).1 x r = p.1 := by
  have v := active_value S h
  obtain ⟨e,he,hu⟩ := h
  have hr := S.full _ _ he
  have step := before S he x
  rw [vm_eq_vl step,output (tick S hr x) (pres_at _ _ _)]
  · exact v.1
  intro i lo hi hx
  obtain ⟨s,hs,eq⟩ := at_block S hx
  have e1 : (play S).1.2 i ≤ max s (c s x) :=
    eq.elim (fun u => u ▸ le_max_right _ _) fun u => u.trans_le (stop_upper _ _ _ _)
  have e2 : c s x ≤ (play S).1.2 i :=
    eq.elim (fun u => u.ge) fun u => (stop_lower S s x).trans u.ge
  rcases lt_trichotomy s r with hlt|rfl|hgt
  · exact (not_lt.mpr (e1.trans ((S.plan.sep s hs r hr hlt x x).le.trans (min_le_right _ _)))) lo
  · rcases eq with u|u
    · exact lo.ne' u
    · rw [u,stop,if_pos (show ∃ q, Active a s x q from ⟨p,e,he,hu⟩)] at hi
      exact lt_irrefl _ hi
  · exact (not_lt.mpr ((le_max_left _ _).trans ((S.plan.sep r hr s hs hgt x x).le.trans
      ((min_le_right _ _).trans e2)))) hi

end FH.RiskH.Sync
#print axioms FH.RiskH.Sync.at_end
#print axioms FH.RiskH.Sync.before_event
