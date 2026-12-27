/-
Read the previous block without assuming legality. This proves in turn that
each correction has the right input, every original free action is legal,
and the whole revised torus closes at the time seam.
-/
import FH.Sync_Block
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
theorem point (i : Fin a.1.1.1) : a.1.2 i ∈ X :=
  S.full _ _ (mem_acs'.mpr ⟨i,rfl⟩)

theorem left (hr : r ≤ J)
    (lo : ∀ s ∈ X, s < r → stop a c s x < t)
    (hi : ∀ s ∈ X, r ≤ s → t ≤ c s x) : vm (play S).1 x t = vm a.1 x r := by
  let B := X.filter fun s => s < r
  by_cases h : B.Nonempty
  · let b := B.max' h
    obtain ⟨hb,br⟩ := Finset.mem_filter.mp (B.max'_mem h)
    have old : vm a.1 x r = vl a.1 x b := by
      apply vm_eq_vl br
      intro i l u _
      exact l.not_ge (Finset.le_max' B _ (Finset.mem_filter.mpr ⟨point S i,u⟩))
    have new : vm (play S).1 x t = vl (play S).1 x (stop a c b x) := by
      apply vm_eq_vl (lo b hb br)
      intro i l u he
      obtain ⟨s,hs,hs₁,hs₂⟩ := at_bounds S he
      have lt : s < r := lt_of_not_ge fun q => u.not_ge ((hi s hs q).trans hs₁)
      have sb : s ≤ b := Finset.le_max' B _ (Finset.mem_filter.mpr ⟨hs,lt⟩)
      have le : stop a c s x ≤ stop a c b x :=
        sb.eq_or_lt.elim (fun p => by rw [p]) fun p => (gap S hs hb p x).le.trans (stop_lower S b x)
      exact l.not_ge (hs₂.trans le)
    rw [old,new,at_end S hb,finalL,if_neg (br.trans_le hr).ne]
  · have old : vm a.1 x r = a.1.1.2.1 x :=
      vm_none fun i l _ => h ⟨_,Finset.mem_filter.mpr ⟨point S i,l⟩⟩
    rw [old,vm_none]
    · rfl
    intro i u he
    obtain ⟨s,hs,hs₁,_⟩ := at_bounds S he
    have lt : s < r := lt_of_not_ge fun q => u.not_ge ((hi s hs q).trans hs₁)
    exact h ⟨s,Finset.mem_filter.mpr ⟨hs,lt⟩⟩

theorem at_start (hr : r ∈ X) (x : Pl d) : vm (play S).1 x (c r x) = vm a.1 x r := by
  have rJ : r ≤ J := le_of_not_gt fun h => (S.plan.lim _ hr x).not_ge
    (le_of_lt (lt_of_le_of_lt (le_max_left _ _)
      ((S.plan.sep _ S.last _ hr h x x).trans_le (min_le_right _ _))))
  refine left S rJ (fun s hs lt => gap S hs hr lt x) ?_
  intro s hs h
  exact h.eq_or_lt.elim (fun p => by rw [p]) fun p => (ticket_lt S hr hs p x x).le

theorem consistent : Cons (play S).1 (fun _ _ => True) := by
  intro i x p hu _
  obtain ⟨r,hr,h⟩ := modes S (mem_acs'.mpr ⟨i,rfl⟩) hu
  rcases h with ⟨eq,z⟩|⟨_,eq,h⟩
  · rw [eq,at_start S hr,z]
  · rw [eq]
    exact before_event S h

omit [NeZero J] S in
theorem end_clock (a : HB d J) (c : ℝ → Pl d → ℝ) (x : Pl d) : stop a c J x = c J x := by
  refine if_neg ?_
  rintro ⟨p,e,he,_⟩
  exact lt_irrefl _ (time_mem he).2

theorem closed : cls J (play S).1 := by
  refine ⟨consistent S, fun x => ?_⟩
  have post : stop a c J x < J := (end_clock a c x).trans_lt (S.plan.lim _ S.last x)
  have last : vm (play S).1 x J = vl (play S).1 x (stop a c J x) := by
    apply vm_eq_vl post
    intro i lt _ he
    obtain ⟨s,hs,_,hs₂⟩ := at_bounds S he
    have le : s ≤ J := le_of_not_gt fun h => (S.plan.lim _ hs x).not_ge
      (le_of_lt (lt_of_le_of_lt (le_max_left _ _)
        ((S.plan.sep _ S.last _ hs h x x).trans_le (min_le_right _ _))))
    exact lt.not_ge (hs₂.trans (le.eq_or_lt.elim (fun p => by rw [p])
      fun p => (gap S hs S.last p x).le.trans (stop_lower S J x)))
  rw [vl_pre (le_refl (J:ℝ)),last,at_end S S.last,finalL,if_pos rfl]
  · rfl
  · exact fun i h _ _ => ((play S).2.tm i).2.not_ge h

end FH.RiskH.Sync
#print axioms FH.RiskH.Sync.closed
