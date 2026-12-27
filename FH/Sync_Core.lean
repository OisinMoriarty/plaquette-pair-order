/-
One transition at every site just before each old clock (just after the
upper face). A free event keeps its exact time, capitalizing on simplicity.
The last group of corrections closes the history at the time seam.
-/
import FH.Sync_Clock
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Sync
open Classical Lens General
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box}
  {a b : HB d J} {r s t H : ℝ} {x y : Pl d} {X : Finset ℝ}
  {c : ℝ → Pl d → ℝ}

structure Setup (a : HB d J) (X : Finset ℝ) (H : ℝ) (c : ℝ → Pl d → ℝ) : Prop where
  simple : Simple a.1
  noH : ∀ e : EvT d, (H,.inl e) ∉ acs a.1
  full : ∀ r z, (r,z) ∈ acs a.1 → r ∈ X
  last : (J:ℝ) ∈ X
  plan : Plan J H X c

def Active (a : HB d J) (r : ℝ) (x : Pl d) (p : Letter × Letter) : Prop :=
  ∃ e : EvT d, (r,.inl e) ∈ acs a.1 ∧ tu (.inl e : Ac d) x = some p

def finalL (a : HB d J) (r : ℝ) (x : Pl d) :=
  if r = J then a.1.1.2.1 x else vl a.1 x r

def loadL (a : HB d J) (r : ℝ) (x : Pl d) :=
  if h : ∃ p, Active a r x p then h.choose.1 else finalL a r x

def prescribe (a : HB d J) (r : ℝ) (x : Pl d) : Ac d :=
  .inr ([(x,vm a.1 x r,loadL a r x)],some 0,decide ((0:ℤ) ≠ 0))

def acts (a : HB d J) (X : Finset ℝ) (c : ℝ → Pl d → ℝ) : Finset (ℝ × Ac d) :=
  ((acs a.1).toFinset.filter fun z => z.2.isLeft) ∪
    X.biUnion (fun r => Finset.univ.image fun x : Pl d => (c r x,prescribe a r x))

omit [NeZero J] in
theorem acts_iff (z : Ac d) :
    (t,z) ∈ acts a X c ↔
      (∃ e : EvT d, (t,.inl e) ∈ acs a.1 ∧ z = .inl e) ∨
      ∃ r ∈ X, ∃ x : Pl d, t = c r x ∧ z = prescribe a r x := by
  simp only [acts,Finset.mem_union,Finset.mem_filter,List.mem_toFinset,
    Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq]
  apply or_congr
  · cases z <;> simp
  · exact exists_congr fun r => and_congr_right fun _ =>
      exists_congr fun x => and_congr eq_comm eq_comm

omit [NeZero J] in
theorem pres_at (a : HB d J) (r : ℝ) (x : Pl d) :
    tu (prescribe a r x) x = some (vm a.1 x r,loadL a r x) := by
  simp [tu,prescribe,uo]

omit [NeZero J] in
theorem pres_only {p} (h : tu (prescribe a r y) x = some p) :
    y = x ∧ p = (vm a.1 x r,loadL a r x) := by
  have hh := tu_mem h
  simp [prescribe,uo] at hh
  obtain ⟨rfl,rfl⟩ := hh
  exact ⟨rfl,rfl⟩

omit [NeZero J] in
theorem time_mem {z : Ac d} (h : (t,z) ∈ acs a.1) : 0 < t ∧ t < J := by
  obtain ⟨i,hi⟩ := mem_acs'.mp h
  rw [← (Prod.mk.inj hi).1]
  exact a.2.tm i

theorem output {z : Ac d} {p} (h : (t,z) ∈ acs a.1) (hu : tu z x = some p) :
    vl a.1 x t = p.2 := by
  obtain ⟨i,hi⟩ := mem_acs'.mp h
  obtain ⟨eq,eq'⟩ := Prod.mk.inj hi
  rw [← eq'] at hu
  have ha : R6.At a.1 x i := by unfold R6.At; rw [hu]; rfl
  rw [← eq,vl_at a.2 ha]
  unfold outL
  rw [hu]
  rfl

variable (S : Setup a X H c)
include S

theorem active_value {p} (h : Active a r x p) :
    loadL a r x = p.1 ∧ finalL a r x = p.2 := by
  have v : ∃ q, Active a r x q := ⟨p,h⟩
  obtain ⟨e,he,hp⟩ := h
  obtain ⟨f,hf,hq⟩ := v.choose_spec
  have eq := S.simple r f e trivial trivial hf he
  rw [eq,hp] at hq
  rw [loadL,dif_pos v,← Option.some.inj hq,finalL,if_neg (time_mem he).2.ne]
  exact ⟨rfl,output he hp⟩

omit [NeZero J] in
theorem before {e : EvT d} (h : (r,.inl e) ∈ acs a.1) (x : Pl d) : c r x < r :=
  S.plan.early r (S.full _ _ h) (fun p => S.noH e (p ▸ h)) x

end FH.RiskH.Sync
#print axioms FH.RiskH.Sync.active_value
