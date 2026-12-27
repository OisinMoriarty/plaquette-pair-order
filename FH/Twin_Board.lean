/-
A canonical torus history, at any side and height for which the
patch and clock fit the fundamental domain.
-/
import FH.Twin_Pair
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Twin
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}

variable (B : Patch d) (C : Clock J)
open Patch

def α (B : Patch d) (x : Pl d) : Letter :=
  if ∃ r l, B.p r l = x then .c else .e

def mark (v : Bool × Bool) := (C.t v.2,B.act v.1 v.2)
def stamps := Finset.univ.toList.map (mark B C)
def path := mkH (α B) (skt (stamps B C))

omit [NeZero J] in
theorem inj : Function.Injective (mark B C) := by
  rintro ⟨r,f⟩ ⟨s,b⟩ h
  obtain ⟨et,ea⟩ := Prod.mk.inj h
  have hr : r = s := B.row (B.member r f false) (ea ▸ B.member r f false : (B.p r false,source f false,target f false) ∈ uo (B.act s b)) rfl
  exact Prod.ext hr (C.inj et)

omit [NeZero J] [NeZero d] in
theorem events {a : ℝ × Ac d} : a ∈ stamps B C ↔ ∃ r f, (C.t f,B.act r f) = a := by
  simp [stamps,mark,Prod.exists]

theorem can : Can J (path B C) := by
  refine can_mk ((Finset.nodup_toList _).map (inj B C)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨r,f,rfl⟩ := (events B C).1 ha
    exact C.bounds f
  · intro a ha
    obtain ⟨r,f,rfl⟩ := (events B C).1 ha
    exact True.intro
  · intro a ha b hb ne e u hu v hv q
    obtain ⟨r,f,rfl⟩ := (events B C).1 ha
    obtain ⟨s,b,rfl⟩ := (events B C).1 hb
    exact ne (by rw [show r = s from B.row hu hv q,show f = b from C.inj e])

def hist : HB d J := ⟨path B C,can B C⟩

omit [NeZero J] in
theorem acts {a : ℝ × Ac d} : a ∈ acs (path B C) ↔ ∃ r f, (C.t f,B.act r f) = a := by
  rw [path,acs_mkH',(skt_pm _).mem_iff,events]

omit [NeZero J] in
theorem normalized : Weak.Normal (path B C) := by
  intro t a hm h
  obtain ⟨r,f,he⟩ := (acts B C).1 hm
  rw [← (Prod.mk.inj he).2] at h
  exact (Bool.false_ne_true h).elim

omit [NeZero J] in
theorem at_time (i : Fin (path B C).1.1) {x} (h : At (path B C) x i) :
    ∃ r l f, x = B.p r l ∧ (path B C).2 i = C.t f ∧ (path B C).1.2.2 i = B.act r f := by
  obtain ⟨r,f,he⟩ := (acts B C).1 (mem_acs'.2 ⟨i,rfl⟩)
  have ha : (path B C).1.2.2 i = B.act r f := (Prod.mk.inj he).2.symm
  obtain ⟨v,hv,q⟩ := tu_uo h
  rw [ha] at hv
  obtain ⟨l,rfl⟩ := B.extract hv
  exact ⟨r,l,f,q.symm,(Prod.mk.inj he).1.symm,ha⟩

omit [NeZero J] in
theorem known (r l f : Bool) :
    ∃ i : Fin (path B C).1.1, (path B C).2 i = C.t f ∧
      At (path B C) (B.p r l) i ∧ outL (path B C) (B.p r l) i = target f l := by
  obtain ⟨i,he⟩ := mem_acs'.1 ((acts B C).2 ⟨r,f,rfl⟩)
  have ha : (path B C).1.2.2 i = B.act r f := (Prod.mk.inj he).2
  refine ⟨i,(Prod.mk.inj he).1,?_,?_⟩
  · unfold FH.R6.At; rw [ha,B.touch]; rfl
  · unfold outL; rw [ha,B.touch]; rfl

end FH.RiskH.Twin
#print axioms FH.RiskH.Twin.can
