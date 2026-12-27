/-
The re-encoding keeps every free event, both one-sided words at every
clock and the initial word. It makes every prescribed action start at
the actual left limit with zero source, in all histories, with no
assertion that the free actions themselves are legal.
-/
import FH.Weak_Map
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Weak
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

variable {ν : HB d J} {x : Pl d}

theorem toFix (ν : HB d J) (x : Pl d) : Tags ν.1 (fix ν).1 x := by
  intro i hi
  obtain ⟨j,e⟩ := mem_acs'.1 (repaired.2 ⟨i,rfl⟩ :
    fixAt ν.1 i ∈ acs (fix ν).1)
  have et := congrArg Prod.fst e
  have ea : (fix ν).1.1.2.2 j = trim ν.1 (ν.1.2 i) (ν.1.1.2.2 i) :=
    congrArg Prod.snd e
  have r := reads_at (ω:=ν.1) (t:=ν.1.2 i) (x:=x) (ν.2.gd i)
  refine ⟨j,?_,et,?_⟩
  · unfold FH.R6.At
    rw [ea,r.1]; exact hi
  · unfold outL
    rw [ea,r.2]

theorem ofFix (ν : HB d J) (x : Pl d) : Tags (fix ν).1 ν.1 x := by
  intro i hi
  obtain ⟨j,e⟩ := repaired.1 (mem_acs'.2 ⟨i,rfl⟩ :
    ((fix ν).1.2 i,(fix ν).1.1.2.2 i) ∈ acs (fix ν).1)
  have et := congrArg Prod.fst e
  have ea : trim ν.1 (ν.1.2 j) (ν.1.1.2.2 j) = (fix ν).1.1.2.2 i :=
    congrArg Prod.snd e
  have r := reads_at (ω:=ν.1) (t:=ν.1.2 j) (x:=x) (ν.2.gd j)
  refine ⟨j,?_,et,?_⟩
  · unfold FH.R6.At at hi
    rw [←ea,r.1] at hi; exact hi
  · unfold outL
    rw [←ea,r.2]

theorem before (ν : HB d J) (x : Pl d) (t : ℝ) :
    vm (fix ν).1 x t = vm ν.1 x t :=
  tags_vm (ω:=fix ν) (ω':=ν) (ofFix ν x) (toFix ν x) rfl t

theorem after (ν : HB d J) (x : Pl d) (t : ℝ) :
    vl (fix ν).1 x t = vl ν.1 x t :=
  tags_vl (ω:=fix ν) (ω':=ν) (ofFix ν x) (toFix ν x) rfl t

omit [NeZero J] in
theorem free_same {a : Ac d} (ha : isMk a = false) (ν : HB d J) (t : ℝ) :
    (t,a) ∈ acs ν.1 ↔ (t,a) ∈ acs (fixH ν.1) := by
  have id (i : Fin ν.1.1.1) : trim ν.1 (ν.1.2 i) (ν.1.1.2.2 i) = a ↔ ν.1.1.2.2 i = a := by
    have g := ν.2.gd i
    cases e : ν.1.1.2.2 i with
    | inl f => rfl
    | inr p =>
      rw [e] at g
      obtain ⟨z,u,v,s,rfl⟩ := g
      constructor <;> rintro rfl <;> simp [trim,isMk] at ha
  rw [repaired]
  simp only [acs,List.mem_ofFn,fixAt,Prod.mk.injEq,id]

theorem same (ν : HB d J) (X : Finset (RC d J)) : ag X ν (fix ν) :=
  ⟨fun x t _ _ _ => ⟨(after ν x t).symm,fun _ f _ => free_same f ν t⟩,
    fun _ _ => rfl⟩

def Normal (ω : Hs d) : Prop :=
  ∀ t a, (t,a) ∈ acs ω → isMk a = true →
    ∃ (x : Pl d) (v : Letter), a = .inr ([(x,vm ω x t,v)],some 0,false)

theorem normal (ν : HB d J) : Normal (fix ν).1 := by
  intro t a ha he
  obtain ⟨i,hi⟩ := repaired.1 ha
  unfold fixAt at hi
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
  have hi := ν.2.gd i
  cases h : ν.1.1.2.2 i with
  | inl p => simp [h,trim,isMk] at he
  | inr p =>
    rw [h] at hi
    obtain ⟨z,u,v,s,rfl⟩ := hi
    refine ⟨z,v,?_⟩
    rw [before]
    rfl

end FH.RiskH.Weak
#print axioms FH.RiskH.Weak.same
#print axioms FH.RiskH.Weak.normal
