/-
Two ordinary horizontal moves at the same clock in adjacent rows.
Both have their inverses at a second clock. All coordinates are in
one fundamental domain, with neither clock on a station.
-/
import FH.Weak_Fixed
import FH.Outer_Mass
import FH.PB_Pref
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Twin
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}


structure Patch (d : ℕ) where
  x : ℤ
  y : ℤ
  hx : 0 ≤ x ∧ x + 1 < d
  hy : 0 ≤ y ∧ y + 1 < d

structure Clock (J : ℕ) where
  j : ℤ
  lo : 0 ≤ j
  hi : j + 1 ≤ J

namespace Patch

def bit (r : Bool) : ℤ := if r then 1 else 0
def z (B : Patch d) (r l : Bool) : Site := (B.x + bit l,B.y + bit r)
def p (B : Patch d) (r l : Bool) := tp d (B.z r l)

omit [NeZero d] in
theorem domain (B : Patch d) (r l) : inW d (B.z r l) := by
  have := B.hx
  have := B.hy
  cases r <;> cases l <;> simp [z,bit,inW] <;> omega

theorem eq (B : Patch d) {r l r' l'} (h : B.p r l = B.p r' l') :
    r = r' ∧ l = l' := by
  have he := tp_inj (B.domain r l) (B.domain r' l') h
  obtain ⟨u,v⟩ := Prod.mk.inj he
  have hbit : Function.Injective bit := by
    intro x y
    cases x <;> cases y <;> simp [bit]
  exact ⟨hbit (add_left_cancel v),hbit (add_left_cancel u)⟩

def mid (l : Bool) : Letter := if l then .d else .e
def source (f l : Bool) : Letter := if f then mid l else .c
def target (f l : Bool) : Letter := if f then .c else mid l

def ev (B : Patch d) (r f : Bool) : EvT d :=
  ⟨.move (B.z r false) true (source f false) (source f true) (target f false) (target f true),
   evo_mem.mpr ⟨mem_dom.mpr (by
     have h := B.domain r false
     exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩),by cases f <;> decide⟩⟩
def act (B : Patch d) (r f : Bool) : Ac d := .inl (B.ev r f)

theorem view (B : Patch d) (r f : Bool) :
    uo (B.act r f) =
      [(B.p r false,source f false,target f false),(B.p r true,source f true,target f true)] := by
  simp [act,ev,uo,FreeEvent.units,nbr,p,z,bit]

theorem member (B : Patch d) (r f l : Bool) :
    (B.p r l,source f l,target f l) ∈ uo (B.act r f) := by
  rw [view]; cases l <;> simp

theorem extract (B : Patch d) {r f : Bool} {v} (h : v ∈ uo (B.act r f)) :
    ∃ l, v = (B.p r l,source f l,target f l) := by
  rw [view] at h
  rcases List.mem_cons.1 h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,List.mem_singleton.1 h⟩

theorem touch (B : Patch d) (r f l : Bool) :
    tu (B.act r f) (B.p r l) = some (source f l,target f l) := by
  unfold tu
  rw [view]
  have h : B.p r false ≠ B.p r true := fun e => by cases (B.eq e).2
  cases l <;> simp [h]

theorem row (B : Patch d) {r s f f' : Bool} {u v}
    (hu : u ∈ uo (B.act r f)) (hv : v ∈ uo (B.act s f')) (e : u.1 = v.1) : r = s := by
  obtain ⟨l,rfl⟩ := B.extract hu
  obtain ⟨l',rfl⟩ := B.extract hv
  exact (B.eq (l:=l) (l':=l') e).1

end Patch

namespace Clock
omit [NeZero J]
def t (C : Clock J) (f : Bool) : ℝ := C.j + if f then 2/3 else 1/3
theorem inside (C : Clock J) (f : Bool) : C.t f ∈ cellTime C.j := by
  cases f <;> norm_num [t,cellTime]
theorem bounds (C : Clock J) (f : Bool) : 0 < C.t f ∧ C.t f < J := by
  have l : (0:ℝ) ≤ C.j := by exact_mod_cast C.lo
  have u : (C.j:ℝ)+1 ≤ J := by exact_mod_cast C.hi
  cases f <;> norm_num [t] <;> constructor <;> linarith
theorem order (C : Clock J) : C.t false < C.t true := by norm_num [t]
theorem inj (C : Clock J) : Function.Injective C.t := by
  intro i j
  cases i <;> cases j <;> first | exact fun _ => rfl | exact fun h => (C.order.ne h).elim |
    exact fun h => (C.order.ne' h).elim
end Clock

end FH.RiskH.Twin
#print axioms FH.RiskH.Twin.Patch.row
