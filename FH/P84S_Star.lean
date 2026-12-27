/-
Edges and seven-cell stars under a motion. A bond parallel to a turned
axis is anchored at its old head. The rule is the same for time bonds.
-/
import FH.P84S_Law
import FH.CT_Connected
open FH.HI FH.HR FH.P FH.PA FH.PB FH.AR FH.R6 FH.CT
noncomputable section
namespace FH.P84S

theorem Sign.slot_step (a : Sign) {n : ℕ} [NeZero n] (k : ℤ) (i : Fin n) :
    tj n (((if a.rev then a.slot k (tj n ((i.val:ℤ)+1)) else a.slot k i : Fin n).val : ℤ)+1) =
      if a.rev then a.slot k i else a.slot k (tj n ((i.val:ℤ)+1)) := by
  rw [a.slot_succ,a.slot_low k i]
  cases a.rev <;> simp

namespace Motion
variable {m : Motion} {n : ℕ} [NeZero n] {Z : Finset (Sl n × Fin n)}

def along (m : Motion) (i : Fin 3) : Sign := if i = 0 then m.x else if i = 1 then m.y else m.t

theorem steps (x y t : Fin n) :
    Gate.step (J:=n) (((x,y),t) : Sl n × Fin n) 0 = ((tj n ((x.val:ℤ)+1),y),t) ∧
    Gate.step (J:=n) (((x,y),t) : Sl n × Fin n) 1 = ((x,tj n ((y.val:ℤ)+1)),t) ∧
    Gate.step (J:=n) (((x,y),t) : Sl n × Fin n) 2 = ((x,y),tj n ((t.val:ℤ)+1)) :=
  ⟨Prod.ext (Prod.ext rfl (CT.tj_plain y)) rfl,Prod.ext (Prod.ext (CT.tj_plain x) rfl) rfl,rfl⟩

theorem slot_up (a : Sign) (k : ℤ) (j : Fin n) : a.slot (k+1) j =
    if a.rev then a.slot k (tj n ((j.val:ℤ)+1)) else a.slot k j := by
  rw [a.slot_succ,a.slot_low k j]
  cases a.rev <;> simp

theorem rc_mid (z : Sl n × Fin n) (i : Fin 3) :
    m.rc (d:=n) (J:=n) (z,some i) = if (m.along i).rev then (m.mb (Gate.step z i),some i)
      else (m.mb z,some i) := by
  obtain ⟨⟨x,y⟩,t⟩ := z
  obtain ⟨s0,s1,s2⟩ := steps x y t
  have b1 : ∀ x y t : Fin n, m.mb ((x,y),t) = ((m.x.slot 0 x,m.y.slot 0 y),m.t.slot 1 t) :=
    fun _ _ _ => rfl
  fin_cases i
  · have r : m.rc (d:=n) (J:=n) (((x,y),t),some 0) =
        (((m.x.slot (0+1) x,m.y.slot 0 y),m.t.slot 1 t),some 0) := by simp only [rc,off]; rfl
    refine r.trans ?_
    change _ = if m.x.rev then (m.mb (Gate.step ((x,y),t) 0),some 0) else _
    rw [s0,b1,b1,slot_up]
    split <;> rfl
  · have r : m.rc (d:=n) (J:=n) (((x,y),t),some 1) =
        (((m.x.slot 0 x,m.y.slot (0+1) y),m.t.slot 1 t),some 1) := by simp only [rc,off]; rfl
    refine r.trans ?_
    change _ = if m.y.rev then (m.mb (Gate.step ((x,y),t) 1),some 1) else _
    rw [s1,b1,b1,slot_up]
    split <;> rfl
  · have r : m.rc (d:=n) (J:=n) (((x,y),t),some 2) =
        (((m.x.slot 0 x,m.y.slot 0 y),m.t.slot (1+1) t),some 2) := by simp only [rc,off]; rfl
    refine r.trans ?_
    change _ = if m.t.rev then (m.mb (Gate.step ((x,y),t) 2),some 2) else _
    rw [s2,b1,b1,slot_up]
    split <;> rfl

theorem step_turn (z : Sl n × Fin n) (i : Fin 3) :
    Gate.step (if (m.along i).rev then m.mb (Gate.step z i) else m.mb z) i =
      if (m.along i).rev then m.mb z else m.mb (Gate.step z i) := by
  obtain ⟨⟨x,y⟩,t⟩ := z
  obtain ⟨s0,s1,s2⟩ := steps x y t
  have b1 : ∀ x y t : Fin n, m.mb ((x,y),t) = ((m.x.slot 0 x,m.y.slot 0 y),m.t.slot 1 t) :=
    fun _ _ _ => rfl
  fin_cases i
  · change Gate.step (if m.x.rev then m.mb (Gate.step ((x,y),t) 0) else _) 0 =
      if m.x.rev then _ else m.mb (Gate.step ((x,y),t) 0)
    have a := m.x.slot_step 0 x
    rw [s0,b1,b1]
    split at a <;> rename_i r <;> simp only [r,if_true,if_false,Bool.false_eq_true]
    all_goals rw [(steps _ _ _).1]; exact congrArg (fun u => (((u,_),_) : Sl n × Fin n)) a
  · change Gate.step (if m.y.rev then m.mb (Gate.step ((x,y),t) 1) else _) 1 =
      if m.y.rev then _ else m.mb (Gate.step ((x,y),t) 1)
    have a := m.y.slot_step 0 y
    rw [s1,b1,b1]
    split at a <;> rename_i r <;> simp only [r,if_true,if_false,Bool.false_eq_true]
    all_goals rw [(steps _ _ _).2.1]; exact congrArg (fun u => (((_,u),_) : Sl n × Fin n)) a
  · change Gate.step (if m.t.rev then m.mb (Gate.step ((x,y),t) 2) else _) 2 =
      if m.t.rev then _ else m.mb (Gate.step ((x,y),t) 2)
    have a := m.t.slot_step 1 t
    rw [s2,b1,b1]
    split at a <;> rename_i r <;> simp only [r,if_true,if_false,Bool.false_eq_true]
    all_goals rw [(steps _ _ _).2.2]; exact congrArg (fun u => (((_,_),u) : Sl n × Fin n)) a

theorem mem_moved {z : Sl n × Fin n} : m.mb z ∈ Z.image m.mb ↔ z ∈ Z :=
  ⟨fun h => by obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h; exact mb_inj e ▸ hw,
    Finset.mem_image_of_mem _⟩

theorem star_mem (c : RC n n) :
    m.rc c ∈ SZr n n (Z.image m.mb) ↔ c ∈ SZr n n Z := by
  obtain ⟨z,_|i⟩ := c
  · rw [m.rc_none]
    exact Gate.node_mem.trans (mem_moved.trans Gate.node_mem.symm)
  · rw [rc_mid]
    have s := step_turn (m:=m) z i
    rw [show ((z,some i) : RC n n) ∈ SZr n n Z ↔ _ from Gate.mid_mem]
    cases e : (m.along i).rev
    · simp only [e,Bool.false_eq_true,if_false] at s ⊢
      refine Gate.mid_mem.trans ?_
      rw [s,mem_moved,mem_moved]
    · simp only [e,if_true] at s ⊢
      refine Gate.mid_mem.trans ?_
      rw [s,mem_moved,mem_moved,or_comm]

theorem star_image : SZr n n (Z.image m.mb) = (SZr n n Z).image m.rc := by
  ext c
  constructor
  · intro h
    refine Finset.mem_image.mpr ⟨m.rc c,?_,m.rc_rc c⟩
    exact (star_mem _).mp (by rwa [m.rc_rc])
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (star_mem _).mpr hx

theorem connected (g : FH.A.Hist.CConn (cadj (nbS n) n true) Z) :
    FH.A.Hist.CConn (cadj (nbS n) n true) (Z.image m.mb) := by
  have near : ∀ b c : Sl n × Fin n, cadj (nbS n) n true b c → cadj (nbS n) n true (m.mb b) (m.mb c) := by
    have one : ∀ (b : Sl n × Fin n) (i : Fin 3),
        cadj (nbS n) n true (m.mb b) (m.mb (Gate.step b i)) := by
      intro b i
      have s := step_turn (m:=m) b i
      apply (PB.cadj_iff n n _ _).mpr
      refine ⟨i,?_⟩
      cases e : (m.along i).rev <;> simp only [e,Bool.false_eq_true,if_false,if_true] at s
      · exact .inl s
      · exact .inr s
    intro b c h
    obtain ⟨i,rfl|rfl⟩ := (PB.cadj_iff n n _ _).mp h
    · exact one _ _
    · apply (PB.cadj_iff n n _ _).mpr
      obtain ⟨j,h⟩ := (PB.cadj_iff n n _ _).mp (one c i)
      exact ⟨j,h.symm⟩
  refine ⟨g.1.image _,fun x hx y hy => ?_⟩
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact Relation.ReflTransGen.lift m.mb (fun b c h =>
    ⟨Finset.mem_image_of_mem _ h.1,Finset.mem_image_of_mem _ h.2.1,near _ _ h.2.2⟩) (g.2 u hu v hv)
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.star_image
#print axioms FH.P84S.Motion.connected
