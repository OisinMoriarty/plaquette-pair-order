/-
Every unit of an exterior action touching the open cylinder is recovered
as a half-action. A single marked unit inside cannot belong to the exterior.
-/
import FH.Proof_Labels
import FH.Proof_Clock
import FH.R6_Real
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

variable {x : Site} {a b : Letter}

abbrev other (Q : Box) (A : Ac d) (x : Site) :=
  x ∉ Q.sites ∧ ∃ v ∈ uo A, v.1 = tp d x ∧ ¬ inS Q v.1

omit [NeZero J] in
theorem crossing_neighbor {A : Ac d} (hg : gd A) (hx : x ∈ Q.sites)
    (hu : (tp d x,a,b) ∈ uo A) (ho : ∃ v ∈ uo A, ¬ inS Q v.1) :
    isMk A = false ∧ (other Q A (x.1-1,x.2) ∨ other Q A (x.1+1,x.2) ∨
    other Q A (x.1,x.2-1) ∨ other Q A (x.1,x.2+1)) := by
  obtain ⟨v,hv,hout⟩ := ho
  have hn : tp d x ≠ v.1 := fun h => hout (h ▸ plain_in hx)
  have mk : ∀ y : Site, tp d y = v.1 → other Q A y :=
    fun y hy => ⟨fun h => hout (hy ▸ plain_in h),v,hv,hy.symm,hout⟩
  cases A with
  | inr p =>
    obtain ⟨z,i,j,s,rfl⟩ := hg
    simp only [uo,List.mem_singleton] at hu hv
    exact False.elim (hn (by rw [hv,← hu]))
  | inl ev =>
    refine ⟨rfl,?_⟩
    obtain ⟨y,he⟩ := ev
    cases y with
    | pin =>
      simp only [uo,FreeEvent.units,List.map_cons,List.map_nil,List.mem_singleton] at hu hv
      exact False.elim (hn (by rw [hv,← hu]))
    | move y h i j i' j' =>
      simp only [uo,FreeEvent.units,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
        or_false] at hu hv
      rcases hu with hu|hu <;> rcases hv with hv|hv
      · exact False.elim (hn (by rw [hv,← hu]))
      · have hxy : tp d x = tp d y := congrArg Prod.fst hu
        cases h
        · right; right; right; apply mk
          rw [hv]
          exact tp_red.mpr (FH.R4.red_nbr (tp_red.mp hxy) false)
        · right; left; apply mk
          rw [hv]
          exact tp_red.mpr (FH.R4.red_nbr (tp_red.mp hxy) true)
      · have hxy : tp d x = tp d (nbr y h) := congrArg Prod.fst hu
        obtain ⟨⟨k,e1⟩,k',e2⟩ := tp_eq.mp hxy
        cases h
        · right; right; left; apply mk
          rw [hv]
          simp only [nbr,if_false,Bool.false_eq_true] at e1 e2
          exact tp_eq.mpr ⟨⟨k,e1⟩,k',by simp only; omega⟩
        · left; apply mk
          rw [hv]
          simp only [nbr,if_true] at e1 e2
          exact tp_eq.mpr ⟨⟨k,by simp only; omega⟩,k',e2⟩
      · exact False.elim (hn (by rw [hv,← hu]))

theorem wall_to_ext (V : CbB d J) (hr : Rok V.1 e) {m : Action}
    (hm : m ∈ (rcB V.1 e).acts) :
    m.u.x ∈ V.1.sites ∧ ∃ A ∈ acs e.2.2.1, inT V.1 J A.1 ∧
      (tp d m.u.x,m.u.a,m.u.a') ∈ uo A.2 ∧ m.t = liftClock V.1 J A.1 := by
  classical
  obtain ⟨A,hA,h⟩ := List.mem_flatMap.mp hm
  obtain ⟨i,he⟩ := mem_acs'.mp hA
  have hv : A.1 ∈ Set.Ioo 0 (J:ℝ) := he ▸ hr.can.tm i
  have hL : V.1.len < J := by
    rw [V.2.1.2.2.2]
    linarith [V.2.2.1,V.2.2.2.2.1]
  split at h
  · rename_i hh
    have hT := (clock_eq hL hv hh.1).symm
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
    obtain ⟨hz,hzu⟩ := List.mem_filter.mp hz
    have hzu' := of_decide_eq_true hzu
    have hU : (tp d z,u.2.1,u.2.2) ∈ uo A.2 := by rw [hzu']; exact hu
    dsimp only at h
    split_ifs at h <;> simp only [List.mem_singleton,List.not_mem_nil] at h <;>
      subst m <;> exact ⟨Finset.mem_toList.mp hz,A,hA,hh.1,hU,hT⟩
  · exact False.elim (List.not_mem_nil h)

theorem ext_to_wall (V : CbB d J) (hr : Rok V.1 e) (hx : x ∈ V.1.sites)
    {A : ℝ × Ac d} (hA : A ∈ acs e.2.2.1) (ht : inT V.1 J A.1)
    (hu : (tp d x,a,b) ∈ uo A.2) :
    ∃ m ∈ (rcB V.1 e).acts, m.u = ⟨x,a,b⟩ ∧ m.t = liftClock V.1 J A.1 := by
  classical
  have ho : ∃ v ∈ uo A.2, ¬ inS V.1 v.1 := by
    by_contra h
    push_neg at h
    exact hr.out A hA ⟨ht,h⟩
  obtain ⟨i,he⟩ := mem_acs'.mp hA
  have hv : A.1 ∈ Set.Ioo 0 (J:ℝ) := he ▸ hr.can.tm i
  have hg : gd A.2 := he ▸ hr.can.gd i
  have hL : V.1.len < J := by
    rw [V.2.1.2.2.2]
    linarith [V.2.2.1,V.2.2.2.2.1]
  obtain ⟨hfree,key⟩ := crossing_neighbor hg hx hu ho
  rw [clock_eq hL hv ht]
  let mk := fun f : Face => (⟨locClock V.1 J A.1,⟨x,a,b⟩,f,faceFoot f x (locClock V.1 J A.1),.half⟩ : Action)
  let L := if other V.1 A.2 (x.1-1,x.2) then [mk .x1lo]
      else if other V.1 A.2 (x.1+1,x.2) then [mk .x1hi]
      else if other V.1 A.2 (x.1,x.2-1) then [mk .x2lo]
      else if other V.1 A.2 (x.1,x.2+1) then [mk .x2hi] else []
  have found : ∃ f : Face, mk f ∈ L := by
    unfold L
    split_ifs with h₁ h₂ h₃ h₄
    · exact ⟨_,List.mem_singleton.mpr rfl⟩
    · exact ⟨_,List.mem_singleton.mpr rfl⟩
    · exact ⟨_,List.mem_singleton.mpr rfl⟩
    · exact ⟨_,List.mem_singleton.mpr rfl⟩
    · exact False.elim (key.elim h₁ (fun h => h.elim h₂ (fun h => h.elim h₃ h₄)))
  obtain ⟨f,hf⟩ := found
  refine ⟨mk f,?_,rfl,rfl⟩
  unfold rcB recT
  dsimp only
  refine List.mem_flatMap.mpr ⟨A,hA,?_⟩
  rw [if_pos ⟨ht,hfree⟩]
  refine List.mem_flatMap.mpr ⟨_,hu,List.mem_flatMap.mpr ⟨x,?_,?_⟩⟩
  · exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hx,decide_eq_true rfl⟩
  · dsimp only [L,other,mk,locClock] at hf
    split_ifs at hf ⊢ <;> exact hf

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.wall_to_ext
#print axioms FH.RiskH.Bridge.ext_to_wall
