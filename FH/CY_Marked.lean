/-
Prescribed units are recognized exactly by the mark list on each trial cube.
-/
import FH.CY_Normal
import FH.PC_A10
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {Q : Box}
  {hor : Bool} {g g' u χ t R : ℝ} {G : Finset (MkB d J)} {e : ExB d J}
  {ω : Hs d} {h : HB d J}

variable {Ω Ω' : Pl d → ℝ → Prop} {A : Finset (MkB d J)}
  {h' : HB d J} {X Y : Finset (RC d J)} {a : ℝ × Ac d}

def Around (Ω : Pl d → ℝ → Prop) (Q : Box) (J : ℕ) : Prop :=
  ∀ x (t : ℝ), 0 ≤ t → t < J → inS Q x → inT Q J t → Ω x t

theorem act_some {z : MkB d J} (hz : z.act = some a) :
    isMk a.2 = true ∧ ∃ v ∈ uo a.2, z.cell = cellR (v.1,a.1) := by
  cases z <;> simp only [MkB.act,reduceCtorEq] at hz
  rw [←Option.some.inj hz]
  exact ⟨rfl,_,List.mem_singleton_self _,rfl⟩

omit [NeZero J] in
theorem units_exist {x : Ac d} (h : gd x) : ∃ v, v ∈ uo x := by
  rcases x with ⟨x,_⟩ | p
  · cases x <;> simp [uo,FreeEvent.units]
  obtain ⟨a,b,u,s,rfl⟩ := h
  exact ⟨_,List.mem_singleton_self _⟩

omit [NeZero J] in
theorem ordinary_zero {x : Ac d} (h : gd x) (hc : ¬ charged x) (mk : isMk x ≠ true) :
    dnA x = 0 := by
  rcases x with ⟨f,hf⟩|p
  · cases f with
    | pin => exact False.elim (hc rfl)
    | move x o a b a' b' =>
      have ok : ordMove a b a' b' = true := (evo_mem.mp hf).2
      simp only [dnA,uo,FreeEvent.units,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      cases a <;> cases b <;> cases a' <;> cases b' <;> first | rfl | exact absurd ok (by decide)
  obtain ⟨x,a,b,s,rfl⟩ := h
  exact False.elim (mk rfl)

theorem mark_at (dG : ∀ z ∈ G, 0 < dep Q z.cell) (ha : a ∈ unB G) :
    isMk a.2 = true ∧ inA Q J a ∧ ∃ v ∈ uo a.2, 0 < a.1 ∧ a.1 < J := by
  obtain ⟨z,hz,h⟩ := mem_unB.mp ha
  refine ⟨(act_some h).1,mark_in h (dG z hz) (dep_in Q),?_⟩
  cases z <;> simp only [MkB.act,reduceCtorEq] at h
  rename_i x t i j s
  rw [←Option.some.inj h]
  exact ⟨_,List.mem_singleton_self _,t.2⟩

theorem Normal.mark_occurs (u : Normal Ω h G) (c : Around Ω Q J)
    (dG : ∀ z ∈ G, 0 < dep Q z.cell) (ha : a ∈ unB G) : a ∈ acs h.1 := by
  obtain ⟨_,i,v,hv,p,l⟩ := mark_at dG ha
  exact u.units a ha v hv (c _ _ p.le l (i.2 v hv) i.1)

theorem Normal.marked (u : Normal Ω h G) (c : Around Ω Q J)
    (dG : ∀ z ∈ G, 0 < dep Q z.cell) :
    ((acs h.1).filter fun a => decide (inA Q J a ∧ isMk a.2 = true)).Perm (unB G) := by
  have nd : (acs h.1).Nodup := (srt_pw h.2).imp (fun {_ _} i e => i.ne (congrArg _ e))
  have nd' : (unB G).Nodup := G.nodup_toList.filterMap fun _ _ _ h k => FH.PC.act_inj h k
  refine (List.perm_ext_iff_of_nodup (nd.filter _) nd').mpr ?_
  intro a
  rw [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨ha,i,m⟩
    obtain ⟨j,rfl⟩ := mem_acs'.mp ha
    obtain ⟨v,hv⟩ := units_exist (h.2.gd j)
    exact (u.clean _ ha v hv (c _ _ (h.2.tm j).1.le (h.2.tm j).2 (i.2 v hv) i.1)).2 m
  intro ha
  obtain ⟨m,i,_⟩ := mark_at dG ha
  exact ⟨u.mark_occurs c dG ha,i,m⟩

#print axioms Normal.marked
end FH.CY
