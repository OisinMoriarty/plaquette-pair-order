/-
Exact graph units and prescribed source count on the torus.
-/
import FH.CY_GGraph
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] [NeZero J] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

def toTimed (a : ℝ × Ac d) : Timed :=
  ⟨a.1,(uo a.2).map fun u => ⟨base u.1,u.2.1,u.2.2⟩,
    match a.2 with | .inl e => e.1.isPin | .inr r => r.2.2⟩

omit [NeZero J] in
theorem base_tp (x : Site) : base (tp d x) = redT d x := by
  refine (base_red _).symm.trans ?_
  exact (tp_red.mp (tp_val (tp d x)))

omit [NeZero J] in
theorem toTimed_free (u : ℝ) (e : EvT d) :
    toTimed (u, (Sum.inl e : Ac d)) = ⟨u,FHG.tunits d e.1,e.1.isPin⟩ := by
  simp [toTimed,uo,FHG.tunits,List.map_map,Function.comp_def,base_tp]

omit [NeZero J] in
theorem toTimed_point (m : MkB d J) :
    (point m).timed? = m.act.map toTimed := by
  cases m <;> simp [point,FHG.Node.timed?,MkB.act,toTimed,uo]
  apply Bool.eq_iff_iff.mpr
  simp

omit [NeZero J] in
theorem asTimed (L : List (Fin (size l))) :
    (L.filterMap fun v => (point (code l v)).timed?) =
    ((L.map (code l)).filterMap MkB.act).map toTimed := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons,toTimed_point]
    cases ((code l a).act) <;> simp [ih]

def prescribed (Γ : FHG.Graph) := (List.finRange Γ.N).filterMap fun v => (Γ.node v).timed?
def charged (Γ : FHG.Graph) := (Finset.univ.filter fun v => (Γ.node v).src ≠ 0).card

theorem prescribed_perm (h : Fine G l) :
    (prescribed (tour l)).Perm ((unB G).map toTimed) := by
  dsimp only [prescribed,tour]
  rw [asTimed]
  exact List.Perm.map _ ((List.Perm.filterMap _ (FH.RiskH.Charts.enum l)).trans (fewer h))

theorem charged_eq (h : Fine G l) : charged (tour l) = srcs G := by
  unfold charged srcs
  refine Finset.card_bij (fun v _ => code l v) ?_ (fun _ _ _ _ he => code_inj l he) ?_
  · intro v hv
    refine Finset.mem_filter.mpr ⟨included h (in_nodes _ _),?_⟩
    rw [← point_src]
    exact (Finset.mem_filter.mp hv).2
  · intro m hm
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hm
    have hu : m ∈ atoms G := by
      cases m with
      | ps | ed => contradiction
      | un => exact Finset.mem_filter.mpr ⟨hm,rfl⟩
    let v := number l ⟨m,touched h hu⟩
    have hv : code l v = m := by simp [code,v]
    refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hv⟩
    change (point (code l v)).src ≠ 0
    rw [point_src,hv]
    exact hn

#print axioms prescribed_perm
#print axioms charged_eq
end FH.CY.GT
