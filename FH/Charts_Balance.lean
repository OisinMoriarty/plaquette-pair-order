/-
Evaluate the routing identity at a vertex. Projection to the first
coordinate is signed current, and projection to the second coordinate
counts both incidences since subtraction equals addition modulo two.
-/
import FH.Charts_Index
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Charts
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Wire Classical
open FHG (V3)
variable {d J : ℕ} {Q : Box} {V : CbB d J}
variable {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
variable {x y : Pl d} {t : ℝ} {j : Fin J}

theorem demand_lift (Q : Box) (m : MkB d J) :
    demand m = ((lift Q m).dn - (lift Q m).src,(lift Q m).dpar) := by
  cases m <;> rfl

theorem load_mem [NeZero J] (hm : m ∈ G) : load G m = demand m := by
  rw [load,Finset.sum_apply,Finset.sum_eq_single m]
  · simp
  · intro p _ he; simp [he]
  · intro h
    cases m with
    | ps | ed => rw [atV_apply,if_pos rfl]; rfl
    | un => exact (h (Finset.mem_filter.mpr ⟨hm,rfl⟩)).elim

theorem sum_net (l : List (Leg d J)) :
    (l.map Leg.net).sum = ∑ i : Fin l.length, (l.get i).net := by
  rw [← List.sum_ofFn]
  have h := List.map_ofFn (f:=l.get) (g:=Leg.net)
  rw [List.ofFn_get] at h
  exact congrArg List.sum h

theorem net_node (l : List (Leg d J)) (v : Fin (size l)) (i : Fin l.length) :
    (l.get i).net (code l v) =
      (if stop l i = v then (l.get i).c else 0) -
      (if start l i = v then (l.get i).c else 0) := by
  rw [Leg.net,Pi.sub_apply,atV_apply,atV_apply]
  have h₁ : (l.get i).p = code l v ↔ start l i = v := by
    rw [← code_start l i];exact (code_inj l).eq_iff
  have h₂ : (l.get i).q = code l v ↔ stop l i = v := by
    rw [← code_stop l i];exact (code_inj l).eq_iff
  simp only [h₁,h₂]

theorem rule [NeZero d] [NeZero J] (Q : Box) (h : Fine G l) (v : Fin (size l)) :
    FHG.LocalRule (graph Q l) v := by
  have hn := h.net
  rw [sum_net] at hn
  have he := congrFun hn (code l v)
  rw [Finset.sum_apply,load_mem (included h (in_nodes _ _)),demand_lift Q] at he
  simp only [net_node] at he
  have h₁ := congrArg (AddMonoidHom.fst ℤ (ZMod 2)) he
  have h₂ := congrArg (AddMonoidHom.snd ℤ (ZMod 2)) he
  rw [map_sum] at h₁ h₂
  unfold FHG.LocalRule
  constructor
  · rw [← Finset.sum_sub_distrib]
    refine Eq.trans ?_ h₁
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if stop l i = v then (l.get i).c.1 else 0) -
      (if start l i = v then (l.get i).c.1 else 0) = _
    split_ifs <;> rfl
  · refine Eq.trans ?_ h₂
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if stop l i = v then (l.get i).c.2 else 0) +
      (if start l i = v then (l.get i).c.2 else 0) = _
    rw [map_sub,CharTwo.sub_eq_add]
    split_ifs <;> rfl
end FH.RiskH.Charts
#print axioms FH.RiskH.Charts.rule

