/-
Express the interior clock-balanced sum in terms of the actual units of each action.
-/
import FH.CY_TBound
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

theorem linear_units (l : Pl d → ℝ) {a : Ac d}
    (nd : ((uo a).map (·.1)).Nodup) (S : Finset (Pl d)) :
    ∑ x ∈ S, l x * R6.dA a x =
      ((uo a).map fun u => if u.1 ∈ S then
        l u.1 * ((u.2.2.n:ℝ) - u.2.1.n) else 0).sum := by
  unfold R6.dA tu
  generalize uo a = L at nd ⊢
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.map_cons,List.sum_cons,← ih nd.2]
    have h : ∀ x, ((((u::L).find? fun u => decide (u.1=x)).map (·.2)).elim 0
        fun p => p.2.n-p.1.n) = (if x=u.1 then u.2.2.n-u.2.1.n else 0) +
        (((L.find? fun u => decide (u.1=x)).map (·.2)).elim 0
          fun p : Letter × Letter => p.2.n-p.1.n) := by
      intro x
      by_cases hx : u.1 = x
      · have t : L.find? (fun u => decide (u.1=x)) = none :=
          List.find?_eq_none.mpr fun v hv q => nd.1 (List.mem_map.mpr
            ⟨v,hv,(of_decide_eq_true q).trans hx.symm⟩)
        rw [List.find?_cons_of_pos (by simp [hx]),t,if_pos hx.symm]
        simp
      rw [List.find?_cons_of_neg (by simp [hx]),if_neg (Ne.symm hx),zero_add]
    simp_rw [h,Int.cast_add,mul_add]
    rw [Finset.sum_add_distrib]
    simp only [Int.cast_ite,Int.cast_zero,Int.cast_sub,mul_ite,mul_zero,Finset.sum_ite_eq']

omit [NeZero J] in
theorem cost_in {a : ℝ × Ac d} (v : Fin 3 → ℝ)
    (i : inA V.1 J a) (h : gd a.2) :
    cost V.1 J v a = ((uo a.2).map fun u =>
      (lifted V.1 v u.1 - v 2 * spanT V.1 J a.1) * ((u.2.2.n:ℝ) - u.2.1.n)).sum := by
  unfold cost localStep deltaQ
  simp only [if_pos i.1]
  rw [linear_units (fun x => lifted V.1 v x - v 2 * spanT V.1 J a.1)
    (uo_nd (FH.RiskH.Bridge.width V).2.2 h)]
  exact congrArg List.sum (List.map_congr_left fun u m => if_pos (mem_bs.mpr (i.2 _ m)))

omit [NeZero d] [NeZero J] in
theorem unB_real (G : Finset (MkB d J)) (f : ℝ × Ac d → ℝ) :
    ((unB G).map f).sum = ∑ z ∈ G, z.act.elim 0 f := by
  unfold unB
  rw [← Finset.sum_map_toList]
  generalize G.toList = L
  induction L with
  | nil => rfl
  | cons z L ih => cases h : z.act <;> simp [h,ih]

#print axioms cost_in
end FH.CY
