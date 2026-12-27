/-
FH.Sc7_Cap. Arbitrary marker lists in the potential and the product of skew factors are both included.
-/
import FH.Tm7_Potential
import FH.Tm7_Skew
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g l q C A Λ r₀ ε : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {L : List ℝ} {f : FreeList → ℝ≥0∞} {Φ : MPot} {X : Fixd}
  {ext : ExtM} {rk : RankRule} {G : Graph} {H : ℝ≥0∞} {Fl : List Flag}

theorem cap (h : |y.s| ≤ 1/4) (h0 : ∀ i, (ev i).ok Q.sites) (ts : Fin n → ℝ) :
    FHG.skewF y ⟨n,ts,ev⟩ ≤ E n := by
  have t : ∀ i, er (1 + y.s * FHG.skw y.hor (ev i)) ≤ E 1 := by
    intro i
    have x : |FHG.skw y.hor (ev i)| ≤ 2 := by
      have a := h0 i
      cases e : ev i with
      | pin => simp [FHG.skw]
      | move x b a' k r t =>
        rw [e] at a
        exact FHG.skw_le _ _ _ _ _ _ _ a.2.2
    have d : |y.s * FHG.skw y.hor (ev i)| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul h x (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp d).2,Real.add_one_le_exp 1])
  have j := Finset.prod_le_prod' (s:=Finset.univ) (fun i _ => t i)
  rwa [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← E_nat] at j

theorem incident [FHGR.U.Item3] (hc : Q.IsCube) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hn : Tm7.norm ε Φ) (hz : ∀ x m, Φ ∅ x m = 0)
    (e : ExtM) (m : Marks) (x : History) :
    |PhiOnM Φ Q e m x| ≤ 3*Q.vol := by
  refine le_trans ?_ ((mul_le_of_le_one_left (by linarith [vol_nn Q]) h1) :
    ε * (3*Q.vol) ≤ 3*Q.vol)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Tm7.cube_cells hc) h0)
  obtain ⟨β,n1,n2⟩ := hn
  cases e with
  | open_ =>
    exact (FHGR.U.inc_sum (v := fun X => Φ X x m) (fun X => n1 X x m) n2 (BR.cellsOf Q)
      Q.inside fun X hX h0 => BR.inside_cell hX fun hh => h0 (by rw [hh]; exact hz _ _)).2
  | cond h₀ m₀ =>
    exact (FHGR.U.inc_sum (v := fun X => Φ X (merge h₀ x) (m₀ ++ m)) (fun X => n1 X _ _) n2
      (BR.cellsOf Q) Q.meets fun X hX _ => BR.meets_cell hX).2

#print axioms incident
#print axioms cap
end FH.Sc7
