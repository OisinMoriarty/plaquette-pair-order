/-
Temporal faces have no cut actions. Their count deviations are controlled pointwise by the trace, leaving only checkerboard words.
-/
import FH.DT_Two
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Squares
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j : ℕ} {r t x : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {Φ : ℕ → History → ℝ} {w : V3_D} {o : Site}

def frozen (R : Finset Site) (w : Word) : Prop :=
    (∀ i ∈ R, (w i).single = true) ∧ ∀ i ∈ R, ∀ j ∈ R, adjacent i j → w i ≠ w j

theorem alt {R : Finset Site} {w : Word} : frozen R w ↔ ¬ Mobile R w := by
  have sb (a : Letter) : a.single = true ↔ a.blank ≠ true := by cases a <;> decide
  constructor
  · rintro ⟨u,v⟩ (⟨i,hi,bi⟩|⟨i,hi,j,hj,adj,_,e⟩)
    · exact (sb _).1 (u i hi) bi
    · exact v i hi j hj adj e
  · intro a
    have u (i) (hi : i ∈ R) := (sb (w i)).2 (fun b => a (Or.inl ⟨i,hi,b⟩))
    exact ⟨u,fun i hi j hj n e => a (Or.inr ⟨i,hi,j,hj,n,u i hi,e⟩)⟩

theorem blocked {R : Finset Site} {w : Word} (a : frozen R w) {i k : Site}
    (hi : i ∈ R) (hk : k ∈ R) (h : adjacent i k) (c d : Letter) :
    ordMove (w i) (w k) c d = false := by
  have u := a.1 i hi
  have v := a.1 k hk
  have p := a.2 i hi k hk h
  generalize w i = x at *
  generalize w k = y at *
  cases x <;> cases y <;> simp_all [Letter.single,ordMove,Letter.blank]

def frozenL (r : ℝ) (j : ℕ) (Q : Box) (lam : Record) : ℝ :=
  ∑ T ∈ (tilesAt j).filter (fun T => T.f.temporal = true),
    if frozen (T.sites Q) lam.whi then r^3 else 0
theorem frozen_nn (hr : 0 ≤ r) : 0 ≤ frozenL r j Q lam :=
  Finset.sum_nonneg fun T _ => by split_ifs <;> positivity

theorem hp (ht : 0 < t) : 0 < hfun t := by unfold hfun; positivity
theorem count_tr (hr : 0 < r) (ht : 0 < t) (hx : t*r^2 ≤ |x|) :
    r^3 ≤ (hfun t)⁻¹ * (r^3*hfun (x/r^2)) := by
  have u : t ≤ |x/r^2| := by
    rw [abs_div,abs_of_nonneg (sq_nonneg r),le_div_iff₀ (by positivity)]
    exact hx
  have l : hfun t ≤ hfun (x/r^2) := by
    unfold hfun
    rw [abs_of_pos ht,← sq_abs (x/r^2)]
    gcongr
  rw [le_inv_mul_iff₀ (hp ht),mul_comm]
  exact mul_le_mul_of_nonneg_left l (by positivity)

theorem bt_le (hr : 0 < r) (hh : 0 < P.h₀) :
    btL P r j Q (cutRec m y h) ≤ (hfun P.h₀)⁻¹*trL P r j Q (cutRec m y h) +
      frozenL r j Q (cutRec m y h) := by
  rw [btL,frozenL,trL,Finset.sum_filter,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  have n : 0 ≤ (hfun P.h₀)⁻¹ * (r^3*hfun (flux P Q (cutRec m y h) T / r^2)) := by
    have := hp hh
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (le_min (sq_nonneg _) (abs_nonneg _)))
  by_cases ht : T.f.temporal = true
  swap
  · simp only [if_neg ht,add_zero]
    exact n
  rw [if_pos ht,if_pos ht]
  by_cases a : frozen (T.sites Q) (cutRec m y h).whi
  · rw [if_pos a,if_pos (Or.inl (alt.1 a))]
    exact le_add_of_nonneg_left n
  rw [if_neg a,add_zero]
  split_ifs with b
  swap
  · exact n
  apply count_tr hr hh
  have hf : |flux P Q (cutRec m y h) T| = |(NP Q (cutRec m y h).whi T : ℝ) -
      P.ν * (T.sites Q).card| := by
    unfold flux
    rw [no_time_act ht]
    cases e : T.f <;> simp [e,Face.temporal] at ht
    all_goals simp [cutRec_words,sumDn]
    exact abs_sub_comm _ _
  rw [hf]
  exact b.resolve_left (fun u => a (alt.2 u))

theorem bt_mix (hr : 0 < r) (hh : 0 < P.h₀) (ms : MeasT Φ m) :
    mix P Φ m w o (cutX m hm (btL P r j)) ≤
    er (hfun P.h₀)⁻¹ * mix P Φ m w o (cutX m hm (trL P r j)) +
      mix P Φ m w o (cutX m hm (frozenL r j)) := by
  rw [← mix_smul _ ENNReal.ofReal_ne_top,← mix_add ms (jm_tr.smul _)]
  refine mix_mono (fun y h => le_trans (ENNReal.ofReal_le_ofReal (bt_le hr hh)) ?_)
  have f := hp hh
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (trL_nn hr.le)) (frozen_nn hr.le),
    ENNReal.ofReal_mul (by positivity)]
  exact le_rfl
end Squares
end FH.DT
#print axioms FH.DT.Squares.blocked
#print axioms FH.DT.Squares.bt_mix

