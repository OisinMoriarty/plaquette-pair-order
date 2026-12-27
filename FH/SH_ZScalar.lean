/-
  Scalar homogeneity of integrated currents and the three coordinate tests.
-/
import FH.SH_ZMean
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}
variable {I : Finset ι} {N : ℕ} {A C V R₀ L W U q ε τ : ℝ} {f g : FreeList → ℝ≥0∞}

def axis (i : Fin 3) : Vec := fun j => if i = j then 1 else 0

theorem axis_norm (i : Fin 3) (a : ℝ) : n3 (a • axis i) = |a| := by
  unfold n3 axis
  fin_cases i <;> simp [Real.sqrt_sq_eq_abs]

theorem unit_axis (i : Fin 3) : n3 (axis i) = 1 := by
  simpa using axis_norm i 1

theorem step_smul (Q : Box) (b : Vec) (x : Site) (t : ℝ) (i : Fin 3) (a : ℝ) :
    step Q (a • b) x t i = a * step Q b x t i := by
  unfold step
  split <;> simp

theorem step_wire (Q : Box) (b : Vec) (v d : Node) (a : ℝ) :
    edgeWire (step Q (a • b)) v d = a * edgeWire (step Q b) v d := by
  simp only [edgeWire,step_smul,intervalIntegral.integral_const_mul,mul_add]

theorem step_flow (Q : Box) (b : Vec) (G : Graph) (e : Fin G.E) (a : ℝ) :
    flow (step Q (a • b)) G e = a * flow (step Q b) G e := by
  simp only [flow,edgeFlow,step_wire,step_smul]
  ring

theorem step_move (Q : Box) (b : Vec) (y : Ev) (a : ℝ) :
    horizontal (step Q (a • b)) y = a * horizontal (step Q b) y := by
  rcases y with ⟨u,e⟩
  cases e with
  | pin => simp [horizontal,mvE]
  | move x o l₁ l₂ l₃ l₄ =>
    cases o <;> simp only [horizontal,mvE,Bool.false_eq_true,if_false,if_true,step_smul,mul_assoc]

theorem step_vert (P : Params) (H Q : Box) (b : Vec) (u : Word) (l : List Timed) (a : ℝ) :
    vertical P (step Q (a • b)) H u l = a * vertical P (step Q b) H u l := by
  simp only [vertical,totalWire,wire,step_smul,mul_assoc,← Finset.mul_sum,
    intervalIntegral.integral_const_mul]

theorem reading_smul (P : Params) (h : MHist) (Q : Box) (b : Vec) (a : ℝ) :
    reading P h Q (a • b) = a * reading P h Q b := by
  classical
  unfold reading current aggregate
  rw [mul_add,mul_add,step_vert]
  congr 2
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp [step_flow]
  · simp only [lst,List.map_ofFn,List.sum_ofFn,Function.comp_apply,step_move,Finset.mul_sum]

#print axioms axis_norm
#print axioms reading_smul
end FH.QG.SH.MF
