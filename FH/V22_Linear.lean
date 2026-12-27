/- Coordinate resolution for the marked volume current, including edges and vertical wires. -/
import FH.SH_ZObserve
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

variable {y N : ℝ} {u₀ : FluxSys} {ι : Type} {I : Finset ι} {μ : Mean}

theorem here (Q : Box) (b z : Vec) (x : Site) (t : ℝ) (i : Fin 3) :
    step Q (b+z) x t i = step Q b x t i + step Q z x t i := by
  unfold step;split <;> simp

theorem wire_line (Q : Box) (b z : Vec) (v d : Node) :
    edgeWire (step Q (b+z)) v d = edgeWire (step Q b) v d + edgeWire (step Q z) v d := by
  simp only [edgeWire,here]
  rw [intervalIntegral.integral_add (step_int ..) (step_int ..),
    intervalIntegral.integral_add (step_int ..) (step_int ..)]
  ring

theorem wire_flow (Q : Box) (b z : Vec) (G : Graph) (e : Fin G.E) :
    flow (step Q (b+z)) G e = flow (step Q b) G e + flow (step Q z) G e := by
  simp only [flow,edgeFlow,wire_line,here]
  ring

theorem here_move (Q : Box) (b z : Vec) (y : Ev) :
    horizontal (step Q (b+z)) y = horizontal (step Q b) y + horizontal (step Q z) y := by
  rcases y with ⟨t,e⟩
  cases e with
  | pin => simp [horizontal,mvE]
  | move x o a₁ a₂ a₃ a₄ =>
    cases o <;> simp only [horizontal,mvE,Bool.false_eq_true,if_false,if_true,here,add_mul]

theorem vert (P : Params) (H Q : Box) (b : Vec) (u : Word) (l : List Timed) :
    vertical P (step Q b) H u l = b 2 * vertical P (step Q (axis 2)) H u l := by
  have h (x : Site) (t : ℝ) :
      step Q b x t 2 = step Q (b 2 • axis 2) x t 2 := by unfold step;split <;> simp [axis]
  rw [← step_vert]
  simp only [vertical,totalWire,wire,h]

theorem reading_add (P : Params) (h : MHist) (Q : Box) (b z : Vec) :
    reading P h Q (b+z) = reading P h Q b + reading P h Q z := by
  classical
  unfold reading FH.QG.SH.MF.current aggregate
  rw [show ∀ x y v t u d : ℝ, x+y+v+(t+u+d) = (x+t)+(y+u)+(v+d) by intros;ring]
  congr 1
  · congr 1
    · rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by split <;> simp [wire_flow]
    · simp only [lst,List.map_ofFn,List.sum_ofFn,Function.comp_apply,here_move,Finset.sum_add_distrib]
  · rw [vert _ _ _ (b+z),vert _ _ _ b,vert _ _ _ z,Pi.add_apply,add_mul]

theorem reading_dot (P : Params) (h : MHist) (Q : Box) (b : Vec) :
    reading P h Q b = ∑ i, b i * reading P h Q (axis i) := by
  have g : b = b 0 • axis 0 + b 1 • axis 1 + b 2 • axis 2 := by
    ext j;fin_cases j <;> simp [axis]
  rw [congrArg (reading P h Q) g,reading_add,reading_add,Fin.sum_univ_three]
  simp only [reading_smul,add_assoc]

#print axioms reading_add
#print axioms reading_dot
end FH.V22
