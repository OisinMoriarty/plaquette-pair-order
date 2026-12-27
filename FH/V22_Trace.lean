/- Compactness of the normalized wall traces with the normalization fixed independently of K. -/
import FH.V22_Sub
import FH.ER_CmpF
import FH.HX_WI
import FH.HX_WK
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd}  {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ}
   {L : FluxSys} {s : ℕ → ℕ} {y N : ℝ}

def wallTrace (c : Case) (w : Wit) (T : Tile) :=
  flux c.P w.Q w.wall T / (c.a*c.D^2)

structure Trace (cs : ℕ → Case) (ws : ℕ → Wit) (L : FluxSys) (N : ℝ) : Prop where
  lim : FluxLim cs (fun n => (ws n).Q) (fun n => (ws n).wall) L
  add : L.Add
  levels : L.E14 (cs 0).P.σ 1
  dual : DualLe L N

def Extract (σ N : ℝ) : Prop :=
  ∀ {rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg},
    Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg → FixOk Y →
    Y.P₀.σ = σ → Regular cs → ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ L, Trace (cs ∘ s) (ws ∘ s) L N

theorem wall_level (r : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (v : Regular cs) (n : ℕ) :
    E15sum Y.P₀.σ (cs n).a (lastLevel (cs n).P.B (cs n).D)
      (wallTrace (cs n) (ws n)) ≤ 1 := by
  have f := r.fails n
  have l := f.cube.2
  have h5 := f.adm.2.1.2.2.2.2.2.2 (by rw [l];exact v.openSide n)
  have x := E15_of_test5 _ _ (by rw [l];exact one_pos.trans (v.large n)) h5.1
  rw [←(r.normal.sq.old.pri n).same.2.2.1]
  rw [l] at x
  exact x

theorem wall_add (r : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (n : ℕ) (T : Tile) (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    wallTrace (cs n) (ws n) T = ((kids T).map (wallTrace (cs n) (ws n))).sum := by
  unfold wallTrace
  rw [flux_add _ (r.fails n).cube.1.1 _ T h1 h2]
  simp only [kids,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

#print axioms wall_level
#print axioms wall_add
end FH.V22
