/- Exact reduction of F.22 to a finite-level bound. The number of levels may be chosen after the price limit. -/
import FH.V22_Tail
import FH.V22_Recover
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {h : MHist} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}

def Coarse (rk : RankRule) (Y : Fixd) (kmax cq Cq : ℝ) : Prop :=
  ∃ Df0, ∀ {cs ws es q q₀ ℓ md gg},
    Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg → ∀ j, ∀ᶠ n in atTop,
      (ws n).EC rk (cs n) (es n).cnd (front rk (cs n) j) ≤ er (1/8)

theorem normalized (hy : FixOk Y) (hm : FH.U.MeasOk rk) (h : FH.U.F_17bv rk Y)
    (k : Coarse rk Y kmax cq Cq) : Normalized rk Y kmax cq Cq := by
  obtain ⟨D,v⟩ := tails (kmax:=kmax) (cq:=cq) (Cq:=Cq) hy h
  obtain ⟨D',u⟩ := k
  refine ⟨max D D',?_⟩
  intro cs ws es q q₀ ℓ md gg a
  obtain ⟨j,b⟩ := v (a.at_threshold (le_max_left ..))
  filter_upwards [b,u (a.at_threshold (le_max_right ..)) j] with n p r
  exact join hm (a.normal.sq.old.pri n).c11 (a.normal.evm n) p r

theorem of_coarse (hy : FixOk Y) (hm : FH.U.MeasOk rk)
    (hcn : FH.U.Need_CapsNear rk Y) (h6 : FH.U.X.F_6 rk Y)
    (h : FH.U.F_17bv rk Y) (k : Coarse rk Y kmax cq Cq) :
    FH.U.X.Core_F22 rk Y kmax cq Cq :=
  FH.U.X.recover_normalized hy hm hcn h6 (normalized hy hm h k)

#print axioms of_coarse
end FH.V22
