import FH.U22_Edge
import FH.P12_Mismatch
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22 FH.T22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y₀ : Fixd} {P : Params} {c : Case} {w : Wit} {f₀ : Flag}
    {h₀ : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A B C D L M N K U V₀ q₀ t r u α β γ δ σ η κ ζ ε τ ξ kmax cq Cq Df0 CA : ℝ}
    {n j k d m l a b : ℕ} {p q z : Pos} {S : Finset Pos} {o : Fin 3}
    {F : Field} {H : Observer} {e f g W : Sheet} {R : Patch} {T : Tile}
    {ph : Phase} {X₀ v₀ : V3} {W₀ : R12.Panel}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q₁ : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞} {X₁ : FHG.Fix3} {Cs ps : ℝ}

def wall (R : Patch) (H : Observer) (o : Fin 3) :=
  R.edge (field H o) (turn o (sources H)) (fun _ _ => R.m)

theorem broaden (R : Patch) (H : Observer) (o : Fin 3) :
    R.center (field H o) (fun _ _ => R.m) =
      bulk H o (2^R.m) R.a R.b + Thin.mismatch R H o R.m := by
  change mix X (2^R.m) (plate R.a R.b (field H o).nx) =
    mix X (2^R.m) (plate R.a R.b (Thin.rigid H o)) + _
  simp [Thin.mismatch,plate,map_sub,add_sub_cancel]

theorem decomp (h : Honest μ H) (hi : Margin H.Q S o (2^R.m) R.a R.b)
    (hl : μ.live fl) (hp : p ∈ S) :
    |R.raw (field H o) fl p| ≤ |wall R H o fl p| +
      (|bulk H o (2^R.m) R.a R.b fl p| + |Thin.mismatch R H o R.m fl p|) := by
  rw [R.decompose (d:=fun _ _ => R.m) (h.local_eq hi) hl hp le_rfl,broaden,Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))

def error (R : Patch) (H : Observer) (o : Fin 3) (L : ℕ) : Sheet :=
  fun fl p => |R12.cost H o L R.a R.b fl p| + |wall R H o fl p| +
    |Thin.mismatch R H o R.m fl p|

theorem error_nn (R : Patch) (H : Observer) (o : Fin 3) (L : ℕ) (fl : FreeList) (p : Pos) :
    0 ≤ error R H o L fl p := by unfold error;positivity

#print axioms decomp
end FH.U22
