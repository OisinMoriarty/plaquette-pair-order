import FH.S22_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}
variable {τ : ℝ} {Y : Fixd} {P : Params}

theorem envConst (p : 0 < u) (A : ℝ) : R12.Env (1/8) u (fun _ => er A) (er A) :=
  ⟨_,measurable_const,(placeE_const (by positivity) _).le,Eventually.of_forall fun _ => le_rfl⟩

theorem envMul {f : V3 → ℝ} (h : R12.Env (1/8) u (fun v => er (f v)) (er A))
    (p : 0 ≤ B) : R12.Env (1/8) u (fun v => er (B*f v)) (er (B*A)) := by
  obtain ⟨g,hg,z,e⟩ := h
  refine ⟨fun v => er B*g v,measurable_const.mul hg,?_,?_⟩
  · rw [placeE,lintegral_const_mul _ hg, mul_left_comm,←placeE,ENNReal.ofReal_mul p]
    exact mul_le_mul_left' z _
  filter_upwards [e] with v a
  rw [ENNReal.ofReal_mul p]
  exact mul_le_mul_left' a _

theorem envAdd {f : V3 → ℝ} (h : R12.Env (1/8) u (fun v => er (f v)) (er A))
    (q : 0 < u) (a : 0 ≤ A) (p : 0 ≤ B) :
    R12.Env (1/8) u (fun v => er (f v + B)) (er (A+B)) := by
  rw [ENNReal.ofReal_add a p]
  exact (h.add (envConst q B)).shrink (Eventually.of_forall fun v => ENNReal.ofReal_add_le)

#print axioms envMul
#print axioms envAdd
end FH.S22
