/- Single-cell placement estimate, with the same density constant as F.12. -/
import FH.I17_Capture
import FH.P12_Density
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
open FH.QG.SH.Gauge
namespace Grid
variable (g : Grid) {p q : Cell} {a b : ℤ} {s₀ : ℝ}
variable {A₀ : R12.Panel} {ρ : Cnd} {ph : Phase}
variable {J κ₀ A M ε : ℝ} {j₀ : ℕ}

def signal (W : Wit) (fl : FreeList) (A₀ : R12.Panel) (z₀ : V3) (u : ℝ) (p : Cell) :=
  (g.capture A₀ z₀ u p).indicator fun _ =>
    if Trigger g.n W fl (g.slab p) then (1:ℝ≥0∞) else 0

theorem single (hJ : 0 < J) (hκ : 0 < κ₀) (hk : κ₀ ≤ κ)
    (hd : 0 < D) (hu : D ≤ J*u) (W : Wit) (fl : FreeList)
    (A₀ : R12.Panel) (z₀ : V3) (p : Cell) :
    R12.Env κ u (g.signal W fl A₀ z₀ u p)
      (er (R12.spread J κ₀ / D^3 * score g.n W fl (g.slab p))) := by
  have m := g.ms (A₀:=A₀) (z₀:=z₀) (u:=u) (p:=p)
  unfold signal score
  by_cases t : Trigger g.n W fl (g.slab p)
  swap
  · simpa [t] using R12.Env.zero κ u
  simp only [if_pos t]
  refine ⟨_,measurable_const.indicator m,?_,Eventually.of_forall fun _ => le_rfl⟩
  unfold placeE
  rw [lintegral_indicator_const m,one_mul,
    ENNReal.ofReal_mul (div_nonneg (R12.spread_pos hJ hκ).le (by positivity))]
  refine (mul_le_mul_left' (Measure.restrict_le_self _) _).trans ?_
  rw [g.volume_cap,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 128),← mul_assoc]
  have k : er 128 ≤ er 512 ^ 3 := by
    rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 512)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact mul_le_mul_right' ((mul_le_mul_left' k _).trans (R12.density_ratio hJ hκ hk hd hu)) _

#print axioms single
end Grid
end FH.I17
