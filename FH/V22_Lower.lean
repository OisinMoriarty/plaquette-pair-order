/- Pay for the slope change and the strict failure multiplier on the original witness. -/
import FH.V22_Boundary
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

def TiltLower (c : Case) (w : Wit) (C : ℝ) :=
  logZ (Zo c.P c.g 0 c.Φ w.ext w.Q w.wall) -
    ((C * c.D^(-c.P.δ/2)*c.T : ℝ) : EReal) ≤
    logZ (Zo c.P c.g w.b c.Φ w.ext w.Q w.wall)

def Initial (rk : RankRule) (c : Case) (w : Wit) (y : ℝ) :=
  er (Real.exp (c.P.p*w.Q.vol - c.T*y - c.Hact.toReal*|(w.m:ℝ)|)) ≤
    w.mass rk c fun _ => 1

theorem initial (hf : FH.U.Fails rk Y c w f) (hw : FH.U.WitOk rk w c 1)
    (h : WallLower c w y) (b : TiltLower c w C) :
    Initial rk c w (y + c.D^(-c.P.δ) + C*c.D^(-c.P.δ/2)) := by
  have he : ((Hm c.Hact w.m : ℝ≥0∞) : EReal) = ((c.Hact.toReal*|(w.m:ℝ)|:ℝ):EReal) := by
    rw [← EReal.coe_ennreal_toReal (QG.SH.Gauge.hm_finite hw hf.adm.1),Hm,
      ENNReal.toReal_mul,ENNReal.toReal_natCast,Int.cast_natAbs,Int.cast_abs]
  unfold WallLower at h
  rw [he] at h
  have m := EReal.sub_le_of_le_add h
  have u : lower (c.P.p*w.Q.vol - y*c.T - c.Hact.toReal*|(w.m:ℝ)| -
      C*c.D^(-c.P.δ/2)*c.T) (Zo c.P c.g w.b c.Φ w.ext w.Q w.wall) := by
    unfold lower
    rw [EReal.coe_sub,EReal.coe_sub]
    exact (EReal.sub_le_sub m le_rfl).trans b
  have z := (mul_le_mul_left' (KQ.low_iff.mp u) (er (Real.exp (-(c.D^(-c.P.δ)*c.T))))).trans
    hf.big.le
  rw [QG.SH.Gauge.expo] at z
  exact le_trans (le_of_eq (by congr 2;ring)) z

#print axioms initial
end FH.V22
