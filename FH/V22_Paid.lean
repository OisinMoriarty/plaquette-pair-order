/- Cancel the complete mandatory pin count against the true activity. There is no finite replacement of a divergent limit price. -/
import FH.V22_Lower
import FH.V22_Remainder
import FH.V22_Extract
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

def Floor (rk : RankRule) (Y : Fixd) (c : Case) (w : Wit) (y : ℝ) :=
  er (Real.exp (c.P.p*w.Q.vol - c.T*y - increment Y c*|(w.m:ℝ)|)) ≤
    w.mass rk c fun _ => 1

def Floors (rk : RankRule) (Y : Fixd) (cs : ℕ → Case) (ws : ℕ → Wit) (B : ℝ) :=
  ∀ ε > 0, ∀ᶠ n in atTop, Floor rk Y (cs n) (ws n) (B+ε)

theorem initial_floor (p : 0 ≤ c.T)
    (h : Initial rk c w (B + ε/4 + c.D^(-c.P.δ) + C*c.D^(-c.P.δ/2)))
    (x : c.D^(-c.P.δ) ≤ ε/4) (z : C*c.D^(-c.P.δ/2) ≤ ε/4)
    (m : lifted Y c*|(w.m:ℝ)| ≤ ε/4*c.T) :
    Floor rk Y c w (B+ε) := by
  unfold Initial at h
  unfold Floor increment
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) h
  linarith only [m,mul_le_mul_of_nonneg_right x p,mul_le_mul_of_nonneg_right z p]

def Slopes (rk : RankRule) (Y : Fixd) (Df0 : ℝ) : Prop :=
  ∀ {kmax cq Cq cs ws es q q₀ ℓ md gg}, Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg →
    ∃ C > 0, ∀ᶠ n in atTop, TiltLower (cs n) (ws n) C

theorem slopes (a : FH.U.X.F_6 rk Y) (hc : FH.U.Need_CapsNear rk Y) :
    ∃ Df0, Slopes rk Y Df0 := by
  obtain ⟨d,v⟩ := a
  refine ⟨d,?_⟩
  intro kmax cq Cq cs ws es q q₀ ℓ md gg r
  obtain ⟨C,p,u⟩ := v ℓ
  refine ⟨C,p,?_⟩
  filter_upwards [u cs r.normal.sq r.normal.rng r.normal.lim r.lower] with n b
  have z := r.fails n
  exact b _ _ _ _ z.cube.1 z.cube.2 ⟨z.adm.2.1,hc _ _ _ z⟩ z.ext z.fld

#print axioms slopes
#print axioms initial_floor
end FH.V22
