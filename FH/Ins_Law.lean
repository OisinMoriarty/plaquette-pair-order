/-
FH.Ins_Law. An exponential bound for an arbitrary observable certified by selected ordinary moves, with no price on the unselected bulk.
-/
import FH.Ins_Residual
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.T FH.F8 FH.QG.SH
variable {X : FHG.Fix3} {Cs ps B C Cb C₀ K β γ : ℝ} {c : Case} {w : Wit}

variable {R Cw Z : ℝ} {f : FreeList → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

variable {Y : Fixd} {rk₀ : FH.B.RankRule}
   {Df0 CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

def Law (rk : RankRule) (c : Case) (w : Wit) (γ C : ℝ) : Prop :=
  ∀ {f : FreeList → ℝ≥0∞} {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}
    {Z : ℝ}, (∀ n ev, Measurable fun ts => W n ts ev) →
    Selects w.Q f W → sumW w.Q (rate c.P (cap c)) W ≤ BP.E Z →
    w.E rk c f ≤ BP.E (C*c.D^c.P.δ*w.A c γ + Z)

def billC (P : Params) (X : FHG.Fix3) (R Cb C₀ K : ℝ) :=
  2*R + F7.boundC P (MF.quad X Cb C₀ K) (MF.trim X C₀ K)

theorem single (hx : FixOk (XF X Cs ps)) (ok : X.Ok)
    (pr : MF.Window rk X Cs ps Cb C₀ K) (y : 0 < Cb) (z : 0 < C₀) (k : 1 ≤ K)
    (x : Gauge.Offer rk X c w β γ) (r : U.SPrior rk (XF X Cs ps) c) (df : 256 ≤ c.Df)
    (h : U.WitOk rk w c Cw) (d : 512 ≤ c.D) (hb : n3 w.b ≤ 1) (g : 0 ≤ γ)
    (u : F7.units w.Q w.G w.Fl ≤ R*c.D^c.P.δ*w.A c γ) :
    Law rk c w γ (billC (XF X Cs ps).P₀ X R Cb C₀ K) := by
  intro f W Z p s l
  have v := pay_gauge x (displaced hx pr x r df h d hb) p s l
  have hs : 0 < c.P.σ := by rw [r.same.2.2.1];exact hx.g11.1
  have a := residual (Z:=Z) h ((Real.exp_pos _).le.trans r.par.2.2.1) d hs.le
    (show 0 ≤ c.P.δ by unfold Params.δ;positivity)
    (MF.quad_pos ok y z k) (MF.trim_pos ok z k) g u
  rw [F7.boundC_same r.same] at a
  refine le_trans (b := w.E rk c (fun fl => BP.E (β*(w.h fl).M) * f fl)) ?_ (v.trans (BP.E_le a))
  refine E_mono _ _ fun fl => le_mul_of_one_le_left' ?_
  exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg x.rate (Nat.cast_nonneg _)))
#print axioms single
end FH.Ins
