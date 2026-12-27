/-
  A price reduction inside the normalized witness law. All old flags stay and the exterior is unchanged.
-/
import FH.SH_YMoments
import FH.N8_Gauge
import FH.U_B8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

def strip (lam : Record) : Record :=
  { lam with acts := lam.acts.filter fun a => a.kind ≠ .cap }

def eta (c : Case) (md : Mode) (q : ℝ) : ℝ :=
  if md = .pos then q*c.a*c.D else ((4/3:ℝ)^c.P.δ-1)*c.D^(-c.P.δ)*c.Hs

structure Offer (rk : RankRule) (X : FHG.Fix3) (c : Case) (w : Wit) (β γ : ℝ) where
  test : ℝ≥0∞
  pay : ℝ≥0∞
  net : ℝ
  rate : 0 ≤ β
  price : FH.F8.Price X (3/4*c.D) test pay
  wall : Unrestr w.Q (strip w.wall)
  ext : FH.U.ExtOk w.ext w.Q (strip w.wall)
  low : er (Real.exp (c.P.p*w.Q.vol - w.B - net)) ≤ w.mass rk c (fun _ => 1)
  shift : ∀ f : FreeList → ℝ≥0∞,
    w.mass rk c (fun fl => er (Real.exp (β * (w.h fl).M)) * f fl) ≤
      er (Real.exp (γ - net)) *
        Zw rk c.P (gOf pay) w.b c.Φ w.ext w.Q (strip w.wall) w.G test w.Fl f

def Ready (rk : RankRule) (X : FHG.Fix3) (Cs ps : ℝ) : Prop :=
  ∀ {Df0 Cb CA q ℓ md cs ws gg}, X.Ok → 256 ≤ Df0 → 0 < q →
    FH.U.WSqv rk (XF X Cs ps) Df0 Cb CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, Nonempty (Offer rk X (cs n) (ws n) (eta (cs n) md q) (gg n))

theorem prior (h : FH.U.SPrior rk (XF X Cs ps) c) (H Ha : ℝ≥0∞) :
    FH.U.SPrior rk (XF X Cs ps) (c.at H Ha c.D) :=
  ⟨h.same,h.std,h.par,h.c11,h.F,h.P,h.L,h.d4⟩

#print axioms prior
end FH.QG.SH.Gauge
