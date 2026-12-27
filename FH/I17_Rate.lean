/- A bound uniform over all admissible widths at one scale. -/
import FH.I17_Levy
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

def factor (Y : Fixd) (α L Z : ℝ) :=
  (Y.pst/16)⁻¹ * (α + penalty Y Y.pst * Z + L + 9)

theorem positive (hy : 0 < Y.pst) (ha : 0 < α) (hl : 0 < L) (hz : 0 < Z) :
    0 < factor Y α L Z := by
  have := penalty_pos Y Y.pst
  unfold factor
  positivity

def base (g : Grid) (c : Case) (W : Wit) (γ : ℝ) :=
  high c W γ + c.D^3*(g.d:ℝ)^(c.P.σ-1)

theorem price (h : Funded rk Y c W γ α L C Z)
    (hs : 0 < c.P.σ) (hd : (g.d:ℝ) ≤ c.D) (hv : W.Q.vol ≤ 8*c.D^3) :
    volumePrice Y α L Z c W γ g.d (g.cells W.Q).card ≤
    factor Y α L Z * g.base c W γ := by
  have a := h.billA
  have l := h.billL
  have z := h.billZ
  have ha := h.gauge
  have p := h.price
  have r := penalty_pos Y Y.pst
  have d := g.width_one.trans hd
  have e := zero_lt_one.trans_le d
  have b := Real.rpow_le_rpow_of_exponent_le d
    (show c.P.δ ≤ 16*c.P.σ by unfold Params.δ;linarith)
  have hw : 0 ≤ W.A c γ := by unfold Wit.A;positivity
  unfold volumePrice factor
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have b' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b a.le) hw
  have j := g.rate_one hs hd
  have y := g.count hs hv
  have f : 0 ≤ high c W γ := by unfold high; positivity
  have f' : 0 ≤ (L + 9)*high c W γ := by positivity
  have j' : 0 ≤ (α + penalty Y Y.pst * Z)*(c.D^3*(g.d:ℝ)^(c.P.σ-1)) := by positivity
  unfold bill base
  unfold high at *
  linarith only [b',y,j,f',j']

theorem charge (h : Funded rk Y c W γ α L C Z)
    (hs : 0 < c.P.σ) (hc : 512*C ≤ Y.pst*Short17.N c)
    (hv : W.Q.vol ≤ 8*c.D^3)
    (hk : g.n = Short17.N c) (ht : reach g.n ≤ g.d) (hd : (g.d:ℝ) ≤ c.D/2) :
    Paid h.sample.mean (ink W g.n (g.cells W.Q) g.slab)
      (factor Y α L Z * g.base c W γ) := by
  have k : 256 ≤ g.n := hk.symm ▸ h.delay
  have a := g.ht_le ht
  have r := g.hn
  have d : 256 ≤ g.d := by
    have p : (g.n:ℝ) ≤ g.ht := le_self_pow₀ (by exact_mod_cast r) (by decide)
    exact_mod_cast (Nat.cast_le.mpr k).trans (p.trans a)
  have f : (g.d:ℝ) ≤ c.D := by linarith [h.size]
  have b : (g.d:ℝ)^c.P.σ ≤ 2*g.n := by
    refine (Real.rpow_le_rpow (by positivity) f hs.le).trans ?_
    rw [hk]
    have v : 1 ≤ (Short17.N c:ℝ) := by exact_mod_cast (show 1 ≤ Short17.N c by have := h.delay;omega)
    unfold Short17.N at *
    linarith [Nat.lt_floor_add_one (c.D^c.P.σ)]
  have m : (mesh 0:ℝ) ≤ g.d := by norm_num [mesh,b₀]; exact d
  have y := g.fee h.billC ht b (by rw [hk];exact hc) W.Q
  rw [hk]
  exact (h.paid m hd y).cost (g.price h hs f hv)

#print axioms charge
end Grid
end FH.I17
