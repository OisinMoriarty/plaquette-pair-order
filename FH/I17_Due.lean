/- Uniform per-level cost paid by the pressure and placement estimates. -/
import FH.I17_Surface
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
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
variable {J κ₀ A M ε : ℝ} {j₀ : ℕ} {ρ : Cnd} {ph : Phase}
open FH.BP (ratio)
namespace Reserve
variable (b : Reserve rk Y c W γ α L C Z Cb ξ κ₀ M)
include b

def tariff (c : Case) (κ₀ : ℝ) (j : ℕ) :=
  6*c.D^2*Grid.tall c.P c.D j * (R12.spread (ratio c.P) κ₀/c.D^3)

theorem due {g : Grid} (h : g.d = pitch c j₀) :
    tariff c κ₀ j₀ * (Grid.factor Y α L Z * g.base c W γ) ≤ 2*c.T/M^20 := by
  have := b.rate.lt
  rw [le_div_iff₀ (by positivity),two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add (b.bulk j₀) (b.surface h))
  unfold tariff Grid.base gain
  have := b.rate.d
  field_simp

theorem tariff_nn (j : ℕ) : 0 ≤ tariff c κ₀ j := by
  have d := b.rate.d
  have t := Grid.tall_nn c.P d j
  have h := R12.spread_pos b.rate.k b.k
  unfold tariff
  positivity

theorem paid {g : Grid} (h : g.d = pitch c j₀) (hk : g.n = Short17.N c)
    (ht : reach g.n ≤ g.d) :
    Paid b.laws.sample.mean (fun fl => tariff c κ₀ j₀ * g.red W fl) (2*c.T/M^20) :=
  ((g.charge b.laws b.rate.hs b.fee b.volume hk ht (b.clear h)).mul (b.tariff_nn j₀)).cost
    (b.due h)

#print axioms paid
end Reserve
end FH.I17
