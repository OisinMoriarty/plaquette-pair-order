/- Choose scale margins without imposing any new lower bounds on model constants. -/
import FH.I17_Remnant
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
open FH.T
variable {J κ₀ A M ε : ℝ} {j₀ : ℕ} {ρ : Cnd} {ph : Phase}
    {Df0 CA q θ : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.BP (ratio)

theorem eventually_cheap (h : Ts17.Rates c.P c.D M) (p : 0 < Y.pst)
    (k : 512*C/Y.pst+1 ≤ M) : 512*C ≤ Y.pst * Short17.N c := by
  have r : M < (Short17.N c:ℝ)+1 := by rw [h.eq];exact Nat.lt_floor_add_one _
  rw [mul_comm Y.pst,←div_le_iff₀ p]
  linarith

theorem enough_room (h : Ts17.Rates P D M)
    (p : 0 < ξ) (k : 22/ξ ≤ M) : 20 + 2*M^2 ≤ ξ*D := by
  have d := h.d
  have e : M^3 ≤ D := by
    rw [h.eq,←Real.rpow_mul_natCast d.le]
    push_cast
    exact (Real.rpow_le_rpow_of_exponent_le h.big.le
      (by linarith [h.z,h.small,h.hs] : P.σ*3 ≤ 1)).trans_eq (Real.rpow_one D)
  have a := (div_le_iff₀ p).mp k
  exact le_trans (by linarith only [one_le_pow₀ (n:=2) h.one,
    mul_le_mul_of_nonneg_right a (sq_nonneg M)]) (mul_le_mul_of_nonneg_left e p.le)

theorem negligible (h : Ts17.Rates P D M) (p : 0 < ε) (k : 4/ε ≤ M) :
    4/M^6 ≤ ε := by
  have := h.lt
  rw [div_le_iff₀ (by positivity),mul_comm,←div_le_iff₀ p]
  exact k.trans (le_self_pow₀ h.one (by decide))

#print axioms enough_room
#print axioms negligible
end FH.I17
