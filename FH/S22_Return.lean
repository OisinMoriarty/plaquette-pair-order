import FH.S22_Ticket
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

def core (A η t z : ℝ) := dens * z⁻¹^3 *
  (128*t⁻¹^4*z^4*(A*z^(2+η)))

def rem (M ε z : ℝ) := dens * z⁻¹^3 * (4096*M^2*ε)

theorem price_eq (A η t M ε z : ℝ) : price z t A η M ε =
    core A η t z + rem M ε z := mul_add _ _ _

theorem core_pos (h : 0 ≤ A) (p : 0 < u) (q : 0 < t) (η : ℝ) : 0 ≤ core A η t u := by
  have a := dens_pos
  unfold core
  positivity

theorem yield_eq (z : ℝ) (p : 0 < z) (σ γ A η t : ℝ) :
    t^σ * t * (z^γ)^2 * z⁻¹^4 * core A η t z =
      rate σ t * (128 * dens * A * z^(2*γ-1+η)) := by
  have e : z^(2*γ-1+η) = (z^γ)^2*(z^(2+η))/z^3 := by
    rw [show 2*γ-1+η = (γ+γ)+(2+η)-(3:ℕ) by push_cast;ring,
      Real.rpow_sub p, Real.rpow_natCast, Real.rpow_add p, Real.rpow_add p γ γ,sq]
  rw [e]
  unfold rate core
  field_simp

#print axioms yield_eq
end FH.S22
