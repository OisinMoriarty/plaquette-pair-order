/- Choose the number of slices in terms of the actual cell cutoff.
   The direction and wall are still arbitrary at this choice. -/
import FH.J32_Protect
import FH.J23_Mobile
import FH.J23_One
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J33
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}


def tol (P : Params) := P.h₀/16

def nstrip (η M : ℝ) := ⌈3*M^2/η⌉₊

lemma strips (p : 0 < η) (h : η ≤ 1) (hm : 1 ≤ M) :
    0 < nstrip η M ∧ 3*M^2 ≤ η*(nstrip η M) ∧
      (nstrip η M:ℝ) ≤ 4/η*M^2 := by
  have a : 3*M^2/η ≤ nstrip η M := Nat.le_ceil _
  have b : (nstrip η M:ℝ) < 3*M^2/η + 1 := Nat.ceil_lt_add_one (by positivity)
  have m : 0 < M := zero_lt_one.trans_le hm
  have c := lt_of_lt_of_le (by positivity) a
  refine ⟨by exact_mod_cast c,?_,b.le.trans ?_⟩
  · rw [mul_comm η]
    exact (div_le_iff₀ p).mp a
  · field_simp
    nlinarith

lemma power2 (p : 0 ≤ d) (σ : ℝ) : d^(2*σ) = (d^σ)^2 := by
  rw [mul_comm,Real.rpow_mul p,Real.rpow_two]

lemma power3 (p : 0 ≤ d) (σ : ℝ) : d^(3*σ) = (d^σ)^3 := by
  rw [mul_comm,Real.rpow_mul p]
  norm_cast

def coeff (U H η : ℝ) := (4/η + 16*U/η^3) + (U/(16*η)^2 + H)
def bound (C M a r : ℝ) := C * M^3 * (a^2 + M/r)

lemma coeff_pos (u : 0 < U) (h : 0 < H) (p : 0 < η) : 0 < coeff U H η := by
  unfold coeff; positivity

lemma coeffs (u : 0 < U) (h : 0 < H) (p : 0 < η) :
    4/η ≤ coeff U H η ∧ 16*U/η^3 ≤ coeff U H η ∧ U/(16*η)^2 + H ≤ coeff U H η := by
  unfold coeff
  have a : 0 < 4/η := by positivity
  have b : 0 < 16*U/η^3 := by positivity
  have c : 0 < U/(16*η)^2 := by positivity
  constructor
  · linarith
  constructor <;> linarith

end FH.J33
#print axioms FH.J33.strips
