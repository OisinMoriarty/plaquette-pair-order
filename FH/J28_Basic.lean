/- A finite family of slots admits a common threshold for the
   unnormalized signed discrepancies. -/
import FH.J27_Slot
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J28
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

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J26
variable {ε δ : ℝ} {q : J23.Slot}

open FH.J23 (Frame pin line slots radius cell tile width)
open FH.J21 (levels)

open FH.J27
variable {β ρ μ : ℝ} {L : ℕ}


abbrev Idx := Σ _j : ℕ, J23.Slot
def allSlots (k L : ℕ) : Finset Idx :=
  (Finset.range L).sigma (slots k)

def least (k L : ℕ) := J23.radius 1 k L

lemma least_pos (k L : ℕ) : 0 < least k L := by
  unfold least J23.radius
  positivity

lemma radius_ge (hp : 0 ≤ d) (k : ℕ) (h : j ≤ L) : least k L * d ≤ J23.radius d k j := by
  unfold least J23.radius
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  gcongr
  norm_num

lemma price {x y : ℝ} (hp : 0 < d) (p : 0 < μ) (r0 : μ*d ≤ r)
    (h : |x - a*r^2*y| ≤ β*a*d^2) :
    r^3 * hfun (x/r^2 - a*y) ≤ β^2/μ * (a^2*d^3) := by
  have rp := (mul_pos p hp).trans_le r0
  refine (mul_le_mul_of_nonneg_left (hfun_le_sq _) (pow_nonneg rp.le 3)).trans ?_
  calc
    _ = |x-a*r^2*y|^2/r := by rw [sq_abs]; field_simp
    _ ≤ (β*a*d^2)^2/(μ*d) := by gcongr
    _ = _ := by field_simp

lemma threshold {x : ℝ} (p : 0 ≤ x) (m : 0 < μ) (h : 0 < ω) :
    ∃ β > 0, ∃ ρ > 0, x*(β^2/μ) ≤ ω/2 ∧ x*ρ ≤ β/64 := by
  let β := min 1 (ω/2*μ/(x+1))
  have bp : 0 < β := by unfold β; positivity
  have b : β ≤ 1 := min_le_left _ _
  have u : β*(x+1) ≤ ω/2*μ :=
    (le_div_iff₀ (by positivity : 0 < x+1)).mp (min_le_right _ _)
  refine ⟨β,bp,β/64/(x+1),by positivity,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ m]
    refine (mul_le_mul_of_nonneg_left (show β^2 ≤ β by nlinarith) p).trans ?_
    linarith
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith

end FH.J28
#print axioms FH.J28.threshold
