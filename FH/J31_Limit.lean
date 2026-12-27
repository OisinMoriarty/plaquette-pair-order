/- A sufficient pointwise criterion to exclude every spatial failure. -/
import FH.J31_Total
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J31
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


lemma safe (z : Across E i₀ r) (hd : (n:ℝ)*d = r) (p : 0 ≤ d) (pr : 0 ≤ r)
    (xp : 0 ≤ X) (hp : 0 ≤ η)
    (cost : loss E i₀ V ℓ η d n ≤ η*r^2) (hot : X ≤ η*r^2)
    (h : ∀ i < n, |pre (slice E d i) V ℓ t| ≤ 4*η*r^2 + 2*X) :
    |pre E V ℓ t| ≤ 16*η*r^2 ∧ |post E V ℓ t| ≤ 16*η*r^2 := by
  obtain ⟨a,b⟩ := segments E V ℓ t p (hd.trans z.dt.symm) (by positivity) h
  have r₁ := rows_le (V:=V) (ℓ:=ℓ) z hd hp pr
  constructor <;> linarith only [a,b,cost,hot,r₁]

lemma large {x y A : ℝ} (p : 0 < A) (h : ¬ (x ≤ A ∧ y ≤ A)) :
    1 ≤ er (1/A) * er x + er (1/A) * er y := by
  have goal {z : ℝ} (h : A < z) : 1 ≤ er (1/A) * er z := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ p];simpa using h.le)
  rcases lt_or_ge A x with a|a
  · exact (goal a).trans le_self_add
  exact (goal (not_le.mp (fun b => h ⟨a,b⟩))).trans le_add_self

end FH.J31
#print axioms FH.J31.safe
