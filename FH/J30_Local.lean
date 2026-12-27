/- One near-square strip at a fixed positive tolerance. -/
import FH.J30_Abs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J30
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

open FH.J23 (Frame)
variable {η σ : ℝ}


lemma rate_nn (u : 0 < U) (p : 0 < η) (a : ℝ) (q : 0 < d) (σ : ℝ) (pr : 1 ≤ r) :
    0 ≤ rate U η a d σ r := by
  have rp := zero_lt_one.trans_le pr
  unfold rate
  positivity

lemma amount (u : 0 < U) (p : 0 < η) (a : ℝ)
    (hr : 1 ≤ r) (hrd : r ≤ d) (s : 0 ≤ σ) :
    r^2/η * (U * (a^2 + r^(σ-1))) ≤ r/2 * rate U η a d σ r := by
  have p₀ : 0 < r := zero_lt_one.trans_le hr
  have d₀ : 0 < d := p₀.trans_le hrd
  calc
    _ = r * U / η * (r*a^2 + r^σ) := by
      rw [Real.rpow_sub p₀ _ _,Real.rpow_one]
      field_simp
    _ ≤ r * U / η * (r*a^2 + d^σ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.rpow_le_rpow p₀.le hrd s))
        (by positivity)
    _ = _ := by unfold rate; ring

lemma short (s : Frame P₀ c S Q a b lam C k cp U) (p : 0 < η) (q : η ≤ 1)
    (hr : 1 ≤ r) (hrd : r ≤ Q.s) (h : r/2 ≤ size E i₀)
    (inE : In Q k cp o E) (sz : E.Sized r) :
    Charged S b Q lam k cp o E i₀ η r (r/2 * rate U η a Q.s S.P.σ r) := by
  have r₀ := zero_lt_one.trans_le hr
  refine ((s.free r o E hr hrd sz inE).mul (er (r^2/η)) ENNReal.ofReal_ne_top).mono ?_ ?_
  · intro i t _
    refine J11.hist_mono fun ℓ => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (debt_le p q hr h _)
  · rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (amount s.up p a hr hrd s.ok.exp.σpos.le)

end FH.J30
#print axioms FH.J30.short
