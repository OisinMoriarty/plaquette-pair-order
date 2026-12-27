import FH.J36_Both
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J36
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

open FH.J33 (coeff coeffs tol tolerance bound power Proxy)

open FH.J33 (flag Obs)
variable {f₁ f₂ : Obs Q k cp} {x₁ x₂ : ℝ≥0∞}

open FH.J35 (mass bill base cold tariff Op)
open FH.J21 (extra_nn)
open FH.J20 (seen offered)
variable {p : Box × Tile} {ρ μ : ℝ}


lemma failure {i : Draw Q.s k cp} (s : Frame P₀ c S Q a b lam C k cp U)
    (reg : J20.Valid Q.L1 ℓ) (hr : Real.exp 1 ≤ threshold S.P Q.L1)
    (gap : J21.budget S.P a Q.s < (Q.s^S.P.ζ)^3) :
    J23.fail6 S.P a Q k s.hk lam cp o i θ ℓ ≤
      er (2/J21.budget S.P a Q.s) * er (base S.P Q.L1 (plot Q k cp o i θ) k s.hk lam ℓ) +
      er (1/tol S.P) * J21.test S.P Q a k cp o i θ ℓ := by
  let V := plot Q k cp o i θ
  by_cases u : er (2/J21.budget S.P a Q.s) * er (base S.P Q.L1 V k s.hk lam ℓ) < 1
  · by_cases h : er (1/tol S.P) * J21.test S.P Q a k cp o i θ ℓ < 1
    · have r := good (J21.grid s.toSample s.grain o i θ) gap (both s reg hr u h)
      unfold J23.fail6
      dsimp only
      rw [ind_f (not_not.mpr r)]
      exact zero_le _
    exact le_trans (ind_le _) ((le_of_not_gt h).trans le_add_self)
  exact le_trans (ind_le _) ((le_of_not_gt u).trans le_self_add)

end FH.J36
#print axioms FH.J36.failure
