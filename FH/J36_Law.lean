/- Failure of either width cutoff or volume test forces one of two costs.
   Hot defects are summed on coreTiles before applying the multiplicity bound.
   Only the cold part can safely be summed with repeated contact slots. -/
import FH.J36_Failure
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


def spill (P : Params) (X d : ℝ) (k : ℕ) :=
  X * (levels P d k:ℝ) * d^(P.ζ+10*P.σ-1)

lemma law {u h : ℝ}
    (s : Frame P₀ c S Q a b lam C k cp U) (scope : J18.Scope P₀ c S Q a b lam C u h)
    (rates : DT.Charge.Rates S.P Q.L1) (hr : Real.exp 1 ≤ threshold S.P Q.L1)
    (gap : J21.budget S.P a Q.s < (Q.s^S.P.ζ)^3)
    (p : 0 < H) (ice : J23.Ice S Q a b lam k cp H)
    (bc : 2 * bill S.P Q.s a U H k ≤ 1/64 * J21.budget S.P a Q.s)
    (bh : spill P₀ (J21.rate C u h k cp) Q.s k ≤ 1/64 * tol S.P)
    (o : Site) :
    J12.Cost S b Q lam (J23.fail6 S.P a Q k s.hk lam cp o) (er (1/32)) := by
  have d := (tolerance s).1
  have z := s.room.1
  have y := s.ap
  have bu : 0 < J21.budget S.P a Q.s := by unfold J21.budget; positivity
  have cold := (J35.total s o p ((Real.exp_pos _).le.trans hr) ice).mul
    (er (2/J21.budget S.P a Q.s)) ENNReal.ofReal_ne_top
  have ht : Op S b Q lam k s.hk cp o (J21.test S.P Q a k cp o)
      (er (spill P₀ (J21.rate C u h k cp) Q.s k)) :=
    ⟨_,J21.test_meas _ _ _ _ _ _,J21.test_cost scope rates s.room o,
      fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨Φ,hs⟩ := s.rep
  have op := cold.add (ht.mul (er (1/tol S.P)) ENNReal.ofReal_ne_top) hs
  refine (op.mono (f₂:=J23.fail6 S.P a Q k s.hk lam cp o)
    (fun _ _ _ _ _ reg _ => failure s reg hr gap) ?_).cost s.cube
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  have i := ENNReal.ofReal_le_ofReal ((div_le_iff₀ bu).mpr bc)
  have j := ENNReal.ofReal_le_ofReal ((div_le_iff₀ d).mpr bh)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div 1,one_mul]
  refine (add_le_add i j).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end FH.J36
#print axioms FH.J36.law
