/-
Open-box comparison retains the exact signed flux and occupation tilt. No convexity loss is incurred in this reweighting.
-/
import FH.DT_LocalZ
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

def tilt (P : Params) (b : Fin 3 → ℝ) (ℓ : List Ev) (Q : Box) (occ : ℝ) : ℝ :=
  (ℓ.map fun y => mvE b y.2).sum + b 2 * (occ - P.ν * Q.vol)

def innerList (Q : Box) (ℓ : List Ev) := ℓ.filter fun y => inP Q y.1 y.2

def occupancy (m : ℕ) (h : THist) (Q : Box) : ℝ :=
  ∫ t in Set.Ioo Q.t0 Q.t1, (count Q.sites (h.word m t) : ℝ)

def test (P : Params) (m : ℕ) (h : THist) (b : Fin 3 → ℝ) (Q : Box) : ℝ :=
  tilt P b (innerList Q h.2) Q (occupancy m h Q)

theorem amp_tilt (P : Params) (b : Fin 3 → ℝ) (ℓ : List Ev) :
    (ℓ.map (ampL P 0 b)).prod =
    (ℓ.map (ampL P 0 0)).prod * Real.exp (ℓ.map fun y => mvE b y.2).sum := by
  induction ℓ with
  | nil => simp
  | cons y ℓ ih =>
    have t : mvE 0 y.2 = 0 := by cases y.2 <;> simp [mvE]
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,Real.exp_add]
    unfold ampL
    rw [t,Real.exp_zero]
    ring

theorem tilted {Ψ : History → ℝ} {v : Word} {pres : List Timed} :
    wL P 0 0 Ψ Q w v pres ℓ *
      er (Real.exp (tilt P b ℓ Q (occupation Q w (chron (pres ++ ℓ.map FH.HX.Cu.tmE))))) =
    wL P 0 b Ψ Q w v pres ℓ := by
  unfold wL tilt
  dsimp only
  split
  · rw [mul_comm,← ENNReal.ofReal_mul (Real.exp_pos _).le,amp_tilt P b,Real.exp_add]
    simp only [Pi.zero_apply,zero_mul,add_zero]
    rw [Real.exp_add (P.τ * P.μ * _ + _ * _),Real.exp_add (P.τ * P.μ * _),
        Real.exp_add (P.τ * P.μ * _)]
    ring_nf
  · exact zero_mul _

theorem test_piece {h : THist} {u v : Word} {pres : List Timed}
    (hx : ∀ x ∈ Q.sites, ∀ t, Q.t0 < t → t < Q.t1 →
      wordAt u (chron (pres ++ (innerList Q h.2).map FH.HX.Cu.tmE)) t x = h.word m t x)
    (Ψ : History → ℝ) :
    wL P 0 0 Ψ Q u v pres (innerList Q h.2) * er (Real.exp (test P m h b Q)) =
    wL P 0 b Ψ Q u v pres (innerList Q h.2) := by
  have e : occupancy m h Q = occupation Q u (chron (pres ++ (innerList Q h.2).map FH.HX.Cu.tmE)) := by
    rw [occupancy, occ_set]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    beta_reduce
    unfold count
    congr 1
    exact Finset.sum_congr rfl fun x hmem => by rw [hx x hmem t ht.1 ht.2]
  rw [test,e,tilted]

set_option maxHeartbeats 400000 in
theorem test_prod {h : THist} {u v : ι → Word} {z : Word}
    (huv : ∀ i ∈ I, ∀ x, x ∉ (B i).sites → u i x = .e ∧ v i x = .e)
    (hs : Srt h.2)
    (hw : ∀ i ∈ I, ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 →
      wordAt (u i) (chron ((piece m z L (B i) (u i) (v i)).timed ++
        (innerList (B i) h.2).map FH.HX.Cu.tmE)) t x = h.word m t x) :
    (∏ i ∈ I, wL P 0 0 (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (v i)
      (piece m z L (B i) (u i) (v i)).timed (innerList (B i) h.2)) *
      er (Real.exp (∑ i ∈ I, test P m h (bs i) (B i))) ≤
      ∏ i ∈ I, locals P Φ m z B bs L i (innerList (B i) h.2) := by
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i hi => ?_
  rw [test_piece (hw i hi)]
  exact local_le (huv i hi) (hs.sublist (List.filter_sublist ..))

end Partition
end FH.DT
#print axioms FH.DT.Partition.test_prod

