/-
Summation of the tested torus trace over initial words with explicit cap and seam costs.
-/
import FH.DT_ExamSplit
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


namespace Exam
open Partition Mirror Inspect Temporal FH.F4
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {C e τ D : ℝ} {Ψ : FHG.MPot} {u : ℕ → ℝ} {K : ι → Finset ℕ} {i : ι} {l : ℕ}
variable {π : List Timed} {T : Finset ℕ} {R : Finset Site}


theorem total (hd : b₀ ∣ m) (hm : 2 ≤ m) (dv : Dv I B (FHG.tbox m m) S)
    (hu : FH.KQ.Sup z Ψ) (pf : PrefixOn z m (Φp z m) D) (r : Schedule m l τ S I B u K X)
    (mx : HM X) (c : Local z.P Ψ m τ C e) :
    ZperF z.P (tor Φp z) m 0 X ≤ 4 ^ (m ^ 2) * cost z.P m τ C e D I B K := by
  rw [zperF_eq]
  have ht : 0 < m := by omega
  have sx : ∀ n : ℕ, simplex (cubeBox (m / b₀)) n = Sx 0 (m : ℝ) n := by
    intro n
    unfold simplex Sx
    rw [(cube_len hd ht).1,(cube_len hd ht).2]
  simp only [sx]
  let U := cost z.P m τ C e D I B K
  refine le_trans (b:=∑ _w : WW m, U) (Finset.sum_le_sum fun w _ => ?_) ?_
  · refine le_trans (le_of_eq (J_up (a:=0) (b:=m) (incoming z.P (tor Φp z) m X (FH.KQ.w0 m w))).symm) ?_
    exact word hd hm _ dv hu pf r mx c
  · rw [Finset.sum_const,Finset.card_univ,cardWW hd ht,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]


theorem amount (P : Params) (hm : 2 ≤ m) (he : P.ε₀ ≤ 1) (hl : ∀ i ∈ I, 1 ≤ (B i).len) :
    4 ^ (m ^ 2) * cost P m τ C e D I B K ≤
      er (Real.exp (104*(m:ℝ)^2 + tariff P.τ 0 D * (∑ i ∈ I, surface (B i)) +
        ∑ i ∈ I, Inspect.charge P τ C e (B i) (K i))) := by
  have t : (4:ℝ≥0∞)^(m^2) ≤ er (Real.exp (4 * ((m^2:ℕ):ℝ))) :=
    (pow_le_pow_left₀ (zero_le _) (show (4:ℝ≥0∞) ≤ 16 by norm_num) _).trans (pow16 _)
  have a : (∏ i ∈ I, ceiling P τ C e D (B i) (K i)) =
      er (Real.exp ((∑ i ∈ I, (4 * ((B i).sites.card:ℝ) + D)) +
        ∑ i ∈ I, Inspect.charge P τ C e (B i) (K i))) := by
    rw [← Finset.sum_add_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    rfl
  refine (mul_le_mul_right' t _).trans ?_
  unfold cost
  rw [a,er_exp,er_exp,er_exp,Nat.cast_pow]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have b : seamCost m P.ε₀ ≤ 100*(m:ℝ)^2 := Charge.bd_le (by omega) he
  linarith only [b,cost_sum P 0 D he hl]

end Exam
end FH.DT
#print axioms FH.DT.Exam.amount

