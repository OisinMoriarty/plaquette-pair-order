/-
A quadratic pressure inequality for independent piecewise constant fields implies the full nonlinear cost on each separated set of anchors.
-/
import FH.DT_Prisms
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

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

variable {α β : Type} {C' D E : ℝ}

variable {r : ℝ}

variable {K : ℝ}

def Response (P : Params) (Φ : ℕ → History → ℝ) (m i : ℕ) (C K : ℝ)
    {α : Type} [Fintype α] (X : THist → α → ℝ) : Prop :=
  ∀ b : α → ℝ, (∀ z, |b z| ≤ 1) →
    ZperF P Φ m 0 (fun h => er (Real.exp (∑ z, b z * X h z))) ≤
      er (Real.exp (P.p*(m:ℝ)^3 + C*fee P m i +
        K*((2:ℝ)^i)^3*∑ z, (b z)^2))

theorem translate_exp {X : THist → ℝ} {a b d : ℝ}
    (x : ZperF P Φ m 0 (fun h => er (Real.exp (X h))) ≤ er (Real.exp b)) (e : a+b ≤ d) :
    ZperF P Φ m 0 (fun h => er (Real.exp (a+X h))) ≤ er (Real.exp d) := by
  simp_rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos a).le]
  rw [zf_smul _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left' x _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 e)

def directed [Fintype α] (K r : ℝ) (b : α → Coat i) (x : α → ℝ) :=
  (r*(2:ℝ)^i * Fintype.card α - K*((2:ℝ)^i)^3*∑ z, (levelField r (b z))^2) +
    ∑ z, levelField r (b z)*x z

theorem Response.cost [Fintype α] {X : THist → α → ℝ} (p : Response P Φ m i C K X)
    (hr : 0 < r) (u : 2*r ≤ 1) (b : α → Coat i)
    (l : (Fintype.card α:ℝ) * ((2:ℝ)^i)^2 ≤ 16 * fee P m i) :
    Budget P Φ m i (C+16*r) (fun h => directed K r b (X h)) := by
  apply translate_exp (p (fun z => levelField r (b z)) (fun z => field_le hr u _))
  have z : (Fintype.card α:ℝ)*(2:ℝ)^i ≤ 16*fee P m i := by
    refine le_trans ?_ l
    exact mul_le_mul_of_nonneg_left (by nlinarith [size_one i]) (by positivity)
  linarith [mul_le_mul_of_nonneg_left z hr.le]

def charge [Fintype α] (i : ℕ) (r : ℝ) (x : α → ℝ) :=
  r*((2:ℝ)^i)^3 * ∑ z, hfun (x z / ((2:ℝ)^i)^3)

theorem encode [Fintype α] (hr : 0 < r) (hk : 4*K*r ≤ 1) (i : ℕ) (x : α → ℝ) :
    ∃ b : α → Coat i, charge i r x ≤ directed K r b x := by
  choose b h using (fun z => choose_field hr hk i (x z))
  refine ⟨b,?_⟩
  unfold charge directed
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun z _ => h z).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem Response.charge [Fintype α] [DecidableEq α] {X : THist → α → ℝ}
    (p : Response P Φ m i C K X)
    (ms : MeasT Φ m) (me : Seen X) (hr : 0 < r) (u : 2*r ≤ 1) (hk : 4*K*r ≤ 1)
    (l : (Fintype.card α:ℝ) * ((2:ℝ)^i)^2 ≤ 16 * fee P m i)
    (e : Entropy P m i 64 (α → Coat i)) :
    Budget P Φ m i (C+16*r+64) (fun h => Net.charge i r (X h)) :=
  cover ms e (Y:=fun b h => directed K r b (X h)) (fun b => me.use (directed K r b))
    (fun b => p.cost hr u b l) (fun h => encode hr hk i (X h))
end Net
end FH.DT
#print axioms FH.DT.Net.Response.charge

