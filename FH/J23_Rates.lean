/- A power saving against a² d³ at any fixed macroscopic scale. -/
import FH.J21_Rates
import FH.J23_Fine
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}

open FH.R8.Q

lemma dom (R : Run A P₀ c) (j : ℕ) {x K ε : ℝ} (x0 : 0 ≤ x) (x1 : x < 3 - 2 * P₀.γ)
    (p : 0 ≤ K) (e : 0 < ε) :
    ∀ᶠ n in atTop, let d := dj (R.D n) j; let a := aR (R.S n).P (R.D n)
      K * d^x ≤ ε * (a^2 * d^3) := by
  filter_upwards [R.top.eventually (DT.ev_power x1 K (B:=ε/(2^(j+1))^3) (by positivity)),
    R.top.eventually (FHGR.DN_low j),J8.side_est R j 0 0 one_pos,
    R.top.eventually (eventually_gt_atTop (0:ℝ))] with n h u m pos
  intro d a
  rw [DN_eq,← (exact_origin m.1).2.1] at u
  have dd : d ≤ R.D n := ((exact_origin m.1).2.1).le.trans m.2.1
  have d0 : 0 < d := (div_pos pos (by positivity)).trans_le u
  have id : R.D n ^ (3 - 2 * P₀.γ) = a^2 * (R.D n)^3 := by
    unfold a aR
    rw [(R.ok n).same.γ,← Real.rpow_natCast (R.D n ^ (-P₀.γ)), ← Real.rpow_natCast (R.D n),
      ← Real.rpow_mul pos.le,← Real.rpow_add pos]
    congr 1;push_cast;ring
  rw [id] at h
  refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow d0.le dd x0) p) (h.trans ?_)
  calc ε / (2 ^ (j + 1)) ^ 3 * (a ^ 2 * (R.D n) ^ 3) =
        ε * (a ^ 2 * (R.D n / 2 ^ (j + 1)) ^ 3) := by field_simp
       _ ≤ _ := by gcongr; exact u


lemma dom_levels (R : Run A P₀ c) (j k : ℕ) {K ε : ℝ} (p : 0 ≤ K) (e : 0 < ε) :
    ∀ᶠ n in atTop, let d := dj (R.D n) j; let S := R.S n; let a := aR S.P (R.D n)
      K * (levels S.P d k * d^(2+S.P.σ)) ≤ ε * (a^2 * d^3) := by
  have h := J8.exps R
  have σ := h.2.2.1
  have z := J16.side_growth R j
  filter_upwards [dom R j (x:=P₀.σ+(2+P₀.σ)) (by positivity) (by linarith [h.2.2.2]) p e,
    z.eventually (J21.ev_count σ P₀ k), z.eventually (eventually_gt_atTop (0:ℝ))] with n d l g
  intro x S a
  have b : levels S.P x k = levels P₀ x k := by
    unfold levels S
    rw [(R.ok n).same.B]
  rw [b,show S.P.σ = P₀.σ from (R.ok n).same.σ]
  refine le_trans ?_ d
  rw [Real.rpow_add g P₀.σ (2+P₀.σ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l (by positivity)) p


lemma tail_ev (R : Run A P₀ c) (k : ℕ) {F ε : ℝ} (p : 0 ≤ F) (e : 0 < ε) :
    ∃ L : ℕ, ∀ j : ℕ, ∀ᶠ n in atTop, let d := dj (R.D n) j
      let S := R.S n; let a := aR S.P (R.D n)
      tail k L (levels S.P d k) F d a S.P.σ ≤ ε * (a^2*d^3) := by
  let A := amp k F
  have u : 0 ≤ A := by unfold A amp;positivity
  obtain ⟨L,h⟩ := pow_unbounded_of_one_lt (4*A/ε) (one_lt_two (α:=ℝ))
  rw [div_lt_iff₀ e] at h
  refine ⟨L,fun j => ?_⟩
  filter_upwards [dom_levels R j k u (half_pos e),
    (J16.side_growth R j).eventually (eventually_gt_atTop (0:ℝ))] with n b g
  intro d S a
  have pos : 0 ≤ a^2*d^3 := by change 0 < d at g; positivity
  have v : A * (a^2*d^3 / 2^L * 2) ≤ ε/2 * (a^2*d^3) := by
    rw [div_mul_eq_mul_div,mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h.le pos]
  unfold tail
  rw [mul_add]
  exact (add_le_add v b).trans_eq (by ring)

end FH.J23
#print axioms FH.J23.tail_ev
