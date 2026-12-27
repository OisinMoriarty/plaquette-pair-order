/- The remaining tests after all the clock conditions. -/
import FH.J19_Penalty
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J19
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)
open FH.J14 (Sample)
variable {ι : Type} {x : ℝ≥0∞}

open FH.J18 (fee billG penalty Paid Scope coef scale)
open FH.HX.Cu.J9 (cross)
open FHGR (nx gs gs_cons gaps_sorted)
variable {E H U : ℝ} {y : Ev}


def miss (P : Params) (a ω : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (cp : ℕ) (o : Site) (i : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  let V := plot Q k cp o i t
  let r := J10.read (coreBox V k hk) lam ℓ
  FH.HX.Sh.ind (¬ J16.Surface P a ω v V k r)

def Surf (R : Run A P₀ c) (cp : ℕ) (z v : V3_D) (k : ℕ) (hk : 5 ≤ k) (ω : ℝ) :=
  ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → ∀ o : Site,
      J12.Cost S (a • z) Q lam (miss S.P a ω v Q k hk lam cp o) (er (1/8))

lemma pt (h : 0 < Q.s) (ha : 0 < a) (hk : 5 ≤ k) {i : Draw Q.s k cp}
    (s : Srt ℓ) (m : Moves Q ℓ) :
    J16.unpaid P a ω v Q k hk lam cp o i θ ℓ ≤
      test P Q a k cp o i θ ℓ + miss P a ω v Q k hk lam cp o i θ ℓ := by
  by_cases t : test P Q a k cp o i θ ℓ < 1
  · have e := test_low h ha hk t lam s m
    simp only [J16.unpaid,miss,e,true_and]
    exact le_add_self
  exact (le_trans (FH.HX.Sh.ind_le _) (le_of_not_gt t)).trans le_self_add

lemma rest (s : Scope P₀ c S Q a b lam C U H) (p : Paid P₀ Q.s)
    (r : Room Q.s k cp) (h : rate C U H k cp/Q.s^P₀.σ ≤ 1/8)
    (t : J12.Cost S b Q lam (miss S.P a ω v Q k hk lam cp o) (er (1/8))) :
    J12.Cost S b Q lam (J16.unpaid S.P a ω v Q k hk lam cp o) (er (1/4)) := by
  obtain ⟨Φ,sup⟩ := s.rep
  refine ((test_cost s p r o).add t sup (fun i t _ => test_meas _ _ _ _ _ _ i t)).mono
    (fun i t _ => J16.mono (fun _ sr m => pt r.1 s.ap hk sr m)) ?_
  refine (add_le_add (ENNReal.ofReal_le_ofReal h) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)];norm_num

lemma small (R : Run A P₀ c) (j : ℕ) (X : ℝ) :
    ∀ᶠ n in atTop, let d := dj (R.D n) j
      Paid P₀ d ∧ X/d^P₀.σ ≤ 1/8 := by
  have h := (J8.exps R).2.2.1
  have u := J16.side_growth R j
  filter_upwards [u.eventually (J18.eventually_price h),
    (tendsto_rpow_atTop h |>.comp u).eventually_ge_atTop (X*8),
    u.eventually (eventually_gt_atTop (0:ℝ))] with n p q d
  change X*8 ≤ (dj (R.D n) j)^P₀.σ at q
  exact ⟨p,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

end FH.J19
#print axioms FH.J19.rest
