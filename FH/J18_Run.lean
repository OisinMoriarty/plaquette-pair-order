/- Eventual insertion control requires only the existing marked
   prior and the physical tie at large sides. -/
import FH.J18_Scope
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J18
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J14 (Sample)
variable {H : ℝ}

open FH.R8.Q
open FHG (RankRule)
variable {rk : RankRule} {X : Fixd} {Cp ν₀ : ℝ}
  {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

lemma trivial_prefix (sup : FH.KQ.Sup S Φ) (m : ℕ) : Prefix S m 0 Φ := by
  refine ⟨sup.2,0,by simp,fun _ => 0,fun Y h => ?_,fun z T _ => ?_⟩
  · simp [sup.1]
  · simp

lemma side0 (h : 1 ≤ dIdx D j) : 0 < side D j := by
  unfold side b₀; positivity

lemma prior_side (R : Run A P₀ c) (hj : 1 ≤ j) (n : ℕ) :
    side (R.D n) j ≤ (1-c.cgap)*R.D n := by
  have h := (R.ok n).d1.gap.2
  have p := R.one n
  have b : (0:ℝ) < b₀ := by norm_num [b₀]
  have f : (dIdx (R.D n) j : ℝ) ≤ R.D n / 2 ^ j / b₀ := Nat.floor_le (by positivity)
  rw [le_div_iff₀ b] at f
  have two : (2 : ℝ) ≤ 2 ^ j := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hj
  have u : R.D n / 2 ^ j ≤ R.D n / 2 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) two
  unfold side
  nlinarith

lemma small (R : Run A P₀ c) (j : ℕ) :
    ∀ᶠ n in atTop, let S := R.S n; let D := R.D n; let Q := Qj D j
      Q.s^(2+S.P.σ) ≤ scale (aR S.P D) Q := by
  have x := J8.exps R
  filter_upwards [J8.side_est R j 0 0 one_pos,
    R.top.eventually (J8.dom x.2.2.1 x.2.2.2 j 1 one_pos)] with n s h
  dsimp only [scale,aR]
  obtain ⟨_,e,_,v⟩ := exact_origin s.1
  rw [(R.ok n).same.γ,(R.ok n).same.σ,e,v]
  rw [one_mul,one_mul] at h
  exact (Real.rpow_le_rpow (side0 s.1).le s.2.1 (by linarith [x.2.2.1])).trans h

lemma insertions (hν : 0 ≤ ν₀) (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → FH.DT.MarkedP rk X Cp S s)
    (hok : ∀ n, SOk P₀ c (R.S n))
    (sn : ∀ᶠ n in atTop, (∃ Φ, FH.KQ.Sup (R.S n) Φ) ∧ F4.PTie (R.S n).P ν₀) :
    ∃ U > 0, ∀ j : ℕ, 1 ≤ j → ∀ᶠ n in atTop,
      ∃ Φ, FH.KQ.Sup (R.S n) Φ ∧ KBound (R.S n).P (Qj (R.D n) j).L1 Φ U := by
  obtain ⟨U,hu,z⟩ := FH.DT.Charge.charge P₀ hν hμ hA 0
  refine ⟨U,hu,fun j hj => ?_⟩
  filter_upwards [sn,J8.side_est R j 0 0 one_pos] with n hn t
  obtain ⟨⟨Φ,h⟩,tie⟩ := hn
  have e := (exact_origin t.1).2.2.1
  have p : 0 < (Qj (R.D n) j).L1 := by
    exact_mod_cast (side0 t.1).trans_eq e.symm
  exact ⟨Φ,h,z (hok n) (R.prior n) tie p (J12.exact_Q _ _).u
    (e.le.trans (prior_side R hj n)) (trivial_prefix h _)⟩

end FH.J18
#print axioms FH.J18.insertions
