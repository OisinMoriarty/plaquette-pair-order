/-
FH.R6_In5: **Input C.0 for the starting family `F_0`** (`in5C`): every clause of Definition C.3 and `size`, `B_0 ≤ 1`; no open hypothesis (Lemma B.2, item 1: `heads_le`, for nonzero entries; otherwise the coefficient is zero). `eth`: the order of the constants: for `R₀` large `e^{-R₀}` is below the threshold of `ε` for `λ₀(R₀)`, because `ν_t < 1`. No axioms, no `sorry`.
-/
import FH.R6_Fj
import FH.R6_Con
import FH.R6_Re
import FH.R6_GZ
import FH.R6_C10
import FH.R6_Head
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
section
variable {D : Local} (hD : D.Good) (b : SBas D) {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
include hD
/-- **Definition C.3 for the primitives** -/
theorem ok5C {ε : ℝ} (e0 : 0 < ε) (P : Params) (hor : Bool) (hd : Even d) (h4 : 4 ≤ d) {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : δ ≤ 1 / 8) (g : ℝ) (Z : (F0B b ε P hor d J κ g).ι) :
    FH.R5.Ok5 (M := pmC d J P hor) (mGB d J) agB κ δ ((famC (F0B b ε P hor d J κ g)).lab Z) := by
  classical
  have g0 : 0 ≤ D.g := by have t0 := hD.τpos; have as := FH.P.aStar_pos hD; unfold Local.g; positivity
  refine { conn := szr_conn P hor Z.2.1 Z.2.2.1, m1 := Finset.card_pos.2 Z.2.1, prob := F0B_prob b ε P hor d J κ g Z, inside := F0B_inside b ε P hor d J κ g Z, res := fun i => i.elim, dis := fun i => i.elim, A0 := ENNReal.toReal_nonneg, tri := fun i => i.elim, gd := ?_, mm := marks_m b ε hor P κ g Z }
  refine ⟨fun _ => True, ae_of_all _ fun _ => trivial, fun y => ⟨fun p => (if cfg b ε hor d J Z.1 p.2.1.1 then f0 b ε P hor d J κ Z.1 p.1.1.1 p.2.1.1 y else 0), ?_, fun _ _ _ _ _ _ => rfl⟩, fun θ _ s _ => ⟨fun p q y h => f_reads b ε hor P κ Z.1 h.1 θ.1 y, fun ω G y hy => ?_, fun ω G => (F0B_diff b ε P hor d J κ g Z ω G θ s).differentiableOn, fun ω G y => ?_⟩⟩
  · have k := f0_jm (J := J) b ε hor P κ Z.1 y
    refine k.comp (Measurable.prodMk ?_ ?_)
    · exact measurable_subtype_coe.comp ((@measurable_fst _ _ _ (mGB d J)).comp measurable_fst)
    · exact measurable_fst.comp (measurable_fst.comp measurable_snd)
  · haveI : IsEmpty ((famC (F0B b ε P hor d J κ g)).lab Z).nF := inferInstanceAs (IsEmpty Empty)
    have hi : ((famC (F0B b ε P hor d J κ g)).lab Z).ind ω G s = 1 := Finset.prod_of_isEmpty _
    rw [hi, mul_one]
    by_cases hz : ((famC (F0B b ε P hor d J κ g)).lab Z).f ω G θ s y = 0
    · rw [hz, norm_zero]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    by_cases hc : cfg b ε hor d J Z.1 θ.1
    · have hn : ∀ k, sit b (FHG.tor d) ((θ.1.1.2.1 k).1.mat D ε hor) (θ.1.1.2.1 k).2.2 (θ.1.1.2.1 k).2.1 ≠ 0 := fun k e => hz (by
        show (if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 y else 0) = 0
        rw [if_pos hc]; unfold f0 swF
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e, mul_zero, mul_zero])]; simp)
      refine (F0B_le b ε P hor d J hD.τpos g0 κ g Z ω G θ s (hy.trans hδ)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hκ))) ENNReal.toReal_nonneg)
      refine le_trans ?_ (heads_le hD b ε hor Z.1 θ.1 (orient θ).2 hc hn)
      show (((((mkB b ε hor d J (orient θ)).filter fun z => z.cell ∈ SZr d J Z.1).filter fun z => z.head = true).card : ℕ) : ℝ) ≤ _
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    · have : ((famC (F0B b ε P hor d J κ g)).lab Z).f ω G θ s y = 0 := if_neg hc
      rw [this, norm_zero]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  · show (if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 (fun i => (y i : ℂ)) else 0).im = 0
    split_ifs
    · exact f0_re hD b ε P hor d J κ Z.1 ω.1 θ.1 y
    · rfl
/-- **Input C.0** -/
theorem in5C {ε : ℝ} (e0 : 0 < ε) (P : Params) (hor : Bool) (hd : Even d) (h4 : 4 ≤ d) (c : Cst) (hκ : 0 ≤ c.κ) (hδ : c.ys ≤ 1 / 8) (g lam₀ : ℝ) (hB : BLe c (F0B b ε P hor d J c.κ g) lam₀ 1) :
    In5 (M := pmC d J P hor) (mGB d J) agB c lam₀ 14 (famC (F0B b ε P hor d J c.κ g)) where
  ok := ok5C hD b e0 P hor hd h4 hκ hδ g
  flag _ := inferInstanceAs (IsEmpty Empty)
  size Z := szr_size P hor Z.2.1 Z.2.2.1
  B := hB
end
/-- **the order**: `λ₀(R₀)` grows like `R₀^{ν}`, `ν < 1` -/
theorem eth (c : Cst) (hc : c.Ok) (a A : ℝ) : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → a * c.lam R₀ 0 + A ≤ R₀ := by
  have hν : c.ν < 1 := by
    by_contra h; push_neg at h
    have h1 : (1:ℝ) ≤ c.ϱ := by linarith [hc.r.1]
    have : c.ϱ ^ (1:ℝ) ≤ c.ϱ ^ c.ν := Real.rpow_le_rpow_of_exponent_le h1 h
    rw [Real.rpow_one] at this
    have s : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith [hc.r.1, hc.n.2.1]
  let K : ℝ := |a| * (1 + |c.CP * (2 * Real.log 2 + 2 * Real.log c.ϱ)|) + |A|
  have l1 := (tendsto_rpow_neg_atTop (sub_pos.2 hν)).eventually (ge_mem_nhds (show (0:ℝ) < 1 / (4 * (|a| + 1)) by positivity))
  have l2 := Real.isLittleO_log_id_atTop.def (c := 1 / (4 * (|a| * (2 * |c.CP|) + 1))) (by positivity)
  obtain ⟨R₁, h⟩ := Filter.eventually_atTop.1 (l1.and (l2.and (Filter.eventually_ge_atTop (max 1 (2 * K)))))
  refine ⟨max 1 R₁, le_max_left _ _, fun R hR => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h R ((le_max_right _ _).trans hR)
  have R1 : 1 ≤ R := (le_max_left _ _).trans hR
  have R0 : 0 < R := by linarith
  have hK : 2 * K ≤ R := (le_max_right _ _).trans a3
  have a1 : R ^ c.ν ≤ 1 / (4 * (|a| + 1)) * R := by
    have : R ^ c.ν = R ^ (-(1 - c.ν)) * R := by
      conv_rhs => rw [show R ^ (-(1 - c.ν)) * R = R ^ (-(1 - c.ν)) * R ^ (1:ℝ) by rw [Real.rpow_one], ← Real.rpow_add R0]
      congr 1; ring
    rw [this]; exact mul_le_mul_of_nonneg_right a1 R0.le
  rw [Real.norm_of_nonneg (Real.log_nonneg R1), id, Real.norm_of_nonneg R0.le] at a2
  have e : c.lam R 0 = 1 + R ^ c.ν + c.CP * (2 * Real.log (2 * R) + 2 * Real.log c.ϱ) := by
    have := (lam_tail hc R1 0).tsum_eq
    unfold Cst.lam; rw [this]; unfold Cst.Rj; simp
  have b1 : |a| * R ^ c.ν ≤ R / 4 := by
    calc |a| * R ^ c.ν ≤ (|a| + 1) * (1 / (4 * (|a| + 1)) * R) := mul_le_mul (by linarith) a1 (Real.rpow_nonneg R0.le _) (by positivity)
      _ = R / 4 := by field_simp
  have b2 : |a| * (2 * |c.CP|) * Real.log R ≤ R / 4 := by
    calc |a| * (2 * |c.CP|) * Real.log R ≤ (|a| * (2 * |c.CP|) + 1) * (1 / (4 * (|a| * (2 * |c.CP|) + 1)) * R) := mul_le_mul (by linarith) a2 (Real.log_nonneg R1) (by positivity)
      _ = R / 4 := by field_simp
  have b3 : a * c.lam R 0 ≤ |a| * (1 + |c.CP * (2 * Real.log 2 + 2 * Real.log c.ϱ)| + R ^ c.ν + 2 * |c.CP| * Real.log R) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [e, Real.log_mul (by norm_num) R0.ne']
    have p := Real.rpow_nonneg R0.le c.ν; have q := Real.log_nonneg R1
    have : 1 + R ^ c.ν + c.CP * (2 * (Real.log 2 + Real.log R) + 2 * Real.log c.ϱ) = 1 + R ^ c.ν + c.CP * (2 * Real.log 2 + 2 * Real.log c.ϱ) + 2 * c.CP * Real.log R := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + R ^ c.ν), abs_mul (2 * c.CP), abs_mul 2, abs_of_nonneg q, abs_two]; linarith
  have := le_abs_self A
  have k : K = |a| * (1 + |c.CP * (2 * Real.log 2 + 2 * Real.log c.ϱ)|) + |A| := rfl
  nlinarith
end FH.R6
#print axioms FH.R6.in5C
#print axioms FH.R6.eth
