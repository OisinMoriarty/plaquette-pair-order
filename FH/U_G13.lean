/-
FH.U_G13: the derivations of FH.GR_13 for the repaired statements of FH.U_GStmt. Only the declarations that depend on a repaired
definition are restated; the proofs are those of the original files, with the changes forced by the new hypotheses.
No axioms, no `sorry`.
-/
import FH.U_G9
import FH.GR_13
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FH FHG
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}
/-- NAMED. Jensen, Taylor's formula and (C23) in the proof of G.13, for the positive integrals -/
def Jen13 (rk : RankRule) (M : Model) : Prop := ∃ C > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ), d0 ≤ d →
  Hyp9 rk M F q s₀ CK μ m d J → ∀ e2, Eps2 M F q μ d J e2 → ∀ e hor b g s, UE e hor → Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g →
    let P := fun b s => PPhi M F q μ m d J (fe e hor b s) g
    P 0 0 ≤ (P b 0 + P (-b) 0) / 2 + C * e2 * b ^ 2 ∧
    P b 0 + s * deriv (P b) 0 ≤ (P (2 * b) 0 + P 0 (2 * s)) / 2 + C * s ^ 2 + C * e2 * (b ^ 2 + s ^ 2)
set_option maxHeartbeats 1000000 in
theorem G13_of (h9 : G_9 rk M) (hj : Jen13 rk M) (htr : Trans13 M) : G_13 rk M := by
  obtain ⟨C9, hC9, h9⟩ := h9
  obtain ⟨C, hC, hj⟩ := hj
  refine ⟨C, hC, fun F hF hτ s₀ => ?_⟩
  obtain ⟨CK, hCK, t9, h9⟩ := h9 F hF hτ s₀
  obtain ⟨CK', hCK', tj, hj⟩ := hj F hF hτ s₀
  refine ⟨max CK CK', lt_max_of_lt_left hCK, t9.sup tj, fun Cy hCy n => ?_⟩
  obtain ⟨d9, h9⟩ := h9 (2 * Cy) (by positivity) (n + 1)
  obtain ⟨dj, hj⟩ := hj Cy hCy
  obtain ⟨d1, hd1⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop hF.gpos).eventually (gt_mem_nhds (show 0 < 1 / Cy by positivity)))
  refine ⟨max (max d9 dj) (max ⌈d1⌉₊ 8), fun q hq μ m d J hd H e2 E e hor b g s ue hbs hg => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨dd9, ddj⟩, dd1, dd8⟩ := hd
  have H' : ∀ c, c ≤ max CK CK' → Hyp9 rk M F q s₀ c μ m d J := fun c hc =>
    ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.mono (mul_le_mul_of_nonneg_right hc (by positivity))⟩
  have J9 := (h9 q hq.left μ m d J dd9 (H' _ (le_max_left _ _))).1
  obtain ⟨j1, j2⟩ := hj q hq.right μ m d J ddj (H' _ (le_max_right _ _)) e2 E e hor b g s ue hbs hg
  have d8 : (8 : ℝ) ≤ d := by exact_mod_cast dd8
  have dp : (0 : ℝ) < d := by linarith
  have x0 : (0 : ℝ) < (d : ℝ) ^ (-F.γ) := by positivity
  have s1 : |s| ≤ 1 := by
    have a := hd1 d ((Nat.le_ceil _).trans (by exact_mod_cast dd1))
    have : |s| ≤ Real.sqrt (b ^ 2 + s ^ 2) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
    refine this.trans (hbs.trans ((mul_le_mul_of_nonneg_left a.le hCy.le).trans_eq ?_)); field_simp
  have nf : ∀ b' s', b' ^ 2 + s' ^ 2 ≤ 4 * (b ^ 2 + s ^ 2) → (fe e hor b' s').nm ≤ 2 * Cy * (d : ℝ) ^ (-F.γ) := fun b' s' h => by
    have e1 : (fe e hor b' s').nm = Real.sqrt (b' ^ 2 + s' ^ 2) := by
      unfold Fld.nm fe; congr 1; have := ue.1; simp only; linear_combination b' ^ 2 * this
    have e3 : Real.sqrt (4 * (b ^ 2 + s ^ 2)) = 2 * Real.sqrt (b ^ 2 + s ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e1]; refine (Real.sqrt_le_sqrt h).trans ?_
    rw [e3, mul_assoc]; exact mul_le_mul_of_nonneg_left hbs (by norm_num)
  set δ := (d : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) with hδ
  have δ0 : 0 < δ := by positivity
  have dl : 8 * δ ≤ (d : ℝ) ^ (-(n : ℝ)) := by
    have : (d : ℝ) ^ (-(n : ℝ)) = δ * d := by
      rw [hδ]; nth_rw 3 [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add dp]; push_cast; ring_nf
    rw [this]; nlinarith
  have pn1 : (d : ℝ) ^ (-(n : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg dp.le, Real.rpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have J1 : (d : ℝ) ≤ J := by exact_mod_cast H.1.2.2.1
  have V1 : 1 ≤ tvol d J := by unfold tvol; nlinarith
  have cmp : ∀ b' s', b' ^ 2 + s' ^ 2 ≤ 4 * (b ^ 2 + s ^ 2) → |Pd M q μ m d J (fe e hor b' s') g - PPhi M F q μ m d J (fe e hor b' s') g| ≤ 2 * δ := fun b' s' h => by
    obtain ⟨-, x1, x2, x3, x4, -⟩ := J9 g _ hg (nf b' s' h)
    have l := log_near x1 (ENNReal.toReal_pos x2 x3) x4 (by linarith)
    unfold Pd PPhi
    rw [← sub_div, abs_div, abs_of_pos (show 0 < tvol d J by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  have bs := add_nonneg (sq_nonneg b) (sq_nonneg s)
  have c1 := abs_le.1 (cmp 0 0 (by linarith)); have c2 := abs_le.1 (cmp b 0 (by nlinarith [sq_nonneg s, sq_nonneg b]))
  have c3 := abs_le.1 (cmp (-b) 0 (by nlinarith [sq_nonneg s, sq_nonneg b])); have c4 := abs_le.1 (cmp (2 * b) 0 (by nlinarith [sq_nonneg s]))
  have c5 := abs_le.1 (cmp 0 (2 * s) (by nlinarith [sq_nonneg b]))
  have sy : Pd M q μ m d J (fe e hor (-b) 0) g = Pd M q μ m d J (fe e hor b 0) g := by
    have := htr q μ m d J (b * e.1) (b * e.2) hor g; unfold fe; rw [neg_mul, neg_mul]; exact this
  have D := ((J9 g _ hg (nf b 0 (by nlinarith [sq_nonneg s, sq_nonneg b]))).2.2.2.2.2 ⟨0, 0, 0, 1, hor⟩ (by unfold Fld.nm; simp) rfl).1
  have ea : ∀ x : ℝ, FHG.Fld.add (fe e hor b 0) ⟨0, 0, 0, 1, hor⟩ x = fe e hor b x := fun x => by unfold FHG.Fld.add fe; simp
  simp only [ea] at D
  have D2 : |s * deriv (fun x => Pd M q μ m d J (fe e hor b x) g) 0 - s * deriv (fun x => PPhi M F q μ m d J (fe e hor b x) g) 0| ≤ δ := by
    rw [← mul_sub, abs_mul]
    calc _ ≤ 1 * δ := mul_le_mul s1 D (abs_nonneg _) zero_le_one
      _ = δ := one_mul _
  have D3 := abs_le.1 D2
  simp only at j1 j2 ⊢
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, D3.1, D3.2]

end FHGR.U
#print axioms FHGR.U.G13_of
