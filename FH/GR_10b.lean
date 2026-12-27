/-
FH.GR_10b: the choice of `L₁` (G.3) with Theorem G.10 in the form `G_10L` (slope in `I_R`), which `GR_10` derives. The proof is that of `exists_L1`.
-/
import FH.GR_10
import FH.GR_Cite1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

theorem exists_L1L (hM : M.Ok) (f19 : F_19 rk M) (g10 : G_10L rk M) (c11 : C11at rk M) (pH : PartH_all rk M) :
    ∃ h : HC, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, ∃ L₁ : ℝ, 1 ≤ L₁ ∧ IsL1 rk M F q t h s₀ L₁ := by
  obtain ⟨h, pH⟩ := pH
  refine ⟨h, fun F hF hτ s₀ => ?_⟩
  obtain ⟨t1, f19⟩ := f19 F hF hτ s₀
  obtain ⟨t2, g10⟩ := g10 F hF hτ s₀
  obtain ⟨t3, c11⟩ := c11 F hF hτ s₀
  obtain ⟨t4, pH⟩ := pH F hF hτ
  refine ⟨(t1.sup t2).sup (t3.sup t4), fun q => ?_⟩
  obtain ⟨c, hc, s1, f19⟩ := f19 q
  obtain ⟨L2, g10⟩ := g10 (2 * b₀) dvd_rfl (by norm_num [b₀]) q c hc
  obtain ⟨L3, c11⟩ := c11 q
  obtain ⟨L4, pH⟩ := pH q
  refine ⟨max 1 (max (2 * |s1| + 2048) (max L2 (max L3 L4))), le_max_left _ _, fun ε he R hR hL hin => ?_⟩
  have l1 : 2 * |s1| + 2048 ≤ (R : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have l2 : (L2 : ℝ) ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have l3 : L3 ≤ (R : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have l4 : L4 ≤ (R : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have Rp : (0 : ℝ) < R := by linarith [abs_nonneg s1]
  have e0 : 0 < q.ε₀ := he.e0.1
  -- `ℓ`
  have el1 : (ellOf (2 * b₀) R : ℝ) ≤ R / 2 := by
    have : ellOf (2 * b₀) R ≤ R / 2 := Nat.mul_div_le _ _
    calc (ellOf (2 * b₀) R : ℝ) ≤ ((R / 2 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ R / 2 := Nat.cast_div_le
  have el2 : (R : ℝ) / 2 - 1024 ≤ ellOf (2 * b₀) R := by
    have : R ≤ 2 * ellOf (2 * b₀) R + 2048 := by simp only [ellOf, b₀]; omega
    have : (R : ℝ) ≤ 2 * ellOf (2 * b₀) R + 2048 := by exact_mod_cast this
    linarith
  have elp : (0 : ℝ) < ellOf (2 * b₀) R := by
    have : (512 : ℕ) ≤ ellOf (2 * b₀) R := by
      have : (2048 : ℝ) ≤ R := by linarith [abs_nonneg s1]
      have : 2048 ≤ R := by exact_mod_cast this
      simp only [ellOf, b₀]; omega
    have : (512 : ℝ) ≤ ellOf (2 * b₀) R := by exact_mod_cast this
    linarith
  have top : ∀ μ m, InI M F q R μ → Sub M ε μ m → Top10 rk M F { q with ε := ε } μ m R := by
    intro μ m hμ hs J hJ hJ0
    have I := hin μ m hμ hs
    refine g10 ε he.left.right μ m R J (by exact_mod_cast l2) hR hJ hJ0 hμ hs I ?_
    refine f19 _ (by linarith [le_abs_self s1]) ε μ m (InI.mono (q := { q with ε := ε }) hF hM e0 elp (by linarith) hμ) hs ⟨he.left.left, I.mono ?_⟩
    have g := hF.x.gap.1
    nlinarith
  refine ⟨top, pH ε he.right.right R l4 hR fun μ m hμ hs => ⟨top μ m hμ hs, c11 ε he.right.left R l3 μ m hμ hs (hin μ m hμ hs)⟩⟩


end FHGR
#print axioms FHGR.exists_L1L
