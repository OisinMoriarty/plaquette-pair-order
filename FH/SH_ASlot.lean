/-
  Fix one polynomially small slot width for the entire recursion.
  The shrinking upper bound on the cost of creating new exchanges
  ensures a quadratic upper bound on the total number per path.
-/
import FH.SH_ARaw
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P : Params} {Pal : Palette} {c : DConst} {s a Cm R : ℝ} {Q : Box} {lam : Record}

def budget (B : ℕ) := 16 + 16 * ((B:ℝ)^2 + 8)
def width (Cm s : ℝ) := s ^ (-(Cm + 4))
def start (Pal : Palette) (B : ℕ) (R : ℝ) :=
  max (2 * R) (max (1 / Pal.gap) (4 * (budget B + 1) / Pal.len))

theorem width_pos (Cm : ℝ) (hs : 0 < s) : 0 < width Cm s :=
  Real.rpow_pos_of_pos hs _
theorem width_le (Cm : ℝ) (hs : 1 ≤ s) : width Cm s ≤ s ^ (-Cm) :=
  Real.rpow_le_rpow_of_exponent_le hs (by linarith)
theorem log_width (hCm : 0 ≤ Cm) (hs : 1 ≤ s) :
    timeFactor (width Cm s) ≤ (Cm + 5) * (1 + Real.log s) := by
  have h0 := Real.log_nonneg hs
  have hp : 0 < s := by linarith
  rw [timeFactor,width,Real.log_rpow hp, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
  linarith
theorem enough {B : ℕ} (hCm : 0 ≤ Cm) (hs : 1 ≤ s) (hw : start Pal B R ≤ s) :
    width Cm s ≤ Pal.gap ∧
    4 * width Cm s * (budget B * s^2 + 1) ≤ Pal.len := by
  have hp : 0 < s := by linarith
  have h1 : 1 / Pal.gap ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have h2 : 4 * (budget B + 1) / Pal.len ≤ s :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  rw [div_le_iff₀ Pal.hgap] at h1
  rw [div_le_iff₀ Pal.hlen] at h2
  have h3 : width Cm s ≤ 1 / s^3 := by
    have hh := Real.rpow_le_rpow_of_exponent_le hs (show -(Cm+4) ≤ (-3:ℝ) by linarith)
    rw [Real.rpow_neg hp.le 3] at hh
    norm_num at hh
    rw [width, one_div, neg_add_rev]
    exact hh
  have h4 := one_le_pow₀ hs (n := 2)
  refine ⟨h3.trans ?_, ?_⟩
  · have he : s ≤ s^3 := by nlinarith [mul_le_mul_of_nonneg_left h4 hp.le]
    exact (one_div_le_one_div_of_le hp he).trans ((div_le_iff₀ hp).2 (by linarith))
  have hB : 0 ≤ budget B := by unfold budget; positivity
  have hδ := width_pos Cm hp
  calc
    _ ≤ 4 * (1 / s^3) * ((budget B + 1) * s^2) := by
      gcongr
      linarith
    _ = 4 * (budget B + 1) / s := by field_simp
    _ ≤ Pal.len := (div_le_iff₀ hp).2 (by linarith)

theorem setup (hd : D1 P c) (hk : KOk P c c.k₀) (hf : Pal.Fits P.B)
    (hn : 2 * (P.B^2 + 16) ≤ Pal.N)
    (hI : InhPorts P Cm a Q lam) (hCm : 0 ≤ Cm)
    (ha0 : 0 ≤ a) (ha : a ≤ allowance c) (hQ : Near c Q)
    (hw : start Pal P.B (stop P.B c Cm) ≤ Q.s) :
    Setup Pal P c Q lam a (stop P.B c Cm) (width Cm Q.s) (budget P.B * Q.s^2) := by
  have hs : 2 * stop P.B c Cm ≤ Q.s := (le_max_left _ _).trans hw
  have hB := stop_B P.B c Cm
  have h8 := B8 hd
  have h1 : 1 ≤ Q.s := by linarith
  have h2 : 2 * (P.B:ℝ) ≤ Q.s := by linarith
  have h3 : 0 < P.B := by exact_mod_cast (show (0:ℝ) < P.B by linarith)
  have he := enough hCm h1 hw
  refine ⟨hd,hk,hf,hn,?_,hB,ha0,fun s => rate_le hd ha,width_pos _ (by linarith),he.1,he.2,
    raw hd hI hCm ha0 ha⟩
  rw [last_half h3 h2]
  have hr := wr_of hd h2 hQ rfl
  exact hf.trans (by linarith [hr.lo,hr.len])

#print axioms setup
end FH.QG.SH.A
