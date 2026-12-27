/-
A twelfth-moment majorant for the increments and a small volume cost on the torus.
-/
import FH.R6_Pref
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R6.CN
open FH FH.C FH.PA FH.PB FH.BR Classical
variable {c : Cst} (hc : c.Ok) {R₀ : ℝ} (h1 : 1 ≤ R₀)
include hc h1

theorem xj12_le (i : ℕ) : xj c R₀ i * c.Rj R₀ i ^ 12 ≤ c.C4 / R₀ * (1 / 4) ^ i := by
  have r := Rj0 hc h1 i; have r1 := Rj1 hc h1 i
  have c4 : 0 ≤ c.C4 := by linarith [hc.pos.2.2.2.2]
  have R0 : 0 < R₀ := by linarith
  calc xj c R₀ i * c.Rj R₀ i ^ 12 = c.C4 * c.Rj R₀ i ^ 21 * Real.exp (-(c.lam R₀ i * 2 ^ i)) := by unfold xj; ring
    _ ≤ c.C4 * c.Rj R₀ i ^ 21 * (1 / c.Rj R₀ i ^ 200) := by gcongr; exact exp200 hc h1 i
    _ ≤ c.C4 * c.Rj R₀ i ^ 21 * (1 / c.Rj R₀ i ^ 22) := by gcongr <;> [exact r1; norm_num]
    _ = c.C4 * (1 / c.Rj R₀ i) := by field_simp
    _ ≤ c.C4 * (1 / (R₀ * 4 ^ i)) := by gcongr; exact Rj_ge hc h1 i
    _ = _ := by rw [one_div_pow]; field_simp
theorem Tj12_le (j : ℕ) : ∑ i ∈ Finset.range j, xj c R₀ i * c.Rj R₀ i ^ 12 ≤ c.C4 / R₀ * 2 := by
  have R0 : 0 < R₀ := by linarith
  have c4 : 0 ≤ c.C4 := by linarith [hc.pos.2.2.2.2]
  have g : ∑ i ∈ Finset.range j, (1 / 4 : ℝ) ^ i ≤ 2 := by
    refine (Summable.sum_le_tsum _ (fun i _ => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc _ ≤ ∑ i ∈ Finset.range j, c.C4 / R₀ * (1 / 4) ^ i := Finset.sum_le_sum fun i _ => xj12_le hc h1 i
    _ = c.C4 / R₀ * ∑ i ∈ Finset.range j, (1 / 4 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ c.C4 / R₀ * 2 := by gcongr

theorem Sj_small (j : ℕ) : ∑ i ∈ Finset.range j, xj c R₀ i ≤ c.C4 / R₀ * 2 :=
  (Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (xj0 hc h1 i)
    (one_le_pow₀ (Rj1 hc h1 i))).trans (Tj12_le hc h1 j)

variable {M : PM} {j : ℕ} {U : Pot M} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
  (hU : FH.C.C17 c R₀ j U) (hp : PotOkC agree c R₀ j U)
include hU hp in
theorem on_small (X : Finset M.Cell) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) (ω : M.Hist) (G : ML M) : ‖U.on X y ω G‖ ≤ X.card * (c.C4 / R₀ * 2) := by
  obtain ⟨b, b0, b1, b2, b3⟩ := maj hc h1 hU (fun a => (hp a).1) X (fun _ => 1) fun _ => zero_le_one
  have le : ∀ a, ‖(if Disjoint (U.sup a) X then 0 else U.val a ω G y)‖ ≤ b a := fun a => by
    split_ifs with h
    · rw [norm_zero]; exact b0 a
    · obtain ⟨h3, h4⟩ := b1 a h
      rw [h4, one_mul]; exact toR h3 (hy.trans (del_mon hc h1 (hp a).1)) _ _
  refine (tsum_of_norm_bounded b2.hasSum le).trans (b3.trans ?_)
  simp only [one_mul]
  exact mul_le_mul_of_nonneg_left (Sj_small hc h1 j) (Nat.cast_nonneg _)

omit hc h1 in
theorem cube_width {Q : Box} (hcube : Q.IsCube) (hs : 128 ≤ Q.s) :
    (Q.L1 : ℝ) ≤ 2 * Q.s ∧ (Q.L2 : ℝ) ≤ 2 * Q.s := by
  have hh := (abs_le.mp hcube.2.2.1).2
  norm_num [b₀] at hh
  rw [← hcube.2.1]
  constructor <;> linarith

omit hc h1 in
theorem cls_in_ball {d J : ℕ} [NeZero d] [NeZero J] {Q : Box}
    (hcube : Q.IsCube) (hs : 128 ≤ Q.s) :
    ∃ a, cls' (d:=d) (J:=J) Q ⊆ Bl a Q.s := by
  refine ⟨(Q.x1 + ((Q.L1 : ℝ) - 1) / 2, Q.x2 + ((Q.L2 : ℝ) - 1) / 2, Q.t0 + Q.len / 2),?_⟩
  obtain ⟨a,b⟩ := cube_width hcube hs
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := (Finset.mem_filter.mp hz).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simp only [rlc] at h₁ h₂ h₃
  simp only [dP,max_le_iff]
  exact ⟨by linarith,by linarith,by linarith [hcube.2.2.2]⟩

theorem torus_lower (hU : FH.C.C17 c R₀ j U) (hp : PotOkC agree c R₀ j U)
    (X : Finset M.Cell) {s : ℝ} (hs : 0 ≤ s) (hX : (X.card : ℝ) ≤ c.Cv * s ^ 3)
    (hsm : 4 * c.C4 * c.Cv ≤ R₀) (ω : M.Hist) :
    -(s ^ 3 / 2) ≤ (U.on X 0 ω ∅).re := by
  have hb := on_small hc h1 hU hp X (y:=0) (by rw [norm_zero]; exact (del0 hc h1 _).le) ω ∅
  have h4 : 1 ≤ c.C4 := hc.pos.2.2.2.2
  have r : 0 < R₀ := by linarith
  have hcost : c.Cv * (c.C4 / R₀ * 2) ≤ 1 / 2 := by
    field_simp
    linarith
  have h' : ‖U.on X 0 ω ∅‖ ≤ s ^ 3 / 2 := by
    calc _ ≤ _ := hb
      _ ≤ c.Cv * s ^ 3 * (c.C4 / R₀ * 2) := by gcongr
      _ = s ^ 3 * (c.Cv * (c.C4 / R₀ * 2)) := by ring
      _ ≤ s ^ 3 * (1/2) := by gcongr
      _ = _ := by ring
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans h')).1

end FH.R6.CN
#print axioms FH.R6.CN.torus_lower
