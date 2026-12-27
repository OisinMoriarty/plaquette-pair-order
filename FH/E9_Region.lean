/-
FH.E9_Region. Cube inclusions, volume and local square integrability.
-/
import FH.E9_Reduce
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

theorem _root_.FHE.L2s.mono (h : L2s U f) (e : W ⊆ U) : L2s W f :=
  ⟨h.1, (lintegral_mono_set e).trans_lt h.2⟩

theorem _root_.FHE.L2s.sub (h : L2s U f) (g : L2s U u) : L2s U (fun x => f x - u x) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

theorem _root_.FHE.L2s.abs (h : L2s U f) : L2s U (fun x => |f x|) :=
  ⟨(continuous_abs.measurable.comp h.1),by simpa only [sq_abs] using h.2⟩

theorem box_mem : y ∈ Qs R x ↔ dist y x < R := by
  rw [dist_eq_norm]
  by_cases hr : 0 < R
  · simp [Qs,pi_norm_lt_iff hr,Real.norm_eq_abs]
  · exact ⟨fun h => (hr ((abs_nonneg _).trans_lt (h 0))).elim,
      fun h => (hr ((norm_nonneg _).trans_lt h)).elim⟩

theorem box_ball (R : ℝ) (x : V) : Qs R x = Metric.ball x R :=
  Set.ext fun _ => box_mem

theorem box_fin (R : ℝ) (x : V) : volume (Qs R x) < ⊤ := by
  rw [box_ball]
  exact measure_ball_lt_top

theorem box_vol (x : V) (hr : 0 < R) : volume.real (Qs R x) = 8*R^3 := by
  have eq : Qs R x = Set.univ.pi (fun i => Set.Ioo (x i - R) (x i + R)) := by
    ext y
    simp only [Qs,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_Ioo,abs_lt]
    exact forall_congr' fun i => by constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have h (i : Fin 3) : x i + R - (x i - R) = 2*R := by ring
  rw [Measure.real,eq,volume_pi_pi]
  simp only [Real.volume_Ioo,h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ 2*R by positivity)]
  ring

theorem box_in (h : dist y x + s ≤ R) : Qs s y ⊆ Qs R x := by
  intro z hz
  rw [box_mem] at hz ⊢
  linarith only [dist_triangle z y x,h,hz]

theorem box_closed_in (h : dist y x + s < R) : Metric.closedBall y s ⊆ Qs R x := by
  intro z hz
  rw [box_mem]
  have e := Metric.mem_closedBall.mp hz
  linarith only [dist_triangle z y x,h,e]

theorem thicker (_h : s < R) (x : V) :
    ∀ y ∈ Qs s x, Metric.closedBall y (R-s) ⊆ Qs R x := by
  intro y hy
  apply box_closed_in
  linarith only [box_mem.mp hy]

theorem _root_.FHE.L2s.bdd (hU : volume U < ⊤) (hm : Measurable f)
    (h : ∀ x ∈ U, |f x| ≤ M) (mU : MeasurableSet U) : L2s U f := by
  apply L2s.of_sq hm
  refine Integrable.mono' (integrableOn_const (C:=M^2) hU.ne)
    (hm.pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem mU] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2

theorem cont_box (hf : Continuous f) (R : ℝ) (x : V) : L2s (Qs R x) f := by
  apply L2s.of_sq hf.measurable
  rw [box_ball]
  exact ((hf.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

#print axioms box_vol
end FHE.Interior
