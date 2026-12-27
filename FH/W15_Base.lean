/-
FH.W15_Base. The kernels with the sample insertions: `V0` (evolution `e^{-(t-s)Y}`, frozen after `β`) solves the Volterra equation about
the diagonal kernel `D0`, where `-Y = -diag a + B` (`base_eq`); insertions at fixed times keep the equation (`ins_eq`, `insW_eq`); with
diagonal insertions the diagonal kernel is explicit (`D_ins`). No axioms, no `sorry`.
-/
import FH.W15_Ins
import FH.HX_SC
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Filter Topology FH.HI FH.HX
noncomputable section
namespace FH.W15
open Classical

section abs
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
/-- bounded, jointly measurable kernel -/
structure BG (V : ℝ → ℝ → 𝔸) (c : ℝ) : Prop where
  m : StronglyMeasurable (Function.uncurry V)
  b : ∀ t s, ‖V t s‖ ≤ c
theorem BG.c0 {V : ℝ → ℝ → 𝔸} {c} (h : BG V c) : 0 ≤ c := (norm_nonneg _).trans (h.b 0 0)
theorem BG.bk {V : ℝ → ℝ → 𝔸} {c} (h : BG V c) (T) : BK T V c := ⟨h.m, fun t s _ _ _ => h.b t s⟩
/-- the equation of `V` about `D` -/
def KE (T : ℝ) (D V : ℝ → ℝ → 𝔸) (B : ℝ → 𝔸) : Prop := ∀ t s, 0 ≤ s → s ≤ t → t ≤ T → V t s = D t s + ∫ r in Set.Ioc s t, D t r * B r * V r s

theorem BG.ins {V : ℝ → ℝ → 𝔸} {c} (h : BG V c) (σ : ℝ) (g : 𝔸) : BG (insK V σ g) (c * ‖g‖ * c + c) := by
  have c0 := h.c0
  refine ⟨?_, fun t s => ?_⟩
  · have hs : MeasurableSet {x : ℝ × ℝ | x.2 ≤ σ ∧ σ < x.1} := (measurableSet_le measurable_snd measurable_const).inter (measurableSet_lt measurable_const measurable_fst)
    have h1 : StronglyMeasurable fun x : ℝ × ℝ => V x.1 σ * g * V σ x.2 :=
      ((h.m.comp_measurable (measurable_fst.prodMk measurable_const)).mul stronglyMeasurable_const).mul (h.m.comp_measurable (measurable_const.prodMk measurable_snd))
    exact StronglyMeasurable.ite hs h1 h.m
  · unfold insK
    split_ifs
    · refine ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h.b _ _) (norm_nonneg _))) (h.b _ _) (norm_nonneg _) (by positivity))).trans (by linarith)
    · exact (h.b _ _).trans (le_add_of_nonneg_left (by positivity))

theorem io_int {D V : ℝ → ℝ → 𝔸} {B : ℝ → 𝔸} {c d β : ℝ} (hD : BG D d) (hV : BG V c) (hB : StronglyMeasurable B) (bB : ∀ s, ‖B s‖ ≤ β) (t t' s a : ℝ) :
    IntegrableOn (fun r => D t' r * B r * V r s) (Set.Ioc a t) := by
  refine Measure.integrableOn_of_bounded (M := d * β * c) (by simp) (((hD.m.comp_measurable (measurable_const.prodMk measurable_id)).mul hB).mul
    (hV.m.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (hD.b _ _) (bB _) (norm_nonneg _) hD.c0)) (hV.b _ _) (norm_nonneg _)
    (mul_nonneg hD.c0 ((norm_nonneg _).trans (bB 0))))

/-- **an insertion at a fixed time keeps the equation** -/
theorem ins_eq {D V : ℝ → ℝ → 𝔸} {B : ℝ → 𝔸} {T c d β : ℝ} (hD : BG D d) (hV : BG V c) (hB : StronglyMeasurable B) (bB : ∀ s, ‖B s‖ ≤ β) (h : KE T D V B)
    (σ : ℝ) (g : 𝔸) : KE T (insK D σ g) (insK V σ g) B := by
  intro t s h0 h1 h3
  by_cases hw : s ≤ σ ∧ σ < t
  · rw [insK, insK, if_pos hw, if_pos hw]
    have e1 : Set.Ioc s t = Set.Ioc s σ ∪ Set.Ioc σ t := (Set.Ioc_union_Ioc_eq_Ioc hw.1 hw.2.le).symm
    have dj : Disjoint (Set.Ioc s σ) (Set.Ioc σ t) := Set.disjoint_left.2 fun r h h' => absurd h.2 (not_le.2 h'.1)
    have ne : ∀ᵐ r : ℝ, r ≠ σ := by rw [ae_iff]; simp
    have c1 : ∀ᵐ r ∂volume.restrict (Set.Ioc s σ), insK D σ g t r * B r * insK V σ g r s = D t σ * g * (D σ r * B r * V r s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [insK, insK, if_pos ⟨hr.2, hw.2⟩, if_neg fun h => absurd h.2 (not_lt.2 hr.2)]; noncomm_ring
    have c2 : ∀ᵐ r ∂volume.restrict (Set.Ioc σ t), insK D σ g t r * B r * insK V σ g r s = D t r * B r * V r σ * (g * V σ s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [insK, insK, if_neg fun h => absurd h.1 (not_le.2 hr.1), if_pos ⟨hw.1, hr.1⟩]; noncomm_ring
    have i1 := io_int hD hV hB bB σ σ s s
    have i2 := io_int hD hV hB bB t t σ σ
    have j1 : IntegrableOn (fun r => insK D σ g t r * B r * insK V σ g r s) (Set.Ioc s σ) := (integrable_congr c1).2 (i1.const_mul _)
    have j2 : IntegrableOn (fun r => insK D σ g t r * B r * insK V σ g r s) (Set.Ioc σ t) := (integrable_congr c2).2 (i2.mul_const _)
    rw [e1, setIntegral_union dj measurableSet_Ioc j1 j2, integral_congr_ae c1, integral_congr_ae c2]
    have k1 := (ContinuousLinearMap.mul ℝ 𝔸 (D t σ * g)).integral_comp_comm i1
    have k2 := ((ContinuousLinearMap.mul ℝ 𝔸).flip (g * V σ s)).integral_comp_comm i2
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at k1 k2
    rw [k1, k2, ← sub_eq_iff_eq_add'.2 (h σ s h0 hw.1 (hw.2.le.trans h3)), ← sub_eq_iff_eq_add'.2 (h t σ (h0.trans hw.1) hw.2.le h3)]
    noncomm_ring
  · rw [insK, insK, if_neg hw, if_neg hw, h t s h0 h1 h3]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    show D t r * B r * V r s = insK D σ g t r * B r * insK V σ g r s
    by_cases h2 : s ≤ σ
    · have h4 : t ≤ σ := not_lt.1 fun h => hw ⟨h2, h⟩
      rw [insK, insK, if_neg fun h => absurd h.2 (not_lt.2 h4), if_neg fun h => absurd h.2 (not_lt.2 (hr.2.trans h4))]
    · rw [insK, insK, if_neg fun h => absurd (hr.1.le.trans h.1) h2, if_neg fun h => absurd h.1 h2]

theorem insW_eq {D V : ℝ → ℝ → 𝔸} {B : ℝ → 𝔸} {T β : ℝ} (hD : ∃ d, BG D d) (hV : ∃ c, BG V c) (hB : StronglyMeasurable B) (bB : ∀ s, ‖B s‖ ≤ β) (h : KE T D V B)
    (m : ℕ) (A : Fin m → 𝔸) (τ : Fin m → ℝ) : (∃ d, BG (insW D m A τ) d) ∧ (∃ c, BG (insW V m A τ) c) ∧ KE T (insW D m A τ) (insW V m A τ) B := by
  induction m with
  | zero => exact ⟨hD, hV, h⟩
  | succ m ih =>
    obtain ⟨⟨d, a⟩, ⟨c, b⟩, e⟩ := ih (Fin.init A) (Fin.init τ)
    exact ⟨⟨_, a.ins _ _⟩, ⟨_, b.ins _ _⟩, ins_eq a b hB bB e _ _⟩
end abs

section mat
variable {n : Type} [Fintype n] [DecidableEq n]
/-- diagonal kernel, frozen outside `[0,β]` -/
def D0 (β : ℝ) (a : n → ℝ) (t s : ℝ) : Matrix n n ℂ := diagonal fun κ => Complex.exp (-(((cl β t - cl β s) * a κ : ℝ) : ℂ))

theorem cl_mono (β : ℝ) : Monotone (cl β) := fun s t h => max_le_max le_rfl (min_le_min h le_rfl)
theorem cl_nn (β t : ℝ) : 0 ≤ cl β t := le_max_left _ _
theorem cl_le {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) : cl β t ≤ β := max_le hβ (min_le_right _ _)
theorem cl_meas (β : ℝ) : Continuous (cl β) := continuous_const.max (continuous_id.min continuous_const)

/-- **the diagonal kernel with diagonal insertions** -/
theorem D_ins (β : ℝ) (a : n → ℝ) (m : ℕ) (g : Fin m → n → ℂ) (τ : Fin m → ℝ) (t s : ℝ) (h : s ≤ t) :
    insW (D0 β a) m (fun i => diagonal (g i)) τ t s = diagonal fun κ => Complex.exp (-(((cl β t - cl β s) * a κ : ℝ) : ℂ)) * ∏ i, if s ≤ τ i ∧ τ i < t then g i κ else 1 := by
  induction m generalizing t s with
  | zero => simp [insW, D0]
  | succ m ih =>
    show insK (insW (D0 β a) m (fun i => diagonal ((Fin.init g : Fin m → n → ℂ) i)) (Fin.init τ)) (τ (Fin.last m)) (diagonal (g (Fin.last m))) t s = _
    by_cases hw : s ≤ τ (Fin.last m) ∧ τ (Fin.last m) < t
    · rw [insK, if_pos hw, ih (Fin.init g) (Fin.init τ) _ _ hw.2.le, ih (Fin.init g) (Fin.init τ) _ _ hw.1, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext κ
      rw [Fin.prod_univ_castSucc, if_pos hw]
      have e1 : Complex.exp (-(((cl β t - cl β s) * a κ : ℝ) : ℂ)) = Complex.exp (-(((cl β t - cl β (τ (Fin.last m))) * a κ : ℝ) : ℂ)) *
          Complex.exp (-(((cl β (τ (Fin.last m)) - cl β s) * a κ : ℝ) : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : (∏ i : Fin m, if s ≤ τ i.castSucc ∧ τ i.castSucc < t then g i.castSucc κ else 1) =
          (∏ i : Fin m, if τ (Fin.last m) ≤ (Fin.init τ : Fin m → ℝ) i ∧ (Fin.init τ : Fin m → ℝ) i < t then (Fin.init g : Fin m → n → ℂ) i κ else 1) *
          ∏ i : Fin m, if s ≤ (Fin.init τ : Fin m → ℝ) i ∧ (Fin.init τ : Fin m → ℝ) i < τ (Fin.last m) then (Fin.init g : Fin m → n → ℂ) i κ else 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Fin.init]
        rcases le_or_gt (τ (Fin.last m)) (τ i.castSucc) with h1 | h1
        · rw [if_neg (show ¬ (s ≤ τ i.castSucc ∧ τ i.castSucc < τ (Fin.last m)) from fun h => absurd h.2 (not_lt.2 h1)), mul_one]
          exact if_congr ⟨fun h => ⟨h1, h.2⟩, fun h => ⟨hw.1.trans h1, h.2⟩⟩ rfl rfl
        · rw [if_neg (show ¬ (τ (Fin.last m) ≤ τ i.castSucc ∧ τ i.castSucc < t) from fun h => absurd h.1 (not_le.2 h1)), one_mul]
          exact if_congr ⟨fun h => ⟨h.1, h1⟩, fun h => ⟨h.1, h.2.trans hw.2⟩⟩ rfl rfl
      rw [e1, e2]; ring
    · rw [insK, if_neg hw, ih (Fin.init g) (Fin.init τ) _ _ h]
      congr 1; funext κ
      rw [Fin.prod_univ_castSucc, if_neg hw, mul_one]; rfl

attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] FH.AR.nrg FH.AR.nal FH.AR.nalR FH.AR.cpl

theorem gexp_U {Y : Matrix n n ℂ} (hY : Herm Y) (t : ℝ) : gexp t Y = FH.AR.U (-Y) t := by
  ext i j
  have h1 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • (-Y))).mapL (FH.AR.ent i j)
  have h2 := gexp_sum hY t i j
  refine h2.unique (h1.congr_fun fun k => ?_)
  rw [NormedSpace.expSeries_apply_eq, map_smul, FH.AR.ent_apply]
  have : (t • (-Y)) ^ k = ((-t) ^ k : ℝ) • Y ^ k := by rw [smul_neg, ← neg_smul, smul_pow]
  have e := (FH.AR.ent i j).map_smul ((-t) ^ k : ℝ) (Y ^ k)
  rw [FH.AR.ent_apply, FH.AR.ent_apply, Complex.real_smul] at e
  rw [this, e, Complex.real_smul]; push_cast; ring

theorem U_BG (A : Matrix n n ℂ) {β : ℝ} (hβ : 0 ≤ β) : ∃ c, BG (fun t s => FH.AR.U A (cl β t - cl β s)) c := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -β) (b := β)).exists_bound_of_continuousOn (FH.AR.U_cont A).continuousOn
  refine ⟨C, Continuous.stronglyMeasurable ?_, fun t s => hC _ ⟨?_, ?_⟩⟩
  · exact (FH.AR.U_cont A).comp (((cl_meas β).comp continuous_fst).sub ((cl_meas β).comp continuous_snd))
  · linarith [cl_nn β t, cl_le hβ s]
  · linarith [cl_nn β s, cl_le hβ t]

theorem V0_U {Y : Matrix n n ℂ} (hY : Herm Y) (β : ℝ) : V0 β Y = fun t s => FH.AR.U (-Y) (cl β t - cl β s) := by
  funext t s; exact gexp_U hY _
theorem D0_U (β : ℝ) (a : n → ℝ) : D0 β a = fun t s => FH.AR.U (-(diagonal fun k => (a k : ℂ))) (cl β t - cl β s) := by
  funext t s; ext i j
  rw [FH.AR.U_diag, D0, diagonal_apply]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl, Complex.ofReal_exp]; congr 1; push_cast; ring
  · rw [if_neg h, if_neg h]

/-- slope switched off after `β` -/
def off (β : ℝ) (B : Matrix n n ℂ) (r : ℝ) : Matrix n n ℂ := if r ≤ β then B else 0

theorem base_eq {Y B : Matrix n n ℂ} (hY : Herm Y) {a : n → ℝ} (hB : -Y = -(diagonal fun k => (a k : ℂ)) + B) {β : ℝ} (hβ : 0 ≤ β) (T : ℝ) :
    KE T (D0 β a) (V0 β Y) (off β B) := by
  intro t s h0 h1 h3
  rw [V0_U hY, D0_U]
  dsimp only
  rcases le_or_gt β s with hs | hs
  · have c1 : ∀ x, s ≤ x → cl β x = β := fun x hx => by unfold cl; rw [min_eq_right (hs.trans hx), max_eq_right hβ]
    rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun r hr => by
      show _ * off β B r * _ = 0
      rw [off, if_neg (not_le.2 (hs.trans_lt hr.1))]; simp]
    rw [c1 t h1, c1 s le_rfl, sub_self, FH.AR.U_zero, FH.AR.U_zero]; simp
  · have cs : cl β s = s := cl_id h0 hs.le
    have ct : cl β t = min t β := by unfold cl; exact max_eq_right (le_min (h0.trans h1) hβ)
    have st : s ≤ min t β := le_min h1 hs.le
    rw [cs, ct, hB, FH.AR.duhamel]
    congr 1
    have e1 : ∫ r in Set.Ioc s t, FH.AR.U (-(diagonal fun k => (a k : ℂ))) (min t β - cl β r) * off β B r * FH.AR.U (-(diagonal fun k => (a k : ℂ)) + B) (cl β r - s) =
        ∫ r in Set.Ioc s (min t β), FH.AR.U (-(diagonal fun k => (a k : ℂ))) (min t β - r) * B * FH.AR.U (-(diagonal fun k => (a k : ℂ)) + B) (r - s) := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; funext r
      by_cases hr : r ∈ Set.Ioc s (min t β)
      · have h2 := le_min_iff.1 hr.2
        rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show r ∈ Set.Ioc s t from ⟨hr.1, h2.1⟩), off, if_pos h2.2, cl_id (h0.trans hr.1.le) h2.2]
      · rw [Set.indicator_of_notMem hr]
        by_cases hr' : r ∈ Set.Ioc s t
        · rw [Set.indicator_of_mem hr', off, if_neg fun h => hr ⟨hr'.1, le_min hr'.2 h⟩]; simp
        · rw [Set.indicator_of_notMem hr']
    rw [e1, ← intervalIntegral.integral_of_le st]
    unfold FH.AR.ins
    have := intervalIntegral.integral_comp_sub_right (a := s) (b := min t β) (fun x => FH.AR.U (-(diagonal fun k => (a k : ℂ))) (min t β - s - x) * B * FH.AR.U (-(diagonal fun k => (a k : ℂ)) + B) x) s
    rw [sub_self] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun r _ => ?_
    dsimp only
    rw [sub_sub_sub_cancel_right]
#print axioms ins_eq
#print axioms D_ins
#print axioms base_eq
end mat
end FH.W15
