/-
Fubini and linearity for the actual law on torus histories and cut placements.
-/
import FH.DT_D11
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

abbrev Test := Site × ℝ → THist → ℝ≥0∞
def JM (X : Test) : Prop := ∀ (p : Site) (w : Word) (n : ℕ) (ev : Fin n → FreeEvent),
  Measurable fun z : ZT n => X (p,z.1) (tH w z.2 ev)
def HM (X : THist → ℝ≥0∞) : Prop := ∀ (w : Word) (n : ℕ) (ev : Fin n → FreeEvent),
  Measurable fun ts : Fin n → ℝ => X (tH w ts ev)
def mix (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (b : V3_D) (o : Site) (X : Test) : ℝ≥0∞ :=
  meanPl m fun y => ZperF P Φ m b (X (y.1 + o,y.2))
def place (m : ℕ) (o : Site) (X : Test) (h : THist) : ℝ≥0∞ :=
  meanPl m fun y => X (y.1 + o,y.2) h

variable {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} {b : V3_D} {o : Site}

theorem JM.place_ms {X : Test} (h : JM X) (m : ℕ) (o : Site) : HM (place m o X) := by
  intro w n ev
  unfold place meanPl
  refine (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_).div_const _
  exact (h (_+o) w n ev).lintegral_prod_left'

theorem JM.add {X Y : Test} (h : JM X) (k : JM Y) : JM (fun y a => X y a + Y y a) :=
  fun p w n ev => (h p w n ev).add (k p w n ev)
theorem JM.smul {X : Test} (h : JM X) (r : ℝ≥0∞) : JM (fun y a => r * X y a) :=
  fun p w n ev => (h p w n ev).const_mul _
theorem JM.sum {ι : Type} (s : Finset ι) {X : ι → Test} (h : ∀ i ∈ s, JM (X i)) :
    JM (fun y a => ∑ i ∈ s, X i y a) :=
  fun p w n ev => Finset.measurable_sum _ fun i hi => h i hi p w n ev
theorem JM.hist {X : THist → ℝ≥0∞} (h : HM X) : JM (fun _ => X) :=
  fun _ w n ev => (h w n ev).comp measurable_snd

theorem zf_mono {X Y : THist → ℝ≥0∞} (h : ∀ x, X x ≤ Y x) :
    ZperF P Φ m b X ≤ ZperF P Φ m b Y := by
  rw [zperF_eq,zperF_eq]
  refine Finset.sum_le_sum fun w _ => ENNReal.tsum_le_tsum fun n =>
    ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => mul_le_mul_left' (h _) _

theorem zf_reg (hd : b₀ ∣ m) (hm : 0 < m) {X Y : THist → ℝ≥0∞}
    (h : ∀ x, RegT m (0,0) x → X x ≤ Y x) : ZperF P Φ m b X ≤ ZperF P Φ m b Y := by
  rw [zperF_eq,zperF_eq]
  refine Finset.sum_le_sum fun w _ => ENNReal.tsum_le_tsum fun n =>
    ENNReal.tsum_le_tsum fun ev => lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (DR.simplex_meas _ n)] with ts ht
  have m1 : StrictMono ts := ht.1
  have r := ht.2
  rw [(cube_len hd hm).1,(cube_len hd hm).2] at r
  unfold wT
  split
  next hw =>
    refine mul_le_mul_left' (h _ ?_) _
    have mem : ∀ e ∈ (tH (w0 m w) ts ev).2, ∃ i, e = (ts i,ev i) := fun e he => by
      obtain ⟨i,hi⟩ := (List.mem_ofFn' _ _).1 he; exact ⟨i,hi.symm⟩
    refine ⟨List.pairwise_ofFn.2 (fun i j hij => m1 hij),fun e he => ?_,fun e he => ?_,fun e he => ?_,hw.2,fun x hx => ?_⟩
    · obtain ⟨i,rfl⟩ := mem e he; exact r i
    · obtain ⟨i,rfl⟩ := mem e he; exact (r i).1.ne'
    · obtain ⟨i,rfl⟩ := mem e he
      obtain ⟨x,o,a,b,a',b',h1,h2,h3⟩ := hw.1 i
      exact ⟨x,o,a,b,a',b',h1,by rw [cube_sites hd hm] at h2; exact h2,h3⟩
    · unfold tH; simp only [w0,dif_neg (show x ∉ (cubeBox (m / b₀)).sites by rw [cube_sites hd hm]; exact hx)]
  · simp

theorem zf_smul (r : ℝ≥0∞) (hr : r ≠ ⊤) (X : THist → ℝ≥0∞) :
    ZperF P Φ m b (fun x => r * X x) = r * ZperF P Φ m b X := by
  rw [zperF_eq,zperF_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ hr]
  exact lintegral_congr fun ts => mul_left_comm _ _ _

theorem zf_add (ms : MeasT Φ m) {X : THist → ℝ≥0∞} (h : HM X) (Y : THist → ℝ≥0∞) :
    ZperF P Φ m b (fun x => X x + Y x) = ZperF P Φ m b X + ZperF P Φ m b Y := by
  rw [zperF_eq,zperF_eq,zperF_eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← ENNReal.tsum_add]; refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_add]; refine tsum_congr fun ev => ?_
  rw [← lintegral_add_left ((wT_meas ms b _ ev).mul (h _ _ ev))]
  exact lintegral_congr fun ts => mul_add _ _ _

theorem zf_sum (ms : MeasT Φ m) {ι : Type} (s : Finset ι) (X : ι → THist → ℝ≥0∞) (h : ∀ i ∈ s, HM (X i)) :
    ZperF P Φ m b (fun x => ∑ i ∈ s, X i x) = ∑ i ∈ s, ZperF P Φ m b (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zperF_eq]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [zf_add ms (h i (Finset.mem_insert_self ..)), ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]



theorem zf_time (ms : MeasT Φ m) {X : Test} (h : JM X) (p : Site) :
    (∫⁻ t in Set.Ico (0 : ℝ) m, ZperF P Φ m b (X (p,t))) =
    ZperF P Φ m b (fun a => ∫⁻ t in Set.Ico (0 : ℝ) m, X (p,t) a) := by
  have wme : ∀ (w : WW m) (n : ℕ) (ev : Fin n → FreeEvent), Measurable fun z : ZT n =>
      wT P Φ m b (w0 m w) ev z.2 * X (p,z.1) (tH (w0 m w) z.2 ev) :=
    fun w n ev => ((wT_meas ms b _ ev).comp measurable_snd).mul (h p _ n ev)
  simp only [zperF_eq]
  rw [lintegral_finset_sum _ (fun w _ => Measurable.ennreal_tsum fun n =>
    Measurable.ennreal_tsum fun ev => (wme w n ev).lintegral_prod_right')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lintegral_tsum (fun n => (Measurable.ennreal_tsum (fun ev => (wme w n ev).lintegral_prod_right')).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_tsum (fun ev => (wme w n ev).lintegral_prod_right'.aemeasurable)]
  refine tsum_congr fun ev => ?_
  rw [lintegral_lintegral_swap (wme w n ev).aemeasurable]
  refine lintegral_congr fun ts => lintegral_const_mul' (wT P Φ m b (w0 m w) ev ts)
    (fun t : ℝ => X (p,t) (tH (w0 m w) ts ev)) ?_
  unfold wT; split <;> simp

theorem pl_pos (hd : b₀ ∣ m) (hm : 0 < m) :
    0 < (((m / b₀ : ℕ) : ℝ) ^ 2 * m) := by
  have h : 0 < m / b₀ := (Nat.one_le_div_iff (by norm_num [b₀])).2 (Nat.le_of_dvd hm hd)
  positivity

set_option maxHeartbeats 650000 in
theorem mix_swap (hd : b₀ ∣ m) (hm : 0 < m) (ms : MeasT Φ m) {X : Test} (h : JM X) :
    mix P Φ m b o X = ZperF P Φ m b (place m o X) := by
  have hn := ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (pl_pos hd hm)))
  let T : Site → THist → ℝ≥0∞ := fun p a => ∫⁻ t in Set.Ico (0 : ℝ) m, X (p,t) a
  have mt : ∀ p, HM (T p) := fun p w n ev => (h p w n ev).lintegral_prod_left'
  unfold mix place meanPl
  simp only [ENNReal.div_eq_inv_mul]
  rw [zf_smul _ hn]
  refine congrArg (fun w => (er (((m / b₀ : ℕ) : ℝ) ^ 2 * m))⁻¹ * w) ?_
  rw [zf_sum ms]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [zf_sum ms]
    · exact Finset.sum_congr rfl fun j _ => zf_time ms h _
    · exact fun j _ => mt _
  · exact fun i _ w n ev => Finset.measurable_sum _ fun j _ => mt _ w n ev


theorem JM.hm {X : Test} (h : JM X) (y : Site × ℝ) : HM (X y) :=
  fun w n ev => (h y.1 w n ev).comp (measurable_const.prodMk measurable_id)
theorem JM.zf_meas {X : Test} (h : JM X) (ms : MeasT Φ m) (p : Site) :
    Measurable fun t => ZperF P Φ m b (X (p,t)) := by
  simp only [zperF_eq]
  refine Finset.measurable_sum _ fun w _ => Measurable.ennreal_tsum fun n => Measurable.ennreal_tsum fun ev => ?_
  have e : Measurable fun z : ZT n =>
      wT P Φ m b (w0 m w) ev z.2 * X (p,z.1) (tH (w0 m w) z.2 ev) :=
    ((wT_meas ms b _ ev).comp measurable_snd).mul (h p _ n ev)
  exact e.lintegral_prod_right'

theorem mix_mono {X Y : Test} (h : ∀ y x, X y x ≤ Y y x) :
    mix P Φ m b o X ≤ mix P Φ m b o Y := by
  unfold mix meanPl
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    lintegral_mono fun t => zf_mono (h _)) _

theorem mix_add (ms : MeasT Φ m) {X : Test} (h : JM X) (Y : Test) :
    mix P Φ m b o (fun y a => X y a + Y y a) = mix P Φ m b o X + mix P Φ m b o Y := by
  unfold mix meanPl
  rw [← ENNReal.add_div]
  refine congrArg (fun w => w / _) ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [← lintegral_add_left (h.zf_meas ms _)]
  exact lintegral_congr fun t => zf_add ms (h.hm _) _

theorem mix_smul (r : ℝ≥0∞) (hr : r ≠ ⊤) (X : Test) :
    mix P Φ m b o (fun y a => r * X y a) = r * mix P Φ m b o X := by
  unfold mix meanPl
  simp only [zf_smul r hr,lintegral_const_mul' r _ hr,← Finset.mul_sum,div_eq_mul_inv,mul_assoc]

theorem mix_sum (ms : MeasT Φ m) {ι : Type} (s : Finset ι) (X : ι → Test) (h : ∀ i ∈ s, JM (X i)) :
    mix P Φ m b o (fun y a => ∑ i ∈ s, X i y a) = ∑ i ∈ s, mix P Φ m b o (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mix,meanPl,zperF_eq]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [mix_add ms (h i (Finset.mem_insert_self ..)),ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

theorem pl_const (hd : b₀ ∣ m) (hm : 0 < m) (v : ℝ≥0∞) : meanPl m (fun _ => v) = v := by
  have hp := ENNReal.ofReal_pos.mpr (pl_pos hd hm)
  unfold meanPl
  suffices h : (∑ i ∈ Finset.range (m / b₀), ∑ j ∈ Finset.range (m / b₀),
      ∫⁻ t in Set.Ico (0 : ℝ) m, v) = v * er (((m / b₀ : ℕ) : ℝ) ^ 2 * m) by
    dsimp only
    rw [h,ENNReal.mul_div_cancel_right hp.ne' ENNReal.ofReal_ne_top]
  simp only [setLIntegral_const,Real.volume_Ico,sub_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
  simp only [ENNReal.ofReal_natCast]
  ring

theorem mix_hist (hd : b₀ ∣ m) (hm : 0 < m) (X : THist → ℝ≥0∞) :
    mix P Φ m b o (fun _ => X) = ZperF P Φ m b X := pl_const hd hm _

theorem mix_bound (hd : b₀ ∣ m) (hm : 0 < m) (ms : MeasT Φ m) {X : Test} (h : JM X)
    {r : ℝ} {Y : THist → ℝ≥0∞} (bound : ∀ a, RegT m (0,0) a → place m o X a ≤ er r * Y a) :
    mix P Φ m b o X ≤ er r * ZperF P Φ m b Y := by
  rw [mix_swap hd hm ms h,← zf_smul _ ENNReal.ofReal_ne_top]
  exact zf_reg hd hm bound

end FH.DT
#print axioms FH.DT.mix_bound
#print axioms FH.DT.mix_sum
#print axioms FH.DT.mix_hist

