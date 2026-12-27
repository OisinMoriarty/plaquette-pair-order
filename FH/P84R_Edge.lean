/-
Paid flags dropped at the cube faces of a marked slab. Their reserved balls
are disjoint, and an inverse three-halves weight of the distance to finitely
many planes pays for all scales at once.
-/
import FH.P84R_Bundle
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical

def ramp (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1+‖s‖)^(-(3/2:ℝ)))
def rampMass : ℝ≥0∞ := ∫⁻ s : ℝ, ramp s

theorem ramp_meas : Measurable ramp := by unfold ramp; fun_prop

theorem rampMass_fin : rampMass < ⊤ := by
  have half : ∫⁻ s in Set.Ioi (0:ℝ), ramp s < ⊤ := by
    have j : IntegrableOn (fun s : ℝ => (s+1)^(-(3/2:ℝ))) (Set.Ioi 0) := by
      refine integrableOn_Ioi_deriv_of_nonneg' (g:=fun s : ℝ => -2*(s+1)^(-(1/2:ℝ))) (l:=-2*0)
        (fun s hs => ?_) (fun s hs => ?_) ?_
      · have hs : 0 ≤ s := hs
        have d := (((hasDerivAt_id s).add_const 1).rpow_const (p:=-(1/2:ℝ))
          (Or.inl (by simp only [id]; linarith))).const_mul (-2)
        convert d using 1
        simp only [id]
        rw [show (-(1/2:ℝ)-1) = -(3/2) by norm_num]
        ring
      · have hs : 0 < s := hs
        exact Real.rpow_nonneg (by linarith) _
      exact ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
        (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)).const_mul _
    have i := j.2
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun s hs => ?_) i
    have hs : 0 < s := hs
    unfold ramp
    rw [Real.norm_of_nonneg hs.le,add_comm 1 s,← ofReal_norm,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have flip : ∫⁻ s in Set.Iio (0:ℝ), ramp s = ∫⁻ s in Set.Ioi (0:ℝ), ramp s := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s:=Set.Ioi 0) measurableSet_Ioi ramp_meas
    rw [← h]
    have e : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext; simp
    rw [e]
    simp [ramp]
  have e : rampMass = (∫⁻ s in Set.Iic (0:ℝ), ramp s) + ∫⁻ s in Set.Ioi (0:ℝ), ramp s := by
    unfold rampMass
    rw [← lintegral_add_compl _ (measurableSet_Iic (a:=(0:ℝ))),Set.compl_Iic]
  rw [e,← setLIntegral_congr Iio_ae_eq_Iic,flip]
  exact ENNReal.add_lt_top.mpr ⟨half,half⟩

theorem ramp_shift (p : ℝ) : ∫⁻ s : ℝ, ramp (s-p) = rampMass :=
  lintegral_sub_right_eq_self (μ:=volume) ramp p

def side3 (L z r : ℝ) : Set ℝ := if z+r ≤ L then Set.Icc z (z+r) else Set.Icc (z-r) z

theorem side3_meas (L z r) : MeasurableSet (side3 L z r) := by
  unfold side3; split <;> exact measurableSet_Icc

theorem side3_vol (L z : ℝ) {r : ℝ} : volume (side3 L z r) = ENNReal.ofReal r := by
  unfold side3; split <;> rw [Real.volume_Icc] <;> congr 1 <;> ring

theorem side3_sub {L z r s : ℝ} (a : 0 ≤ z) (b : z ≤ L) (r0 : 0 ≤ r) (h : 2*r ≤ L)
    (m : s ∈ side3 L z r) : s ∈ Set.Icc 0 L ∧ |s-z| ≤ r := by
  unfold side3 at m
  split at m
  · exact ⟨⟨a.trans m.1,m.2.trans ‹_›⟩,abs_le.mpr ⟨by linarith [m.1],by linarith [m.2]⟩⟩
  · exact ⟨⟨by linarith [m.1],m.2.trans b⟩,abs_le.mpr ⟨by linarith [m.1],by linarith [m.2]⟩⟩

def corner3 (L : ℝ) (z : V3) (r : ℝ) : Set V3 :=
  side3 L z.1 r ×ˢ (side3 L z.2.1 r ×ˢ side3 L z.2.2 r)

theorem corner3_meas (L z r) : MeasurableSet (corner3 L z r) :=
  (side3_meas ..).prod ((side3_meas ..).prod (side3_meas ..))

theorem corner3_vol (L : ℝ) (z : V3) (r : ℝ) :
    volume (corner3 L z r) = ENNReal.ofReal r ^ 3 := by
  unfold corner3
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod,
    side3_vol,side3_vol,side3_vol]
  ring

def solid3 (L : ℝ) : Set V3 := Set.Icc 0 L ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 L)

def levy (S : Finset ℝ) (y : V3) : ℝ≥0∞ :=
  ∑ p ∈ S, (ramp (y.1-p) + (ramp (y.2.1-p) + ramp (y.2.2-p)))

theorem levy_mass (L : ℝ) (S : Finset ℝ) :
    ∫⁻ y in solid3 L, levy S y ≤ S.card * (3 * (rampMass * ENNReal.ofReal L ^ 2)) := by
  have m0 : ∀ p, Measurable fun s : ℝ => ramp (s-p) := fun p => ramp_meas.comp (measurable_id.sub_const p)
  have m1 : ∀ p, Measurable fun y : V3 => ramp (y.1-p) := fun p => (m0 p).comp measurable_fst
  have m2 : ∀ p, Measurable fun y : V3 => ramp (y.2.1-p) :=
    fun p => (m0 p).comp (measurable_fst.comp measurable_snd)
  have m3 : ∀ p, Measurable fun y : V3 => ramp (y.2.2-p) :=
    fun p => (m0 p).comp (measurable_snd.comp measurable_snd)
  have b : ∀ p, ∫⁻ s in Set.Icc 0 L, ramp (s-p) ≤ rampMass :=
    fun p => (setLIntegral_le_lintegral _ _).trans (ramp_shift p).le
  have v : (volume : Measure ℝ) (Set.Icc 0 L) = ENNReal.ofReal L := by
    rw [Real.volume_Icc,sub_zero]
  have r2 : (volume : Measure (ℝ × ℝ)).restrict (Set.Icc 0 L ×ˢ Set.Icc 0 L) =
      (volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L)) := by
    rw [Measure.volume_eq_prod,Measure.prod_restrict]
  have r3 : (volume : Measure V3).restrict (solid3 L) =
      (volume.restrict (Set.Icc 0 L)).prod
        ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L))) := by
    rw [← r2,Measure.prod_restrict]; rfl
  unfold levy
  rw [lintegral_finset_sum _ fun p _ => (m1 p).add ((m2 p).add (m3 p))]
  refine (Finset.sum_le_card_nsmul S _ (3 * (rampMass * ENNReal.ofReal L ^ 2)) fun p _ => ?_).trans
    (by rw [nsmul_eq_mul])
  rw [lintegral_add_left (m1 p),lintegral_add_left (m2 p),r3]
  have one : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
      [SFinite μ] [SFinite ν] (f : α → ℝ≥0∞), Measurable f →
      ∫⁻ z, f z.1 ∂(μ.prod ν) = (∫⁻ x, f x ∂μ) * ν Set.univ := by
    intro α β _ _ μ ν _ _ f hf
    rw [lintegral_prod (fun z : α × β => f z.1) (hf.comp measurable_fst).aemeasurable]
    simp only [lintegral_const]
    rw [lintegral_mul_const _ hf]
  have two : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
      [SFinite μ] [SFinite ν] (f : β → ℝ≥0∞), Measurable f →
      ∫⁻ z, f z.2 ∂(μ.prod ν) = (∫⁻ x, f x ∂ν) * μ Set.univ := by
    intro α β _ _ μ ν _ _ f hf
    rw [lintegral_prod (fun z : α × β => f z.2) (hf.comp measurable_snd).aemeasurable]
    simp only [lintegral_const]
  have u : (volume.restrict (Set.Icc 0 L)) Set.univ = ENNReal.ofReal L := by
    rw [Measure.restrict_apply_univ,v]
  have u2 : ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L))) Set.univ =
      ENNReal.ofReal L * ENNReal.ofReal L := by
    rw [← Set.univ_prod_univ,Measure.prod_prod,u]
  rw [one _ _ (fun s => ramp (s-p)) (m0 p),
    two _ _ (fun q : ℝ × ℝ => ramp (q.1-p)) ((m0 p).comp measurable_fst),
    two _ _ (fun q : ℝ × ℝ => ramp (q.2-p)) ((m0 p).comp measurable_snd),
    one _ _ (fun s => ramp (s-p)) (m0 p),two _ _ (fun s => ramp (s-p)) (m0 p),u2,u]
  calc
    _ ≤ rampMass * (ENNReal.ofReal L * ENNReal.ofReal L) +
        (rampMass * ENNReal.ofReal L * ENNReal.ofReal L +
          rampMass * ENNReal.ofReal L * ENNReal.ofReal L) := by gcongr <;> exact b p
    _ = _ := by ring

/-- One ball whose centre lies within r + w of a plane pays r^(3/2). -/
theorem levy_pay {L r w : ℝ} {S : Finset ℝ} {z : V3} (hr : 1 ≤ r) (hw : 0 ≤ w)
    (near : ∃ p ∈ S, |z.1-p| ≤ r+w ∨ |z.2.1-p| ≤ r+w ∨ |z.2.2-p| ≤ r+w)
    (z0 : z ∈ solid3 L) (h : 2*r ≤ L) :
    ENNReal.ofReal ((3+w)^(-(3/2:ℝ)) * r^(3/2:ℝ)) ≤ ∫⁻ y in corner3 L z r, levy S y := by
  have r0 : 0 < r := by linarith
  have low : ∀ {s c p : ℝ}, |s-c| ≤ r → |c-p| ≤ r+w →
      ENNReal.ofReal (((3+w)*r)^(-(3/2:ℝ))) ≤ ramp (s-p) := by
    intro s c p a b
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num))
    have t : |s-p| ≤ r+(r+w) := by
      have := abs_add_le (s-c) (c-p)
      rw [sub_add_sub_cancel] at this
      linarith
    rw [Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hr hw]
  have all : ∀ y ∈ corner3 L z r, ENNReal.ofReal (((3+w)*r)^(-(3/2:ℝ))) ≤ levy S y := by
    intro y hy
    obtain ⟨p,hp,c⟩ := near
    have a1 := (side3_sub z0.1.1 z0.1.2 r0.le h hy.1).2
    have a2 := (side3_sub z0.2.1.1 z0.2.1.2 r0.le h hy.2.1).2
    have a3 := (side3_sub z0.2.2.1 z0.2.2.2 r0.le h hy.2.2).2
    refine le_trans ?_ (Finset.single_le_sum
      (f:=fun p => ramp (y.1-p) + (ramp (y.2.1-p) + ramp (y.2.2-p))) (fun _ _ => zero_le _) hp)
    rcases c with c|c|c
    · exact (low a1 c).trans le_self_add
    · exact ((low a2 c).trans le_self_add).trans le_add_self
    · exact ((low a3 c).trans le_add_self).trans le_add_self
  refine le_trans (le_of_eq ?_) (setLIntegral_mono' (corner3_meas L z r) all)
  rw [setLIntegral_const,corner3_vol,← ENNReal.ofReal_pow r0.le,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) r0.le,mul_assoc]
  congr 1
  rw [← Real.rpow_natCast r 3,← Real.rpow_add r0]
  norm_num

theorem disjoint_mass {α : Type} (l : List α) (S : α → Set V3) (B : Set V3) (f : V3 → ℝ≥0∞)
    (m : ∀ e ∈ l, MeasurableSet (S e)) (s : ∀ e ∈ l, S e ⊆ B)
    (d : l.Pairwise fun a b => Disjoint (S a) (S b)) :
    (l.map fun e => ∫⁻ y in S e, f y).sum ≤ ∫⁻ y in B, f y := by
  have main : (l.map fun e => ∫⁻ y in S e, f y).sum = ∫⁻ y in {y | ∃ e ∈ l, y ∈ S e}, f y := by
    clear s
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h,t⟩ := List.pairwise_cons.mp d
      have q : {y | ∃ e ∈ a::l, y ∈ S e} = S a ∪ {y | ∃ e ∈ l, y ∈ S e} := by
        ext y; simp
      have m' : MeasurableSet {y | ∃ e ∈ l, y ∈ S e} := by
        have : {y | ∃ e ∈ l, y ∈ S e} = ⋃ e ∈ {e | e ∈ l}, S e := by ext; simp
        rw [this]
        exact MeasurableSet.biUnion (List.finite_toSet l).countable
          fun e he => m e (List.mem_cons_of_mem _ he)
      rw [List.map_cons,List.sum_cons,ih (fun e he => m e (List.mem_cons_of_mem _ he)) t,q,
        lintegral_union m']
      rw [Set.disjoint_left]
      rintro y hy ⟨e,he,k⟩
      exact Set.disjoint_left.mp (h e he) hy k
  rw [main]
  exact lintegral_mono_set fun y ⟨e,he,h⟩ => s e he h

/-- The total premium of disjoint balls near finitely many planes of a box. -/
theorem edge_premium {α : Type} {L w : ℝ} {S : Finset ℝ} (l : List α) (z : α → V3) (r : α → ℝ)
    (hw : 0 ≤ w) (hr : ∀ e ∈ l, 1 ≤ r e) (h : ∀ e ∈ l, 2*r e ≤ L)
    (z0 : ∀ e ∈ l, z e ∈ solid3 L)
    (near : ∀ e ∈ l, ∃ p ∈ S, |(z e).1-p| ≤ r e+w ∨ |(z e).2.1-p| ≤ r e+w ∨ |(z e).2.2-p| ≤ r e+w)
    (d : l.Pairwise fun a b => Disjoint (Q3 (z a) (r a)) (Q3 (z b) (r b))) :
    (l.map fun e => r e^(3/2:ℝ)).sum ≤
      (3+w)^(3/2:ℝ) * (S.card * (3 * (rampMass.toReal * L^2))) := by
  rcases l.eq_nil_or_concat with rfl|⟨l',e',hl⟩
  · simp only [List.map_nil,List.sum_nil]; positivity
  have L0 : 0 ≤ L := by
    have m : e' ∈ l := by rw [hl]; simp
    linarith [hr _ m,h _ m]
  clear hl l' e'
  have sub : ∀ e ∈ l, corner3 L (z e) (r e) ⊆ Q3 (z e) (r e) ∩ solid3 L := by
    intro e he y hy
    have r0 : 0 ≤ r e := by linarith [hr e he]
    have q := z0 e he
    have a1 := side3_sub q.1.1 q.1.2 r0 (h e he) hy.1
    have a2 := side3_sub q.2.1.1 q.2.1.2 r0 (h e he) hy.2.1
    have a3 := side3_sub q.2.2.1 q.2.2.2 r0 (h e he) hy.2.2
    exact ⟨⟨a1.2,a2.2,a3.2⟩,a1.1,a2.1,a3.1⟩
  have t := disjoint_mass l (fun e => corner3 L (z e) (r e)) (solid3 L) (levy S)
    (fun e _ => corner3_meas ..) (fun e he y hy => (sub e he hy).2)
    ((List.pairwise_iff_forall_sublist.mpr fun {a b} s =>
      ((List.pairwise_iff_forall_sublist.mp d) s).mono
        (fun y hy => (sub a (s.subset (by simp)) hy).1)
        (fun y hy => (sub b (s.subset (by simp)) hy).1)))
  have u := t.trans (levy_mass L S)
  have pay : ENNReal.ofReal ((3+w)^(-(3/2:ℝ)) * (l.map fun e => r e^(3/2:ℝ)).sum) ≤
      (l.map fun e => ∫⁻ y in corner3 L (z e) (r e), levy S y).sum := by
    have go : ∀ k : List α, (∀ e ∈ k, e ∈ l) →
        ENNReal.ofReal ((3+w)^(-(3/2:ℝ)) * (k.map fun e => r e^(3/2:ℝ)).sum) ≤
          (k.map fun e => ∫⁻ y in corner3 L (z e) (r e), levy S y).sum := by
      intro k
      induction k with
      | nil => simp
      | cons a k ih =>
        intro hk
        have ha := hk a List.mem_cons_self
        have s0 : 0 ≤ (k.map fun e => r e^(3/2:ℝ)).sum := List.sum_nonneg (by
          intro x hx
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
          exact Real.rpow_nonneg (by linarith [hr e (hk e (List.mem_cons_of_mem _ he))]) _)
        have a0 : 0 ≤ r a^(3/2:ℝ) := Real.rpow_nonneg (by linarith [hr a ha]) _
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add,
          ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add (levy_pay (hr a ha) hw (near a ha) (z0 a ha) (h a ha))
          (ih fun e he => hk e (List.mem_cons_of_mem _ he))
    exact go l fun _ h => h
  have v := pay.trans u
  have top : (S.card:ℝ≥0∞) * (3 * (rampMass * ENNReal.ofReal L ^ 2)) =
      ENNReal.ofReal (S.card * (3 * (rampMass.toReal * L^2))) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal rampMass_fin.ne,
      ENNReal.ofReal_pow L0]
    norm_num
  rw [top,ENNReal.ofReal_le_ofReal_iff (by positivity)] at v
  have c : (3+w)^(3/2:ℝ) * (3+w)^(-(3/2:ℝ)) = 1 := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  calc
    _ = (3+w)^(3/2:ℝ) * ((3+w)^(-(3/2:ℝ)) * (l.map fun e => r e^(3/2:ℝ)).sum) := by
      rw [← mul_assoc,c,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left v (by positivity)

#print axioms levy_mass
#print axioms edge_premium
end FH.P84R
