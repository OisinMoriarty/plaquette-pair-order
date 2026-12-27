/-
FH.SY_Ker: **`KerJ` is a theorem** (`kerJ`): `(Q,G,e) ↦ μ^Q_G(·|e)` of the path model `pmC` is measurable, jointly in the cube, the mark list and the exterior record (l. 988, ; l. 1062).
Marks enter only through the inserted actions; `Gh G` = these actions as a history, a measurable function of `G` for `mGB` (`mG_out`). No axioms, no `sorry`.
-/
import FH.PF_Mout
import FH.R6_KerM
import FH.R6_OutB
import FH.K_Tst
open MeasureTheory FH.C FH.PA FH.PB FH.R6
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.SY
open FH.K (QM Dm)
open FH.PD (dec_m fun_fac set_fac mkH_of hs_mk hs_meas skt_unique skt_pw lint_val val_emb)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J] {Z : Type} [MeasurableSpace Z] {Q : Z → Box}
/-! ## families of cubes -/
instance : Countable Phase := by
  have : Function.Injective fun p : Phase => (p.o, p.up1, p.up2, p.rev) := fun p q h => by cases p; cases q; simp_all
  exact this.countable
lemma qm_id : QM fun Q : Box => Q := by
  have h : Measurable fun Q : Box => ((Q.x1, Q.x2, Q.L1, Q.L2), (Q.t0, Q.len, Q.s), (Q.ph.o, Q.ph.up1, Q.ph.up2, Q.ph.rev)) := comap_measurable _
  have r := measurable_fst.comp (measurable_snd.comp h)
  have a : Dm fun Q : Box => ((Q.x1, Q.x2, Q.L1, Q.L2), (Q.ph.o, Q.ph.up1, Q.ph.up2, Q.ph.rev)) := .of_countable ((measurable_fst.comp h).prodMk (measurable_snd.comp (measurable_snd.comp h)))
  have t0 : Measurable fun Q : Box => Q.t0 := measurable_fst.comp r
  have ln : Measurable fun Q : Box => Q.len := measurable_fst.comp (measurable_snd.comp r)
  exact ⟨a.comp fun q => (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, (⟨q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩ : Phase)), t0, t0.add ln, measurable_snd.comp (measurable_snd.comp r), ln⟩
lemma Dm.cm {α : Type*} {Y : Type} [MeasurableSpace Y] {F : Z → α} (h : Dm F) {f : Y → Z} (hf : Measurable f) : Dm fun y => F (f y) :=
  ⟨h.1.mono (by rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩), fun a => hf (h.2 a)⟩
lemma QM.cm {Y : Type} [MeasurableSpace Y] (h : QM Q) {f : Y → Z} (hf : Measurable f) : QM fun y => Q (f y) := ⟨Dm.cm h.i hf, h.t0.comp hf, h.t1.comp hf, h.s.comp hf, h.len.comp hf⟩
lemma qm_cb : QM fun Q : CbB d J => Q.1 := QM.cm qm_id measurable_subtype_coe
lemma cdf_m {p : ℝ} {f : Z → ℝ} (h : Measurable f) : Measurable fun z => cdf p (f z) := by
  have : (fun z => cdf p (f z)) = fun z => f z - p * ((⌊f z / p + 1 / 2⌋ : ℤ) : ℝ) := by funext z; unfold cdf; rw [round_eq]
  rw [this]
  exact h.sub (((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (flr_m.comp ((h.div_const _).add_const _))).const_mul _)
lemma inT_f (hQ : QM Q) {t : Z → ℝ} (ht : Measurable t) : MeasurableSet {z | inT (Q z) J (t z)} :=
  measurableSet_lt (FH.K.abs_m (cdf_m (ht.sub (hQ.t0.add (hQ.len.div_const _))))) (hQ.len.div_const _)
lemma inS_f (hQ : QM Q) (x : Pl d) : MeasurableSet {z | inS (Q z) x} :=
  hQ.i.pre {q | |cdf d ((x.1 : ℕ) - (q.1 + ((q.2.2.1 : ℝ) - 1) / 2))| < q.2.2.1 / 2 ∧ |cdf d ((x.2 : ℕ) - (q.2.1 + ((q.2.2.2.1 : ℝ) - 1) / 2))| < q.2.2.2.1 / 2}
lemma seam_f (hQ : QM Q) (x : Pl d) : MeasurableSet {z | seam (Q z) J x} := (inS_f hQ x).inter (inT_f hQ measurable_const)
lemma inA_f (hQ : QM Q) {t : Z → ℝ} (ht : Measurable t) (a : Ac d) : MeasurableSet {z | inA (Q z) J (t z, a)} :=
  (inT_f hQ ht).inter (FH.R6.mall fun u => FH.R6.mimp (u ∈ uo a) (inS_f hQ u.1))
lemma dep_f (hQ : QM Q) (c : RC d J) : MeasurableSet {z | 0 < dep (Q z) c} := by
  have a : Measurable fun z => ((Q z).L1 : ℝ) := (hQ.i.comp fun q => (q.2.2.1 : ℝ)).measb
  have b : Measurable fun z => ((Q z).L2 : ℝ) := (hQ.i.comp fun q => (q.2.2.2.1 : ℝ)).measb
  have a1 : Measurable fun z => ((Q z).x1 : ℝ) := (hQ.i.comp fun q => (q.1 : ℝ)).measb
  have b1 : Measurable fun z => ((Q z).x2 : ℝ) := (hQ.i.comp fun q => (q.2.1 : ℝ)).measb
  unfold dep rlc
  refine measurableSet_lt measurable_const (Measurable.sub_const (Measurable.min ?_ (Measurable.min ?_ ?_)) _)
  · exact (a.div_const _).sub (FH.K.abs_m (cdf_m (measurable_const.sub (a1.add ((a.sub_const _).div_const _)))))
  · exact (b.div_const _).sub (FH.K.abs_m (cdf_m (measurable_const.sub (b1.add ((b.sub_const _).div_const _)))))
  · exact (hQ.len.div_const _).sub (FH.K.abs_m (cdf_m (measurable_const.sub (hQ.t0.add (hQ.len.div_const _)))))
lemma fract_m {f : Z → ℝ} (h : Measurable f) : Measurable fun z => Int.fract (f z) :=
  h.sub ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (flr_m.comp h))
lemma md_m {f : Z → ℝ} (h : Measurable f) : Measurable fun z => md J (f z) := (fract_m (h.div_const _)).const_mul _
lemma mdR_m {f : Z → ℝ} (h : Measurable f) : Measurable fun z => mdR J (f z) := (measurable_const.sub (fract_m (h.neg.div_const _))).const_mul _
/-! ## letters at measurable times -/
variable (c : Nm d) {T : Z → Fin c.1 → ℝ} {a : Z → ℝ}
lemma tc (hT : Measurable T) (i : Fin c.1) : Measurable fun z => T z i := (measurable_pi_apply i).comp hT
lemma vl_f (hT : Measurable T) (ha : Measurable a) (x : Pl d) : Measurable fun z => vl (⟨c, T z⟩ : Hs d) x (a z) :=
  fun_fac (β := Fin c.1 → Bool) (v := fun z i => decide (T z i ≤ a z)) (measurable_pi_lambda _ fun i => dec_m (measurableSet_le (tc c hT i) ha)) fun z z' e => by
    simp only [funext_iff, decide_eq_decide] at e
    unfold vl; simp only [e]
lemma vm_f (hT : Measurable T) (ha : Measurable a) (x : Pl d) : Measurable fun z => vm (⟨c, T z⟩ : Hs d) x (a z) :=
  fun_fac (β := Fin c.1 → Bool) (v := fun z i => decide (T z i < a z)) (measurable_pi_lambda _ fun i => dec_m (measurableSet_lt (tc c hT i) ha)) fun z z' e => by
    simp only [funext_iff, decide_eq_decide] at e
    unfold vm; simp only [e]
/-- the constraints on the interior path -/
lemma Kin_f (hQ : QM Q) (hT : Measurable T) {w0 w1 : Z → Pl d → Letter} (h0 : Measurable w0) (h1 : Measurable w1) : MeasurableSet {z | Kin (Q z) J (w0 z) (w1 z) (⟨c, T z⟩ : Hs d)} := by
  refine mand ?_ (mand (mall fun x => mim (inS_f hQ x) (mand (eq_m (vl_f c hT (md_m hQ.t0) x) ((measurable_pi_apply x).comp h0)) (eq_m (vm_f c hT (mdR_m hQ.t1) x) ((measurable_pi_apply x).comp h1))))
    (mall fun x => mim (seam_f hQ x) (eq_m (vl_f c hT measurable_const x) (measurable_const (a := c.2.1 x)))))
  have h := mall fun i : Fin c.1 => mall fun x : Pl d => mall fun p : Letter × Letter => mimp (tu (c.2.2 i) x = some p)
    (mim (mand (inS_f hQ x) (inT_f (J := J) hQ (tc c hT i))) (eq_m (vm_f c hT (tc c hT i) x) (measurable_const (a := p.1))))
  exact h
/-- the interior weight -/
lemma Din_f (P : Params) (g : ℝ) (hQ : QM Q) (hT : Measurable T) : Measurable fun z => Din P g (Q z) J (⟨c, T z⟩ : Hs d) := by
  classical
  have a : Measurable fun z => ∏ i : Fin c.1, if inA (Q z) J (T z i, c.2.2 i) then am P g (c.2.2 i) else 1 :=
    Finset.measurable_prod _ fun i _ => Measurable.ite (inA_f hQ (tc c hT i) _) measurable_const measurable_const
  have b : Measurable fun z => ocR J (⟨c, T z⟩ : Hs d) fun x t => inS (Q z) x ∧ inT (Q z) J t := by
    unfold ocR
    refine Finset.measurable_sum _ fun x _ => ?_
    have m : Measurable fun p : Z × ℝ => if inS (Q p.1) x ∧ inT (Q p.1) J p.2 then ((vl (⟨c, T p.1⟩ : Hs d) x p.2).n : ℝ) else 0 :=
      Measurable.ite (mand (inS_f (QM.cm hQ measurable_fst) x) (inT_f (QM.cm hQ measurable_fst) measurable_snd))
        ((measurable_from_top (f := fun l : Letter => (l.n : ℝ))).comp (vl_f c (hT.comp measurable_fst) measurable_snd x)) measurable_const
    simp only [intervalIntegral.integral_of_le (Nat.cast_nonneg (α := ℝ) J)]
    refine mcg (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0:ℝ) J))).measurable fun z => ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases h : inS (Q z) x ∧ inT (Q z) J t
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm
  exact ENNReal.measurable_ofReal.comp (a.mul (Real.measurable_exp.comp (b.const_mul _)))
/-! ## the marks as a history -/
/-- the inserted actions of `G` -/
def Gh (G : Finset (MkB d J)) : Hs d := mkH (fun _ => .e) (FH.PB.skt (unB G))
theorem Gh_m : @Measurable _ _ (mGB d J) _ (Gh (d := d) (J := J)) := by
  classical
  refine FH.PF.mG_out _ (fun n v => mkH (fun _ => .e) (FH.PB.skt (FH.PF.lv v))) (fun n => ?_) fun n v hv => ?_
  · have h := (FH.PF.hcv_m (J := J) (n := n) (fun _ : Pl d => Letter.e) (N := 0) Fin.elim0).comp (measurable_id.prodMk (measurable_const (a := (Fin.elim0 : Fin 0 → ℝ))))
    refine mcg h fun v => ?_
    show mkH _ (FH.PB.skt ((List.ofFn _) ++ _)) = _
    rw [List.ofFn_zero, List.nil_append]; rfl
  · show mkH _ (FH.PB.skt _) = mkH _ (FH.PB.skt _)
    rw [skt_unique ((FH.PF.lv_pm hv).trans (List.mergeSort_perm _ _).symm) (skt_pw _)]
    rfl
lemma acs_Gh (G : Finset (MkB d J)) : (acs (Gh G)).Perm (unB G) := by unfold Gh; rw [acs_mkH']; exact List.mergeSort_perm _ _
/-- labels of the free events, without conditions -/
abbrev Fm (d : ℕ) [NeZero d] := Σ n : ℕ, (Pl d → Letter) × (Fin n → EvT d)
open Classical in
/-- glued history of a label -/
def gl (Q : Box) (J : ℕ) (gh eh : Hs d) (c : Fm d) (t : Fin c.1 → ℝ) : Hs d :=
  mkH (fun x => if seam Q J x then c.2.1 x else eh.1.2.1 x) (FH.PB.skt (acs eh ++ (List.ofFn fun i => (t i, (Sum.inl (c.2.2 i) : Ac d))) ++ acs gh))
lemma glu_gl (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) (c : Lin Q J d) (t) : glu Q G e c t = gl Q J (Gh G) e.2.2.1 c.1 t := by
  unfold glu gl
  rw [skt_unique (((acs_Gh G).symm.append_left _).trans (List.mergeSort_perm _ _).symm) (skt_pw _)]; rfl
instance : Countable (Fm d) := inferInstance
/-- the condition of `Lin` -/
def okL (Q : Box) (J : ℕ) (c : Fm d) : Prop := (∀ x, ¬ seam Q J x → c.2.1 x = .e) ∧ ∀ i, ∀ u ∈ uo (Sum.inl (c.2.2 i) : Ac d), inS Q u.1
lemma okL_f (hQ : QM Q) (c : Fm d) : MeasurableSet {z | okL (Q z) J c} :=
  mand (mall fun x => mim (mnot (seam_f hQ x)) (MeasurableSet.const _)) (mall fun i => mall fun u => mimp _ (inS_f hQ u.1))
variable (P : Params) (g : ℝ)
/-- the parameters: cube, marks (as a history), record -/
abbrev Pr (d J : ℕ) [NeZero d] [NeZero J] := CbB d J × Hs d × ExB d J
open Classical in
/-- the integrand with all parameters -/
def Kg (H : Hs d → ℝ≥0∞) (p : Pr d J) (c : Fm d) (t : Fin c.1 → ℝ) : ℝ≥0∞ :=
  if okL p.1.1 J c ∧ t ∈ Ti p.1.1 J c.1 then Kf P g p.1.1 H p.2.2 (gl p.1.1 J p.2.1 p.2.2.2.2.1 c t) else 0
/-- the glued history for a fixed pattern of the seam -/
def gS (c : Fm d) (s : Pl d → Bool) (gh eh : Hs d) (t : Fin c.1 → ℝ) : Hs d :=
  mkH (fun x => if s x = true then c.2.1 x else eh.1.2.1 x) (FH.PB.skt (acs eh ++ (List.ofFn fun i => (t i, (Sum.inl (c.2.2 i) : Ac d))) ++ acs gh))
lemma gS_m1 (c : Fm d) (s : Pl d → Bool) (b b' : Nm d) : Measurable fun p : (Fin b'.1 → ℝ) × ((Fin b.1 → ℝ) × (Fin c.1 → ℝ)) => gS c s ⟨b', p.1⟩ ⟨b, p.2.1⟩ p.2.2 := by
  have h1 : Lm fun p : (Fin b'.1 → ℝ) × ((Fin b.1 → ℝ) × (Fin c.1 → ℝ)) => acs (⟨b, p.2.1⟩ : Hs d) :=
    Lm.of (τ := fun i (p : (Fin b'.1 → ℝ) × ((Fin b.1 → ℝ) × (Fin c.1 → ℝ))) => p.2.1 i) (fun i => (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) b.2.2
  have h2 : Lm fun p : (Fin b'.1 → ℝ) × ((Fin b.1 → ℝ) × (Fin c.1 → ℝ)) => (List.ofFn fun i => (p.2.2 i, (Sum.inl (c.2.2 i) : Ac d))) :=
    Lm.of (τ := fun i (p : (Fin b'.1 → ℝ) × ((Fin b.1 → ℝ) × (Fin c.1 → ℝ))) => p.2.2 i) (fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)) _
  have h3 : Lm fun p : (Fin b'.1 → ℝ) × ((Fin b.1 → ℝ) × (Fin c.1 → ℝ)) => acs (⟨b', p.1⟩ : Hs d) :=
    Lm.of (τ := fun i (p : (Fin b'.1 → ℝ) × ((Fin b.1 → ℝ) × (Fin c.1 → ℝ))) => p.1 i) (fun i => (measurable_pi_apply i).comp measurable_fst) b'.2.2
  exact Lm.skt (Lm.app (Lm.app h1 h2) h3) (fun x => if s x = true then c.2.1 x else b.2.1 x)
set_option maxHeartbeats 1000000 in
lemma gS_m (c : Fm d) (s : Pl d → Bool) : Measurable fun p : Hs d × (Hs d × (Fin c.1 → ℝ)) => gS c s p.1 p.2.1 p.2.2 := by
  refine hs_prod fun b' => ?_
  have h : Measurable fun q : Hs d × ((Fin b'.1 → ℝ) × (Fin c.1 → ℝ)) => gS c s ⟨b', q.2.1⟩ q.1 q.2.2 := hs_prod fun b => by
    have r : Measurable fun q : (Fin b.1 → ℝ) × ((Fin b'.1 → ℝ) × (Fin c.1 → ℝ)) => (q.2.1, (q.1, q.2.2)) := (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact (gS_m1 c s b b').comp r
  have r : Measurable fun q : (Fin b'.1 → ℝ) × (Hs d × (Fin c.1 → ℝ)) => (q.2.1, (q.1, q.2.2)) := (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact h.comp r
set_option maxHeartbeats 1000000 in
lemma gl_m (c : Fm d) : Measurable fun p : Pr d J × (Fin c.1 → ℝ) => gl p.1.1.1 J p.1.2.1 p.1.2.2.2.2.1 c p.2 := by
  classical
  have ms : Measurable fun p : Pr d J × (Fin c.1 → ℝ) => fun x : Pl d => decide (seam p.1.1.1 J x) := measurable_pi_lambda _ fun x => dec_m (seam_f (QM.cm qm_cb (measurable_fst.comp measurable_fst)) x)
  have r1 : Measurable fun p : Pr d J × (Fin c.1 → ℝ) => p.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have r2 : Measurable fun p : Pr d J × (Fin c.1 → ℝ) => p.1.2.2.2.2.1 := e_h.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have q := pat ms (F := fun s (p : Pr d J × (Fin c.1 → ℝ)) => gS c s p.1.2.1 p.1.2.2.2.2.1 p.2) fun s => (gS_m c s).comp (r1.prodMk (r2.prodMk measurable_snd))
  refine mcg q fun p => ?_
  unfold gS gl
  simp only [decide_eq_true_eq]
lemma Kf_m {H : Hs d → ℝ≥0∞} (hH : Measurable H) : Measurable fun p : Hs d × Pr d J => Kf P g p.2.1.1 H p.2.2.2 p.1 := by
  classical
  refine hs_prod fun c => ?_
  have q : QM fun p : (Fin c.1 → ℝ) × Pr d J => p.2.1.1 := QM.cm qm_cb (measurable_fst.comp measurable_snd)
  have me : Measurable fun p : (Fin c.1 → ℝ) × Pr d J => p.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have mh : Measurable fun p : (Fin c.1 → ℝ) × Pr d J => (⟨c, p.1⟩ : Hs d) := (hs_mk c).comp measurable_fst
  exact Measurable.ite (mand (mh FH.PD.can_meas) (Kin_f c q measurable_fst (e_w0.comp me) (e_w1.comp me))) ((Din_f c P g q measurable_fst).mul (hH.comp mh)) measurable_const
lemma Kg_m {H : Hs d → ℝ≥0∞} (hH : Measurable H) (c : Fm d) : Measurable fun p : Pr d J × (Fin c.1 → ℝ) => Kg P g H p.1 c p.2 := by
  classical
  have q : QM fun p : Pr d J × (Fin c.1 → ℝ) => p.1.1.1 := QM.cm qm_cb (measurable_fst.comp measurable_fst)
  refine Measurable.ite (mand (okL_f q c) (mand (measurable_snd (FH.AR.simp_meas _ _)) (mall fun i => inT_f q ((measurable_pi_apply i).comp measurable_snd)))) ?_ measurable_const
  exact (Kf_m P g hH).comp ((gl_m c).prodMk measurable_fst)
theorem ker_all (Q : CbB d J) (G : Finset (MkB d J)) (e : ExB d J) {H : Hs d → ℝ≥0∞} (hH : Measurable H) : open Classical in
    ∫⁻ ω : HB d J, H ω.1 ∂kerC P g Q.1 G e = if Rok Q.1 e then ∑' c : Fm d, ∫⁻ t : Fin c.1 → ℝ, Kg P g H (Q, Gh G, e) c t else 0 := by
  classical
  rw [ker_lint P g Q.1 G e hH]
  refine if_congr Iff.rfl ?_ rfl
  let S : Set (Fm d) := {c | okL Q.1 J c}
  let F : Fm d → ℝ≥0∞ := fun c => ∫⁻ t in Ti Q.1 J c.1, Kf P g Q.1 H e (gl Q.1 J (Gh G) e.2.2.1 c t)
  have e1 : ∑' c : Lin Q.1 J d, ∫⁻ t in Ti Q.1 J c.1.1, Kf P g Q.1 H e (glu Q.1 G e c t) = ∑' c, S.indicator F c := by
    simp only [glu_gl]; exact tsum_subtype S F
  rw [e1]
  refine tsum_congr fun c => ?_
  by_cases h : okL Q.1 J c
  · rw [Set.indicator_of_mem (show c ∈ S from h)]
    show ∫⁻ t in Ti Q.1 J c.1, _ = _
    rw [← lintegral_indicator (Ti_meas Q.1 c.1)]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ti Q.1 J c.1
    · rw [Set.indicator_of_mem ht]; exact (if_pos ⟨h, ht⟩).symm
    · rw [Set.indicator_of_notMem ht]; exact (if_neg fun q => ht q.2).symm
  · rw [Set.indicator_of_notMem (show c ∉ S from h)]
    exact (lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun t => if_neg fun q => h q.1)).symm
/-- the conditions on the record, jointly with the cube -/
theorem Rok_m : MeasurableSet {p : CbB d J × ExB d J | Rok p.1.1 p.2} := by
  classical
  have q : QM fun p : CbB d J × ExB d J => p.1.1 := QM.cm qm_cb measurable_fst
  have mh : Measurable fun p : CbB d J × ExB d J => p.2.2.2.1 := e_h.comp measurable_snd
  have a1 := mh (FH.PD.can_meas (d := d) (J := J))
  have a2 : MeasurableSet {p : CbB d J × ExB d J | ∀ a ∈ acs p.2.2.2.1, ¬ inA p.1.1 J a} := by
    have : Measurable fun p : Hs d × CbB d J => (∀ a ∈ acs p.1, ¬ inA p.2.1 J a : Prop) := hs_prod fun c => by
      have e : (fun p : (Fin c.1 → ℝ) × CbB d J => (∀ a ∈ acs (⟨c, p.1⟩ : Hs d), ¬ inA p.2.1 J a : Prop)) = fun p => ∀ i, ¬ inA p.2.1 J (p.1 i, c.2.2 i) := funext fun p => propext
        ⟨fun h i => h _ (mem_acs'.2 ⟨i, rfl⟩), fun h a ha => by obtain ⟨i, rfl⟩ := mem_acs'.1 ha; exact h i⟩
      rw [e]
      exact measurableSet_setOf.1 (mall fun i => mnot (inA_f (QM.cm qm_cb measurable_snd) ((measurable_pi_apply i).comp measurable_fst) _))
    exact measurableSet_setOf.2 (this.comp (mh.prodMk measurable_fst))
  have a3 : MeasurableSet {p : CbB d J × ExB d J | ∀ x, seam p.1.1 J x → p.2.2.2.1.1.2.1 x = .e} := mall fun x => mim (seam_f q x) (eq_m ((FH.PD.nm_meas fun c => c.2.1 x).comp mh) measurable_const)
  have a4 : MeasurableSet {p : CbB d J × ExB d J | ∀ x, ¬ inS p.1.1 x → p.2.1 x = .e ∧ p.2.2.1 x = .e} := mall fun x => mim (mnot (inS_f q x))
    (mand (eq_m ((measurable_pi_apply x).comp (e_w0.comp measurable_snd)) measurable_const) (eq_m ((measurable_pi_apply x).comp (e_w1.comp measurable_snd)) measurable_const))
  have a5 : MeasurableSet {p : CbB d J × ExB d J | ∀ z ∈ p.2.2.2.2, ¬ 0 < dep p.1.1 z.cell} := by
    have e : {p : CbB d J × ExB d J | ∀ z ∈ p.2.2.2.2, ¬ 0 < dep p.1.1 z.cell} = {p | ∀ c : RC d J, p.2.2.2.2 ∈ {G : Finset (MkB d J) | ∃ z ∈ G, z.cell = c} → ¬ 0 < dep p.1.1 c} := by
      ext p; exact ⟨fun h c ⟨z, hz, e⟩ => e ▸ h z hz, fun h z hz => h _ ⟨z, hz, rfl⟩⟩
    rw [e]
    exact mall fun c => mim ((e_G.comp measurable_snd) (show MeasurableSet {G : Finset (MkB d J) | ∃ z ∈ G, z.cell = c} from trivial)) (mnot (dep_f q c))
  have : {p : CbB d J × ExB d J | Rok p.1.1 p.2} = {p | ((Can J p.2.2.2.1 ∧ ∀ a ∈ acs p.2.2.2.1, ¬ inA p.1.1 J a) ∧ (∀ x, seam p.1.1 J x → p.2.2.2.1.1.2.1 x = .e) ∧ ∀ x, ¬ inS p.1.1 x → p.2.1 x = .e ∧ p.2.2.1 x = .e) ∧ ∀ z ∈ p.2.2.2.2, ¬ 0 < dep p.1.1 z.cell} := by
    ext p; exact ⟨fun h => ⟨⟨⟨h.can, Rok.out h⟩, h.sm, h.w0⟩, h.mks⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩⟩
  rw [this]
  exact mand (mand (mand a1 a2) (mand a3 a4)) a5
/-- **the kernels are jointly measurable** -/
theorem kerJ : KerJ := fun P hor g _ _ d J _ _ => by
  classical
  show @Measurable (CbB d J × Finset (MkB d J) × ExB d J) (Measure (HB d J)) (@Prod.instMeasurableSpace _ _ _ (@Prod.instMeasurableSpace _ _ (mGB d J) _)) _ fun p => kerC P g p.1.1 p.2.1 p.2.2
  letI mm : MeasurableSpace (CbB d J × Finset (MkB d J) × ExB d J) := @Prod.instMeasurableSpace _ _ _ (@Prod.instMeasurableSpace _ _ (mGB d J) _)
  have p1 : Measurable fun p : CbB d J × Finset (MkB d J) × ExB d J => p.1 := @measurable_fst _ _ _ (@Prod.instMeasurableSpace _ _ (mGB d J) _)
  have p2 : @Measurable _ _ mm (@Prod.instMeasurableSpace _ _ (mGB d J) _) fun p : CbB d J × Finset (MkB d J) × ExB d J => p.2 := @measurable_snd _ _ _ (@Prod.instMeasurableSpace _ _ (mGB d J) _)
  have pG : Measurable fun p : CbB d J × Finset (MkB d J) × ExB d J => Gh p.2.1 := Gh_m.comp ((@measurable_fst _ _ (mGB d J) _).comp p2)
  have pe : Measurable fun p : CbB d J × Finset (MkB d J) × ExB d J => p.2.2 := (@measurable_snd _ _ (mGB d J) _).comp p2
  have pp : Measurable fun p : CbB d J × Finset (MkB d J) × ExB d J => ((p.1, Gh p.2.1, p.2.2) : Pr d J) := p1.prodMk (pG.prodMk pe)
  have key : ∀ {H : Hs d → ℝ≥0∞}, Measurable H → Measurable fun p : CbB d J × Finset (MkB d J) × ExB d J => ∫⁻ ω : HB d J, H ω.1 ∂kerC P g p.1.1 p.2.1 p.2.2 := fun {H} hH => by
    simp only [ker_all P g _ _ _ hH]
    refine Measurable.ite ((p1.prodMk pe) Rok_m) (Measurable.ennreal_tsum fun c => ?_) measurable_const
    have k : Measurable fun p : Pr d J => ∫⁻ t : Fin c.1 → ℝ, Kg P g H p c t := (Kg_m P g hH c).lintegral_prod_right'
    exact k.comp pp
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have ms := FH.PD.val_emb.measurableSet_image.2 hs
  refine mcg (key (H := (Subtype.val '' s).indicator 1) (measurable_one.indicator ms)) fun p => ?_
  rw [← lintegral_indicator_one hs]
  refine lintegral_congr fun ω => ?_
  by_cases h : ω ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_image_of_mem _ h)]; rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by rintro ⟨a, h1, h2⟩; exact h (Subtype.val_injective h2 ▸ h1))]
end FH.SY
#print axioms FH.SY.kerJ
