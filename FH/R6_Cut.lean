/-
FH.R6_Cut: **`cutC : FH.BR.CutR (pmC d J P hor) g`** for `g ≥ 0`: (C1) with all its clauses, for the path model `pmC`: the density splits (`splitC`), glued histories have the record they were glued to (`glueC`), the cutting formula for complex integrable `F` with one exterior measure for all inner lists (`C1_C`), the exterior density is a function of the record.
No condition on the position of the cube: faces at the seam and cubes around it are included. No axioms, no `sorry`.
-/
import FH.R6_C1
import FH.R6_Dis
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FH.PD (val_emb)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J] {P : Params} {hor : Bool} {g : ℝ}
lemma cb_len (Q : CbB d J) : Q.1.len < J := by
  obtain ⟨Q, hcu, s1, hsd, hsJ, hL⟩ := Q
  have := hcu.2.2.2; dsimp only; linarith
theorem dgC (hg : 0 ≤ g) (Q : CbB d J) {Gi Go : Finset (MkB d J)} (hi : ∀ z ∈ Gi, 0 < dep Q.1 z.cell) (ho : ∀ z ∈ Go, z.cell ∉ cls' (d := d) (J := J) Q.1) :
    Dg (muB P J g (open Classical in Gi ∪ Go)) (rhoC P g Q.1 Go) (kerC P g Q.1 Gi) := by
  classical
  have ext : ∀ H : HB d J → ℝ≥0∞, Measurable H → ∃ H' : Hs d → ℝ≥0∞, Measurable H' ∧ ∀ ω : HB d J, H' ω.1 = H ω := fun H hH =>
    ⟨Function.extend Subtype.val H 0, val_emb.measurable_extend hH measurable_const, fun ω => Subtype.val_injective.extend_apply H 0 ω⟩
  constructor
  · intro H hH; obtain ⟨H', m, e⟩ := ext H hH
    simp only [← e]; exact kl_meas P g Q.1 Gi m
  · intro H hH; obtain ⟨H', m, e⟩ := ext H hH
    simp only [← e]; exact C1_lint hg (cb_len Q) hi ho m
/-- exterior records are realized -/
theorem rho_real (Q : CbB d J) {Go : Finset (MkB d J)} (ho : ∀ z ∈ Go, z.cell ∉ cls' (d := d) (J := J) Q.1) : ∀ᵐ e ∂rhoC P g Q.1 Go, ∃ ω : HB d J, extC Q.1 ω.1 Go = e := by
  classical
  have Gf : (Go.filter fun z => ¬ 0 < dep Q.1 z.cell) = Go := Finset.filter_true_of_mem fun z hz q => ho z hz (dep_cls q)
  -- records with the marks `Go`
  have mS : MeasurableSet {e : ExB d J | e.2.2.2 = Go} := e_G (show MeasurableSet {G : Finset (MkB d J) | G = Go} from trivial)
  unfold rhoC
  rw [ae_withDensity_iff (Xd_meas P g Q.1)]
  have a : ∀ᵐ e ∂(Measure.sum fun c : KT d × Ls d × (KT d × KT d) => ((volume : Measure (Fin c.2.1.1 → ℝ)).restrict (HX.Sh.Sx 0 J c.2.1.1)).map (Er Go c.2.2 c.1 c.2.1.2)), e.2.2.2 = Go := by
    rw [Measure.ae_sum_iff]
    exact fun c => (ae_map_iff (Er_meas Go _ _ _).aemeasurable mS).2 (ae_of_all _ fun t => rfl)
  filter_upwards [a] with e he hX
  have hA : Aok Q.1 J e := by by_contra q; exact hX (if_neg q)
  exact ⟨⟨star Q.1 e, star_can (cb_len Q) hA.1⟩, star_ext (cb_len Q) hA (Gf.trans he.symm)⟩
/-- the conditions of the kernel hold almost everywhere -/
theorem ker_ae (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) {p : Hs d → Prop} (mp : MeasurableSet {ω | p ω}) (h : Rok Q e → ∀ (c : Lin Q J d) (t : Fin c.1.1 → ℝ), (∀ i, inT Q J (t i)) → Can J (glu Q G e c t) → Kin Q J e.1 e.2.1 (glu Q G e c t) → p (glu Q G e c t)) :
    ∀ᵐ ω : HB d J ∂kerC P g Q G e, p ω.1 := by
  classical
  have mN : MeasurableSet {ω : Hs d | ¬ p ω} := mp.compl
  have k := ker_lint P g Q G e (H := {ω : Hs d | ¬ p ω}.indicator 1) (measurable_one.indicator mN)
  have z : (if Rok Q e then ∑' c : Lin Q J d, ∫⁻ t in Ti Q J c.1.1, Kf P g Q ({ω : Hs d | ¬ p ω}.indicator 1) e (glu Q G e c t) else 0) = 0 := by
    split_ifs with hR
    · refine ENNReal.tsum_eq_zero.2 fun c => ?_
      rw [setLIntegral_congr_fun (g := fun _ => 0) (Ti_meas Q _) fun t ht => ?_]
      · simp
      · show Kf P g Q _ e _ = 0
        unfold Kf; split_ifs with q
        · rw [Set.indicator_of_notMem (not_not.2 (h hR c t ht.2 q.1 q.2)), mul_zero]
        · rfl
    · rfl
  rw [z] at k
  have mH : Measurable fun ω : HB d J => ({ω : Hs d | ¬ p ω}.indicator 1 ω.1 : ℝ≥0∞) := (measurable_one.indicator mN).comp measurable_subtype_coe
  filter_upwards [(lintegral_eq_zero_iff mH).1 k] with ω hω
  by_contra q
  have : ({ω : Hs d | ¬ p ω}.indicator 1 ω.1 : ℝ≥0∞) = 1 := Set.indicator_of_mem q _
  exact one_ne_zero (this.symm.trans hω)
instance : MeasurableSingletonClass (Hs d) := ⟨fun ω => hs_set fun c => by
  obtain ⟨c', t'⟩ := ω
  by_cases h : c = c'
  · subst h
    have : {t : Fin c.1 → ℝ | (⟨c, t⟩ : Hs d) ∈ ({⟨c, t'⟩} : Set (Hs d))} = {t'} := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun q => eq_of_heq (Sigma.mk.inj_iff.1 q).2, fun q => by rw [q]⟩
    rw [this]; exact measurableSet_singleton _
  · have : {t : Fin c.1 → ℝ | (⟨c, t⟩ : Hs d) ∈ ({⟨c', t'⟩} : Set (Hs d))} = ∅ := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun q => h (congrArg Sigma.fst q)
    rw [this]; exact MeasurableSet.empty⟩
instance : MeasurableSingletonClass (Finset (MkB d J)) := ⟨fun _ => trivial⟩
/-- **glued histories have the record they were glued to** -/
theorem glueC (Q : CbB d J) (Gi Go : Finset (MkB d J)) (e : ExB d J) (hi : ∀ z ∈ Gi, 0 < dep Q.1 z.cell) :
    ∀ᵐ ω : HB d J ∂kerC P g Q.1 Gi e, ∀ ω' : HB d J, extC Q.1 ω'.1 Go = e → extC Q.1 ω.1 (open Classical in Gi ∪ Go) = e := by
  classical
  by_cases h : ∃ ω' : HB d J, extC Q.1 ω'.1 Go = e
  swap
  · exact ae_of_all _ fun ω ω' h' => absurd ⟨ω', h'⟩ h
  obtain ⟨ω', h'⟩ := h
  have hG : ((Gi ∪ Go).filter fun z => ¬ 0 < dep Q.1 z.cell) = e.2.2.2 := by
    rw [Finset.filter_union, Finset.filter_false_of_mem (s := Gi) fun z hz => not_not.2 (hi z hz), Finset.empty_union, ← h']; rfl
  have k := ker_ae (P := P) (g := g) Q.1 Gi e (p := fun ω => extC Q.1 ω (Gi ∪ Go) = e) (extC_meas Q.1 _ (measurableSet_singleton e)) fun hR c t ht hc hK => by
    refine ext_eq hc hR (fun a ha => ?_) (fun x hx => if_neg hx) hK.2.1 hG
    rw [(acs_glu Q.1 Gi e c t).mem_iff, List.mem_append, List.mem_append]
    constructor
    · rintro ((m | m) | m)
      · exact m
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 m
        exact absurd ⟨ht i, c.2.2 i⟩ ha
      · obtain ⟨z, h1, h2⟩ := mem_unB.1 m
        exact absurd (mark_in h2 (hi z h1) fun x t h0 h1 h => dep_in Q.1 x t h0 h1 h) ha
    · exact fun m => .inl (.inl m)
  exact k.mono fun ω hω _ _ => hω
/-! ## the exterior density -/
theorem woC {Q : Box} (hl : Q.len < J) (y : C.Fld) {ω ω' : HB d J} {G G' : Finset (MkB d J)} (h : extC Q ω.1 G = extC Q ω'.1 G') : woT Q P hor J y ω.1 = woT Q P hor J y ω'.1 := by
  classical
  have s := ext_same h
  let q : ℝ × Ac d → Bool := fun a => decide (¬ inA Q J a)
  have fl : (acs ω.1).filter q = (acs ω'.1).filter q := srt_eq ((srt_pw ω.2).filter _) ((srt_pw ω'.2).filter _) fun a => by
    rw [List.mem_filter, List.mem_filter]
    exact ⟨fun m => ⟨(s.act a (of_decide_eq_true m.2)).1 m.1, m.2⟩, fun m => ⟨(s.act a (of_decide_eq_true m.2)).2 m.1, m.2⟩⟩
  have pr : ∀ ω : Hs d, (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then 1 else ta hor y (ω.1.2.2 i)) = (((acs ω).filter q).map fun a => ta hor y a.2).prod := fun ω => by
    have k : ∀ l : List (ℝ × Ac d), ((l.filter q).map fun a => ta hor y a.2).prod = (l.map fun a => if inA Q J a then 1 else ta hor y a.2).prod := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases m : inA Q J a
        · rw [List.filter_cons_of_neg (by simp [q, m]), ih, List.map_cons, List.prod_cons, if_pos m, one_mul]
        · rw [List.filter_cons_of_pos (by simp [q, m]), List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, if_neg m]
    rw [k]; unfold acs; rw [List.map_ofFn, List.prod_ofFn]; rfl
  unfold woT
  rw [pr, pr, fl, ocR_cg fun x t h0 h1 hS => (ext_vl hl ω.2 ω'.2 s h0.le ((Exp_iff Q hl x h0 h1).1 hS)).1]
/-! ## the clause -/
theorem C1_C (hg : 0 ≤ g) (Q : CbB d J) (Go : Finset (MkB d J)) (ho : ∀ z ∈ Go, z.cell ∉ cls' (d := d) (J := J) Q.1) : ∃ ρ : Measure (ExB d J), SFinite ρ ∧ (∀ᵐ e ∂ρ, ∃ ω : HB d J, extC Q.1 ω.1 Go = e) ∧
    ∀ Gi : Finset (MkB d J), (∀ z ∈ Gi, 0 < dep Q.1 z.cell) → ∀ F : HB d J → ℂ, Integrable F (muB P J g (open Classical in Gi ∪ Go)) →
      Integrable (fun e => ∫ ω, F ω ∂kerC P g Q.1 Gi e) ρ ∧ ∫ ω, F ω ∂muB P J g (open Classical in Gi ∪ Go) = ∫ e, ∫ ω, F ω ∂kerC P g Q.1 Gi e ∂ρ :=
  ⟨rhoC P g Q.1 Go, inferInstance, rho_real Q ho, fun Gi hi F hF => dis (dgC hg Q hi ho) hF⟩
/-- **Lemma C.1 for the path model** -/
theorem cutC (hg : 0 ≤ g) : FH.BR.CutR (pmC d J P hor) g where
  split := splitC P hor
  glue Q Gi Go e hi := glueC Q Gi Go e hi
  C1 Q Go ho := C1_C hg Q Go ho
  wo_ext Q y ω ω' G G' h := woC (cb_len Q) y h
end FH.R6
#print axioms FH.R6.dgC
#print axioms FH.R6.glueC
#print axioms FH.R6.cutC
