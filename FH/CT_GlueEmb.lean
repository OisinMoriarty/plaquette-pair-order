/-
The glued history is a measurable embedding of the simplex of free times, for
every label. The corrected kernel is therefore a sum of images of densities
under embeddings, so that integrals of arbitrary functions are controlled.
-/
import FH.CT_Arb
import FH.R6_Loc
open MeasureTheory FH.C FH.PA FH.PB FH.R6
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
namespace Arb
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

lemma separated {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [h : MeasurableSpace.CountablySeparated β] {f : α → β} (hf : Measurable f)
    (hi : Function.Injective f) : MeasurableSpace.CountablySeparated α := by
  obtain ⟨S,hc,hm,hs⟩ := h.countably_separated.exists_countable_separating
  refine ⟨⟨(fun s => f ⁻¹' s) '' S,hc.image _,?_,?_⟩⟩
  · rintro _ ⟨s,h,rfl⟩; exact hf (hm s h)
  · intro x _ y _ e
    exact hi (hs _ trivial _ trivial fun s h => e _ ⟨s,h,rfl⟩)

def flatten (ω : Hs d) : ℕ × ℕ × (ℕ → ℝ) :=
  (ω.1.1,(exists_injective_nat (Nm d)).choose ω.1,fun i => if h : i < ω.1.1 then ω.2 ⟨i,h⟩ else 0)

lemma flatten_meas : Measurable (flatten (d:=d)) := by
  refine hs_meas fun c => ?_
  change Measurable fun t : Fin c.1 → ℝ =>
    ((c.1,(exists_injective_nat (Nm d)).choose c,fun i => if h : i < c.1 then t ⟨i,h⟩ else 0) : ℕ × ℕ × (ℕ → ℝ))
  refine Measurable.prodMk measurable_const (Measurable.prodMk measurable_const ?_)
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i < c.1
  · simp only [h,dif_pos]; exact measurable_pi_apply _
  · simp only [h,dif_neg,not_false_iff]; exact measurable_const

lemma flatten_inj : Function.Injective (flatten (d:=d)) := by
  rintro ⟨c,t⟩ ⟨c',t'⟩ h
  have e : c = c' := (exists_injective_nat (Nm d)).choose_spec (congrArg (fun p => p.2.1) h)
  subst e
  refine congrArg (Sigma.mk c) (funext fun i => ?_)
  have := congrFun (congrArg (fun p => p.2.2) h) i.1
  simpa [flatten,i.2] using this

instance : MeasurableSpace.CountablySeparated (Hs d) := separated flatten_meas flatten_inj

variable {Q : Box} {G : Finset (MkB d J)} {e : ExB d J} {c : Lin Q J d}

lemma glue_inj {t s : Fin c.1.1 → ℝ} (ht : StrictMono t) (hs : StrictMono s)
    (h : glu Q G e c t = glu Q G e c s) : t = s := by
  have p := (acs_glu Q G e c t).symm.trans ((List.Perm.of_eq (congrArg acs h)).trans (acs_glu Q G e c s))
  have q := ((List.perm_append_right_iff _).1 p)
  have r := ((List.perm_append_left_iff _).1 q).map Prod.fst
  rw [List.map_ofFn,List.map_ofFn] at r
  have k : ∀ u : Fin c.1.1 → ℝ, StrictMono u → (List.ofFn (Prod.fst ∘ fun i => (u i,(Sum.inl (c.1.2.2 i) : Ac d)))).Pairwise (· < ·) :=
    fun u hu => List.pairwise_ofFn.2 fun i j l => hu l
  exact List.ofFn_injective (List.eq_of_perm_of_sorted r (k t ht) (k s hs))

lemma emb (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) (c : Lin Q J d) :
    MeasurableEmbedding fun t : Ti Q J c.1.1 => glu Q G e c t.1 := by
  haveI : StandardBorelSpace (Ti Q J c.1.1) := (Ti_meas Q c.1.1).standardBorel
  refine Measurable.measurableEmbedding
    (((glu_meas Q G c).comp (measurable_const.prodMk measurable_id)).comp measurable_subtype_coe) ?_
  intro t s h
  exact Subtype.ext (glue_inj t.2.1.2 s.2.1.2 h)

/-- density of one label in the free times -/
def den (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) (c : Lin Q J d) :
    Measure (Ti Q J c.1.1) :=
  (volume.comap Subtype.val).withDensity fun t => Kf P g Q 1 e (glu Q G e c t.1)

lemma kf_split (P : Params) (g : ℝ) (H : Hs d → ℝ≥0∞) (ω : Hs d) :
    Kf P g Q H e ω = Kf P g Q 1 e ω * H ω := by
  unfold Kf; split_ifs <;> simp

lemma kf_meas (P : Params) (g : ℝ) (c : Lin Q J d) :
    Measurable fun t : Ti Q J c.1.1 => Kf P g Q 1 e (glu Q G e c t.1) :=
  ((Kf_meas P g Q measurable_one).comp (measurable_const.prodMk
    ((glu_meas Q G c).comp (measurable_const.prodMk measurable_id)))).comp measurable_subtype_coe

theorem ker_sum (P : Params) (g : ℝ) (hR : Rok Q e) :
    (kerC P g Q G e).map Subtype.val =
      Measure.sum fun c => (den P g Q G e c).map fun t => glu Q G e c t.1 := by
  ext B hB
  have m : Measurable (B.indicator (1 : Hs d → ℝ≥0∞)) := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB,FH.PD.val_emb.lintegral_map]
  refine (ker_lint P g Q G e m).trans ?_
  rw [if_pos hR,Measure.sum_apply _ hB]
  refine tsum_congr fun c => ?_
  rw [← lintegral_indicator_one hB,(emb Q G e c).lintegral_map]
  unfold den
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ (kf_meas P g c)
    (m.comp (emb Q G e c).measurable)).symm
  refine Eq.trans ?_ (lintegral_subtype_comap (Ti_meas Q c.1.1) (fun t =>
    Kf P g Q 1 e (glu Q G e c t) * B.indicator 1 (glu Q G e c t))).symm
  exact lintegral_congr fun t => kf_split P g _ _

end Arb
#print axioms Arb.ker_sum
end FH.CT
