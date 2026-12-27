/-
The one-label estimates of `W13_Stages` when the scalar stages are known on the retained
histories only (`Cover`). Conclusion: the bound of every correction and the moments
of every stage, for the original jets, at each retained history.
-/
import FH.RQ_Jets
import FH.Clip_NP_General_Input
import FH.W13_Stages
open MeasureTheory FH.C
set_option linter.unusedSectionVars false
noncomputable section
namespace RQ
open FH Classical FH.C86Z FH.W13 FH.RiskH.NP.Part FH.RiskH.Part
open FH.B86A (liftA)

section measure
variable {Ω : Type} [MeasurableSpace Ω] {T : Set Ω} {μ : Measure Ω}
theorem ae_val (hT : MeasurableSet T) {p : Ω → Prop} (h : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ ω : T ∂μ.comap Subtype.val, p ω.1 := by
  have e := MeasurableEmbedding.subtype_coe hT
  rw [← e.ae_map_iff,e.map_comap]
  exact ae_restrict_of_ae h

theorem int_iff (hT : MeasurableSet T) (h : ∀ᵐ ω ∂μ, ω ∈ T) (f : Ω → ℂ) :
    Integrable (fun ω : T => f ω.1) (μ.comap Subtype.val) ↔ Integrable f μ := by
  have e := MeasurableEmbedding.subtype_coe hT
  have k : Integrable f ((μ.comap (Subtype.val : T → Ω)).map Subtype.val) ↔ _ := e.integrable_map_iff
  rw [e.map_comap,Subtype.range_coe,Measure.restrict_eq_self_of_ae_mem h] at k
  exact k.symm
end measure

variable {M : PM} {α : Type} [Fintype α] {S : Set M.Hist} {U : Pot M} {F : Fam M 0} {L : Label M 0}
  {E : M.Ext → Prop} {W : InnerJ α M} {P : PotJ α U} {K : LabelJ α L} {H : FamJ α F}
  {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop}

theorem weights (h : Cover M 0 S E) {C r : ℝ} (w : Weights C r Ki ok W) :
    Weights (M := keep M S) C r (moves M S Ki) ok (resW S W) := by
  intro b Q t e ha hp hr G hG hi
  obtain ⟨ω,G',he⟩ := hr
  exact ae_val h.ms (w b Q ⟨t.s1,t.s2,t.sub,t.deep⟩ e ha hp ⟨ω.1,G',he⟩ G hG hi)

theorem in_reg (w : InReg agree W) : InReg (M := keep M S) (agrees M S agree) (resW S W) :=
  ⟨fun u => (w.meas u).comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)),
    fun Q X ω ω' => w.reads Q X ω.1 ω'.1⟩

theorem lab_reg (l : LabReg mG agree K) : LabReg (M := keep M S) mG (agrees M S agree) (resL S K) := by
  obtain ⟨gd,h1,⟨f,hf,h2⟩,h3⟩ := l
  refine ⟨gd,h1,⟨fun p => f ((p.1.1.1,p.1.2),p.2),?_,?_⟩,?_⟩
  · intro u
    exact (hf u).comp (((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  · intro θ hθ s hs ω G
    exact h2 θ hθ s (fun i => (tr S).mp (hs i)) ω.1 G
  · intro θ hθ s hs p q hpq
    exact h3 θ hθ s (fun i => (tr S).mp (hs i)) (p.1.1,p.2) (q.1.1,q.2) hpq

theorem start {κ B : ℝ} (s : Start mG ok agree κ B H) :
    Start (M := keep M S) mG ok (agrees M S agree) κ B (resF S H) :=
  ⟨fun a ω => s.proj a ω.1,fun a => lab_reg (s.reg a),fun a ω => s.legal a ω.1,
    fun a => ⟨(s.bound a).1,(s.bound a).2.mono fun θ hθ t ht ω G =>
      hθ t (fun i => (tr S).mp (ht i)) ω.1 G⟩⟩

/-- `TrialMoments` at the retained histories -/
structure TrialT (S : Set M.Hist) (W : InnerJ α M) (P : PotJ α U) (K : LabelJ α L) (R : ℝ) : Prop where
  lists : ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), FH.R5.TCl L.anchor R q →
    ∀ i, ∀ ω ∈ S, ∀ G, ¬ M.has (M.B L.anchor (4 * R)) G →
    M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) → C86Z.Moments W P K q i (M.ext (q.2 i) ω G)
  trials : ∀ ω ∈ S, ∀ G, ¬ M.has (M.B L.anchor (4 * R)) G →
    IntJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P K ω G)

theorem moments (h : Cover M 0 S E) {n : ℕ} {q : Tr M n} {i : Fin n} {e : M.Ext} (he : E e)
    (m : C86Z.Moments (resW S W) (resP S P) (resL S K) q i e) : C86Z.Moments W P K q i e := by
  refine ⟨fun u => ?_,m.inner.mono fun θ hθ u => ?_,?_⟩
  · exact (int_iff h.ms (h.ker_ae he _ _) fun ω => insideJ W P (q.2 i) ∅ ω u).mp (m.den u)
  · exact (int_iff h.ms (h.ker_ae he _ _) fun ω => markedJ W P K q i θ ω u).mp (hθ u)
  · have k : innerNumJ (resW S W) (resP S P) (resL S K) q i e = innerNumJ W P K q i e :=
      funext fun θ => inner h W P K q i e he θ
    exact k ▸ m.outer

theorem trial_moments (h : Cover M 0 S E) {R : ℝ}
    (m : TrialMoments (resW S W) (resP S P) (resL S K) R) : TrialT S W P K R := by
  refine ⟨m.lists.mono fun q hq t i ω hω G hG ha => ?_,fun ω hω G hG => ?_⟩
  · exact moments h (h.take _ _ _ hω) (hq ((tr S).mpr t) i ⟨ω,hω⟩ G hG ha)
  · have k : triesJ (resW S W) (resP S P) (resL S K) (⟨ω,hω⟩ : S) G = triesJ W P K (n := M.nT 0 R) ω G :=
      funext fun q => Finset.sum_congr rfl fun i _ => trial h W P K q i ⟨ω,hω⟩ G
    exact k ▸ m.trials ⟨ω,hω⟩ G hG

variable {c : Cst} {C C₅ R₀ : ℝ} {D N : ℕ} {h : ℕ → ℝ}

/-- **all stages, at the retained histories** -/
theorem outputs (v : Cover M 0 S E)
    (s : Scalars (M := keep M S) mG (moves M S Ki) ok (agrees M S agree) c C₅ R₀ D h (fam S F) N) (hC : 1 ≤ C)
    (hB : absorb c (growth (C+8*c.Cv)) ≤ R₀) (hD : 67 ≤ D) (w0 : W.Proj 0) (wr : InReg agree W)
    (hw : ∀ j < N, Weights C (c.Rj R₀ j) Ki ok W) (h0 : Start mG ok agree c.κ (h 0) H) :
    ∀ j < N, ∀ a, Elig (2^j) ((stage c R₀ F j).2.lab a) →
      (∀ ω ∈ S, ∀ G, (correctionJ W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a) (c.Rj R₀ j) ω G).mass ≤
        c.Rj R₀ j^D * (liftA (h j) ((stage c R₀ F j).2.lab a)).book c.c₀) ∧
      TrialT S W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a) (c.Rj R₀ j) := by
  intro j hj
  have w0' : (resW S W).Proj 0 := fun Q ω => w0 Q ω.1
  have hw' := fun i hi => weights v (hw i hi)
  have o := (inv_all s hC hB hD w0' (in_reg wr) hw' (start h0) j hj.le).output s hC hB hD w0' (in_reg wr) hw' hj (start h0).proj
  have m := moments_all s hC hB hD w0' (in_reg wr) hw' (start h0) j hj
  let p : Pack α (keep M S) → Prop := fun x => ∀ a, Elig (2^j) (x.1.2.lab a) →
    (∀ ω G, (correctionJ (resW S W) x.2.pot (x.2.fam.lab a) (c.Rj R₀ j) ω G).mass ≤
      c.Rj R₀ j^D * (liftA (h j) (x.1.2.lab a)).book c.c₀) ∧
    TrialMoments (resW S W) x.2.pot (x.2.fam.lab a) (c.Rj R₀ j)
  have k : p ⟨stage c R₀ (fam S F) j,stageJ (resW S W) c R₀ (resF S H) j⟩ :=
    fun a ha => ⟨(o ⟨a,ha⟩).bound,m a ha⟩
  have k' : p (resS S ⟨stage c R₀ F j,stageJ W c R₀ H j⟩) := (stages v W H c R₀ j) ▸ k
  intro a ha
  obtain ⟨k1,k2⟩ := k' a ha
  refine ⟨fun ω hω G => ?_,trial_moments v k2⟩
  have e := correction v W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a) (c.Rj R₀ j) ⟨ω,hω⟩ G
  exact (congrArg Jet.mass e).symm.trans_le (k1 ⟨ω,hω⟩ G)
end RQ
#print axioms RQ.outputs
