/-
Exact role of the exterior condition. Almost surely gluing preserves AND
reflects free general position for every visible event subfamily, even with
an arbitrary prescribed list. A bad fixed exterior cannot be repaired by a
conditional almost-everywhere argument.
-/
import FH.General_Law
import FH.Proof_Joined
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.General
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

variable {P : Params} {g : ℝ} {e : ExB d J} {Q : Box} {G : Finset (MkB d J)}

theorem in_Il {t : ℝ} {a : EvT d} {c : Lin Q J d} {ts : Fin c.1.1 → ℝ}
    (h : (t,.inl a) ∈ Il G c ts) : ∃ i, ts i = t ∧ c.1.2.2 i = a := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ((List.mem_append.mp h).resolve_right no_unB)
  exact ⟨i,(Prod.mk.inj hi).1,Sum.inl.inj (Prod.mk.inj hi).2⟩

theorem glu_iff (see : ℝ → EvT d → Prop) (G : Finset (MkB d J))
    {c : Lin Q J d} {ts : Fin c.1.1 → ℝ}
    (hf : Bridge.Fresh e ts) (ht : Function.Injective ts) :
    Apart see (glu Q G e c ts) ↔ Apart see e.2.2.1 := by
  constructor
  · exact fun h t a b h1 h2 ha hb =>
      h t a b h1 h2 (mem_glu.mpr (Or.inl ha)) (mem_glu.mpr (Or.inl hb))
  · intro h t a b h1 h2 ha hb
    rcases mem_glu.mp ha with ha|ha <;> rcases mem_glu.mp hb with hb|hb
    · exact h t a b h1 h2 ha hb
    · obtain ⟨i,hit,_⟩ := in_Il hb
      exact (hf i _ ha hit).elim
    · obtain ⟨i,hit,_⟩ := in_Il ha
      exact (hf i _ hb hit).elim
    · obtain ⟨i,hit,rfl⟩ := in_Il ha
      obtain ⟨j,hjt,rfl⟩ := in_Il hb
      exact congrArg _ (ht (hit.trans hjt.symm))

theorem ker_ae_fresh (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) {p : Hs d → Prop}
    (mp : MeasurableSet {ω | p ω})
    (h : Rok Q e → ∀ (c : Lin Q J d) (t : Fin c.1.1 → ℝ),
      t ∈ Ti Q J c.1.1 → Bridge.Fresh e t → Can J (glu Q G e c t) →
      Kin Q J e.1 e.2.1 (glu Q G e c t) → p (glu Q G e c t)) :
    ∀ᵐ ω : HB d J ∂kerC P g Q G e, p ω.1 := by
  classical
  apply ae_from_lint mp
  rw [ker_lint P g Q G e (H:={ω : Hs d | ¬ p ω}.indicator 1)
    (measurable_one.indicator mp.compl)]
  split_ifs with hR
  · refine ENNReal.tsum_eq_zero.mpr fun c => ?_
    rw [← lintegral_zero (μ:=(volume : Measure (Fin c.1.1 → ℝ)).restrict (Ti Q J c.1.1))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (Ti_meas Q _), ae_restrict_of_ae (Bridge.fresh_ae e _)] with t ht hf
    show Kf P g Q _ e _ = 0
    unfold Kf
    split_ifs with q
    · rw [Set.indicator_of_notMem (not_not.mpr (h hR c t ht hf q.1 q.2)),mul_zero]
    · rfl
  · rfl

theorem ker_iff (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J)
    {see : ℝ → EvT d → Prop} (ms : ∀ a, MeasurableSet {t | see t a}) :
    ∀ᵐ ω ∂kerC P g Q G e, Apart see ω.1 ↔ Apart see e.2.2.1 :=
  ker_ae_fresh Q G e (miff (Apart.ms ms) (MeasurableSet.const _))
    fun _ _ _ ht hf _ _ => glu_iff see G hf ht.1.2.injective

theorem simple_iff (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) :
    ∀ᵐ ω ∂kerC P g Q G e, Simple ω.1 ↔ Simple e.2.2.1 :=
  ker_iff P g Q G e fun _ => MeasurableSet.const _

theorem on_iff (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J)
    (X : Finset (RC d J)) :
    ∀ᵐ ω ∂kerC P g Q G e, On X ω.1 ↔ On X e.2.2.1 :=
  ker_iff P g Q G e (Touch.ms X)

theorem ker_simple (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (he : Simple e.2.2.1) :
    ∀ᵐ ω ∂kerC P g Q G e, Simple ω.1 :=
  (simple_iff P g Q G e).mono fun _ h => h.mpr he

end FH.RiskH.General
#print axioms FH.RiskH.General.simple_iff
#print axioms FH.RiskH.General.on_iff
