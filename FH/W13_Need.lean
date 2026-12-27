/-
FH.W13_Need. The integrability and measurability requests of groups B and C of H.13, in their own forms: C86Q.EffInt,
C86Q.Measured, the fields int, intw, meas of Q84.Need.Request. The bound B of the cut family does not depend on the
number of bins. H7, Exact, Local3, Local4 are NOT treated here.
-/
import FH.W13_EffInt
import FH.Q84_NeedA
import FH.C86Q_NeedA
import FH.C86Q_Path
import FH.C86Q_Windows
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T T' E : Type} [Fintype T] [Fintype T'] [Fintype E]

theorem disj_sum {m : ℕ} {I : Fin m → Set ℝ} (hI : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (s : ℝ) (f : E → ℂ) {B : ℝ}
    (h0 : 0 ≤ B) (h : ∑ e, ‖f e‖ ≤ B) :
    ∑ e : Fin m × E, ‖(if s ∈ I e.1 then f e.2 else 0 : ℂ)‖ ≤ B := by
  rw [Fintype.sum_prod_type]
  by_cases q : ∃ k, s ∈ I k
  · obtain ⟨k,hk⟩ := q
    rw [Finset.sum_eq_single k]
    · simpa only [hk, if_true] using h
    · intro l _ hl
      have : s ∉ I l := fun hs => Set.disjoint_left.1 (hI l k hl) hs hk
      simp [this]
    · exact fun h => absurd (Finset.mem_univ k) h
  · have : ∀ k, s ∉ I k := fun k hk => q ⟨k,hk⟩
    simpa [this] using h0

/-- cutting the event slopes into disjoint bins costs nothing; point samples cost their number -/
theorem cut_probes {r : Readout J T'} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) {m : ℕ} {I : Fin m → Set ℝ} (hm : ∀ k, MeasurableSet (I k))
    (hI : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) :
    Interface.Probes b ε hor d J (Readout.sample u hu) (FH.Q84.Need.cutO d ρ I) (FH.Q84.Need.cutV b ε hor d τ I)
      (max B (Fintype.card T)) where
  one := hp.one.trans (le_max_left _ _)
  read k S a _ _ := by
    have h : ∀ t : T, ‖(Readout.sample u hu).read t (S.indicator fun _ => a)‖ ≤ |a| := by
      intro t
      change ‖((S.indicator (fun _ => a) (u t) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs, Set.indicator_apply]
      split_ifs <;> simp
    refine (Finset.sum_le_card_nsmul _ _ _ fun t _ => h t).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  readm f hf _ t := by
    change Measurable fun ω => ((f ω (u t) : ℝ) : ℂ)
    exact Complex.measurable_ofReal.comp (hf.comp (measurable_id.prodMk measurable_const))
  ord s a := (disj_sum hI s (ρ s a) (zero_le_one.trans hp.one) (hp.ord s a)).trans (le_max_left _ _)
  ordm a e := Measurable.ite (hm e.1) (hp.ordm a e.2) measurable_const
  vert s v := (disj_sum hI s (τ s v) (mul_nonneg (zero_le_one.trans hp.one) (by positivity)) (hp.vert s v)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  vertm v e := Measurable.ite (hm e.1) (hp.vertm v e.2) measurable_const

/-- the same without bins -/
theorem sample_probes {r : Readout J T'} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) :
    Interface.Probes b ε hor d J (Readout.sample u hu) ρ τ (max B (Fintype.card T)) where
  one := hp.one.trans (le_max_left _ _)
  read k S a _ _ := by
    have h : ∀ t : T, ‖(Readout.sample u hu).read t (S.indicator fun _ => a)‖ ≤ |a| := by
      intro t
      change ‖((S.indicator (fun _ => a) (u t) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs, Set.indicator_apply]
      split_ifs <;> simp
    refine (Finset.sum_le_card_nsmul _ _ _ fun t _ => h t).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  readm f hf _ t := by
    change Measurable fun ω => ((f ω (u t) : ℝ) : ℂ)
    exact Complex.measurable_ofReal.comp (hf.comp (measurable_id.prodMk measurable_const))
  ord s a := (hp.ord s a).trans (le_max_left _ _)
  ordm := hp.ordm
  vert s v := (hp.vert s v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  vertm := hp.vertm

section torus
variable {c : Cst} {A R₀ : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {h : ℕ → ℝ} {N : ℕ}

theorem effI_exp (h : IntJ (muB P J 0 ∅) fun γ => Interface.wholeJ d J r ρ γ *
      FH.C86Z.expJ ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅)) :
    FH.V84Z.EffInt b ε P hor d J c R₀ r ρ τ N := by
  unfold FH.V84Z.EffInt FH.V84Z.WJ
  have e : ∀ γ, FH.C86Z.expJ (FH.V84Z.bareJ d J r ρ γ + (Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) =
      Interface.wholeJ d J r ρ γ * FH.C86Z.expJ ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) := by
    intro γ
    rw [FH.V84Z.whole_exp, ← FH.C86Z.expJ_add]
  simp only [e]
  exact h

/-- the scalar potential is measurable -/
theorem scal_meas (o : Output b ε P hor d J c A R₀ r ρ τ h N) :
    Measurable fun γ : HB d J => ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re := by
  have m := (pot_meas o).zeroProbe
  have e : (fun γ : HB d J => Jet.zeroProbe ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅)) =
      fun γ => (Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ := by
    funext γ
    unfold PotJ.on
    rw [FH.C86Z.zero_sumJ]
    unfold Pot.on
    refine tsum_congr fun a => ?_
    unfold PotJ.read
    split
    · exact map_zero _
    · exact (C86Z.Physical.torus_proj b ε P hor d J c.κ r ρ τ c R₀ N).1 a γ ∅
  rw [e] at m
  exact Complex.measurable_re.comp m
end torus

/-- **The analytic requests of groups B and C of H.13.** One threshold, for all volumes, stages, probe families with norm B,
numbers of bins and sampling times (at most n of them). -/
theorem requests {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (n : ℕ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N →
      ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ B → Fintype.card T ≤ n →
      FH.V84Z.EffInt b ε P hor d J c R₀ r ρ τ N ∧ FH.C86Q.Measured b ε hor d P J c R₀ N r ρ τ ∧
      (Measurable fun γ : HB d J => ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re) ∧
      ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), FH.V84Z.EffInt b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N ∧
        ∀ (m : ℕ) (I : Fin m → Set ℝ), FH.Q84.Need.Bins J m I →
          FH.V84Z.EffInt b ε P hor d J c R₀ (Readout.sample u hu) (FH.Q84.Need.cutO d ρ I) (FH.Q84.Need.cutV b ε hor d τ I) N := by
  obtain ⟨R₁,h1,H⟩ := stages hD c hc A B hA
  obtain ⟨R₂,h2,H'⟩ := stages hD c hc A (max B n) hA
  refine ⟨max R₁ R₂,h1.trans (le_max_left _ _),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he T E _ _ r ρ τ hp hn
  obtain ⟨h,_,o⟩ := H R₀ ((le_max_left _ _).trans hR)
  obtain ⟨h',_,o'⟩ := H' R₀ ((le_max_right _ _).trans hR)
  have q := o ε b P hor d J e0 hσ hd h4 T E r ρ τ hp N hN he
  have up : ∀ {T E : Type} [Fintype T] [Fintype E] {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
      {B₁ B₂ : ℝ}, B₁ ≤ B₂ → Interface.Probes b ε hor d J r ρ τ B₁ → Interface.Probes b ε hor d J r ρ τ B₂ := by
    intro T E _ _ r ρ τ B₁ B₂ hB q
    exact ⟨q.one.trans hB,fun k I a h1 h2 => (q.read k I a h1 h2).trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _)),
      q.readm,fun s a => (q.ord s a).trans hB,q.ordm,
      fun s v => (q.vert s v).trans (mul_le_mul_of_nonneg_right hB (by positivity)),q.vertm⟩
  have hB : max B (Fintype.card T) ≤ max B n := max_le_max le_rfl (Nat.cast_le.2 hn)
  refine ⟨effI_exp (eff_int ⟨_,hp⟩ hτ q),measured q,scal_meas q,fun u hu => ⟨?_,fun m I hI => ?_⟩⟩
  · have p := up hB (sample_probes hp u hu)
    exact effI_exp (eff_int ⟨_,p⟩ hτ (o' ε b P hor d J e0 hσ hd h4 T E _ ρ τ p N hN he))
  · have p := up hB (cut_probes hp hI.meas hI.disj u hu)
    exact effI_exp (eff_int ⟨_,p⟩ hτ (o' ε b P hor d J e0 hσ hd h4 T (Fin m × E) _ _ _ p N hN he))

/-- **The analytic requests of group B of H.13 (modules C86*)**, in its names: all normalized families (norm 8) at one point. -/
theorem lane_b {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N →
      FH.C86Q.AllMoments b ε P hor d J c R₀ N ∧ FH.C86Q.AllMeasured b ε P hor d J c R₀ N ∧
      ∀ (q : FH.C86Q.Couplings b ε hor d) (h₂ : 2 ≤ d) (E : Type) [Fintype E] (F : FH.C86Q.Wins d E) (k : ℕ),
        Interface.Probes b ε hor d J (FH.C86Q.noRead J) (F.O q h₂ k) (F.V q h₂ k) 8 →
        FH.C86Q.EffInt b ε hor d q h₂ P J c R₀ N F k := by
  obtain ⟨R₁,h1,H⟩ := stages hD c hc A 8 hA
  refine ⟨R₁,h1,?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he
  obtain ⟨h,_,o⟩ := H R₀ hR
  have q := fun (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) ρ τ hp => o ε b P hor d J e0 hσ hd h4 T E r ρ τ hp N hN he
  exact ⟨fun r ρ τ hp => (q _ _ r ρ τ hp).moments,fun r ρ τ hp => measured (q _ _ r ρ τ hp),
    fun q' h₂ E _ F k hp => eff_int ⟨_,hp⟩ hτ (q _ _ _ _ _ hp)⟩

#print axioms requests
#print axioms lane_b
end FH.W13.Phys
