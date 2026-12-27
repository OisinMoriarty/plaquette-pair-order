/-
FH.W14_Stage. The relation `Tj` between functions of the probe strengths and jets passes through one stage (all five kinds of
new labels), hence through all stages (`stage_rel`).
-/
import FH.W14_Rel
import FH.Clip_NP_Spin_Book
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W14.Rel
open Classical FH FH.C FH.PB FH.R6 FH.C86Z FH.W13
open FH.R5 (TC TCl Ok5)
open FH.R6.CN (LCrS LokS StartS ThU)

variable {α : Type} [Fintype α] {x : Fin 4 → α} {r : ℝ} {σ : Fld → Fld}
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ} {j : ℕ} {U : Pot M} {F : Fam M 0} {L L' : Label M 0}

theorem RL.choose {p : Prop} [dp : Decidable p] {K : LabelJ α L} {K' : LabelJ α L'} (h : RL x r σ K) (h' : RL x r σ K') : RL x r σ (chooseJ p K K') := by
  cases dp with
  | isTrue _ => exact h
  | isFalse _ => exact h'

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀) (hk : OkC ok) (st : StartS mG ok agree c R₀ j U F)
  (h0 : 0 < r) (hσ : ∀ z ∈ Bl r, ‖σ z‖ < c.del R₀ (j + 1))
  {W : InnerJ α M} {P : PotJ α U} {H : FamJ α F} {K : LabelJ α L} (hW : RW x r σ W) (hP : RP x r σ P) (hH : RF x r σ H)

include hM hc th hk st h0 hσ hW hP hH in
theorem part_rel (c₀ : ℝ) (p : Particle F (2 ^ j)) : RL x r σ (particleJ W P H (c.Rj R₀ j) (2 ^ j) c₀ p) := by
  rcases p with a | a
  · exact hH a
  · exact ⟨fun _ => True, ae_of_all _ fun _ => trivial, fun θ _ s _ ω G => (V_rel hM hc th hk st h0 hσ hW hP hH a ω G).neg h0⟩

include st in
theorem part_prob (c₀ : ℝ) (R : ℝ) (p : Particle F (2 ^ j)) : IsProbabilityMeasure (p.asLabel U F R (2 ^ j) c₀).π₀ := by
  rcases p with a | a
  · exact (st.lab a).1.prob
  · show IsProbabilityMeasure (Measure.dirac ()); infer_instance

include hM hc th hk st h0 hσ hW hP hH in
theorem clus_rel (c₀ : ℝ) (d : CIx F (c.Rj R₀ j) (2 ^ j)) : RL x r σ (clusterJ W P H (c.Rj R₀ j) (2 ^ j) c₀ d) := by
  have k := fun i => part_rel hM hc th hk st h0 hσ hW hP hH c₀ (d.1.2 i)
  choose gd g1 g2 using k
  haveI := fun i => part_prob (U := U) st c₀ (c.Rj R₀ j) (d.1.2 i)
  refine ⟨fun θ => ∀ i, gd i (θ i), ?_, fun θ hθ s hs ω G => ?_⟩
  · exact ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => ((d.1.2 i).asLabel U F (c.Rj R₀ j) (2 ^ j) c₀).π₀) i).ae (g1 i)
  · exact (Tj.prod h0 Finset.univ fun i _ => g2 i (θ i) (hθ i) (fun k => s ⟨i, k⟩) (fun k => hs ⟨i, k⟩) ω G).smul h0 _

theorem fail_rel {δ : ℝ} (hL : Ok5 mG agree c.κ δ L) (h0 : 0 < r) (hK : RL x r σ K) (R : ℝ) (b : ℕ) : RL x r σ (failedJ R b K) := by
  obtain ⟨gd, g1, g2⟩ := hK
  exact ⟨Gd L gd, Gd_ae hL g1, fun θ hθ s hs ω G => (g2 θ.1 hθ.1 θ.2 hθ.2 ω G).mul h0 (Tj.const h0 _)⟩

include hM hc th hk st h0 hσ hW hP hH in
theorem true_rel {δ : ℝ} (hL : Ok5 mG agree c.κ δ L) (hK : RL x r σ K) (ε : ℝ) : RL x r σ (trueResJ W P H (c.Rj R₀ j) (2 ^ j) j ε K) := by
  obtain ⟨gd, g1, g2⟩ := hK
  haveI := hL.prob
  haveI := (CN.tr_ok hM hc th st L.anchor (M.nT 0 (c.Rj R₀ j))).1
  refine ⟨fun θ => gd θ.1, Measure.quasiMeasurePreserving_fst.ae g1, fun θ hθ s hs ω G => (g2 θ.1 hθ s hs ω G).mul h0 (Tj.sum h0 Finset.univ fun i _ => ?_)⟩
  refine ((Tj.const h0 _).mul h0 (res_rel hM hc th hk st h0 hσ hW hP hH (θ.2.2 i) ω G)).congr h0 fun z _ => rfl

include hM hc th hk st h0 hσ hW hP hH in
theorem dum_rel (hE : CN.El mG ok agree c R₀ j L) (hK : RL x r σ K) (c₀ ε : ℝ) : RL x r σ (dumResJ W P H (c.Rj R₀ j) (2 ^ j) j c₀ ε K) := by
  refine ⟨fun q => TCl L.anchor (c.Rj R₀ j) q, (CN.tr_ok hM hc th st L.anchor (M.nT 0 (c.Rj R₀ j))).2, fun q hq s hs ω G => ?_⟩
  show Tj x r (fun z => excl L (c.Rj R₀ j) ω G _) (excludeJ L (c.Rj R₀ j) G _)
  unfold excl excludeJ
  by_cases h : M.has (M.B L.anchor (4 * c.Rj R₀ j)) G
  · simp only [if_pos h]; exact Tj.zero h0
  · simp only [if_neg h]
    exact (Tj.sum h0 Finset.univ fun i _ => (trial_rel hM hc th hk st h0 hσ hW hP hK hE hq i ω G h).mul h0
      (res_rel hM hc th hk st h0 hσ hW hP hH (q.2 i) ω G)).neg h0

include hM hc th hk st h0 hσ hW hP hH in
theorem newFam_rel (c₀ ε : ℝ) : RF x r σ (newFamJ W P H (c.Rj R₀ j) (2 ^ j) j c₀ ε) := by
  rintro (d | a | ⟨k, a⟩)
  · exact clus_rel hM hc th hk st h0 hσ hW hP hH c₀ d
  · exact hH a.1
  · have o := (st.lab a.1).1
    exact RL.choose (fail_rel o h0 (hH a.1) _ _) (RL.choose (true_rel hM hc th hk st h0 hσ hW hP hH o (hH a.1) ε)
      (dum_rel hM hc th hk st h0 hσ hW hP hH (CN.El.of hM hc th st a.1 a.2) (hH a.1) c₀ ε))

/-- **all stages**, at one radius -/
theorem stage_rel {A : ℝ} {i : ℕ} {F₀ : Fam M 0} {H₀ : FamJ α F₀} (u : FH.RiskH.NP.Spin.Book mG Ki ok agree A c R₀ F₀ i)
    (h0 : 0 < r) (hσ : ∀ z ∈ Bl r, ‖σ z‖ < c.del R₀ (i + 1)) (hW : RW x r σ W) (hH : RF x r σ H₀) :
    ∀ k ≤ i + 1, RP x r σ (stageJ W c R₀ H₀ k).pot ∧ RF x r σ (stageJ W c R₀ H₀ k).fam
  | 0, _ => ⟨RP.zero, hH⟩
  | k + 1, hk => by
    obtain ⟨a, b⟩ := stage_rel u h0 hσ hW hH k (by omega)
    let cl := FH.RiskH.NP.Spin.lw c A
    have p := u.pre' k (by omega)
    have e : ∀ m, stage cl R₀ F₀ m = stage c R₀ F₀ m := fun m => stage_low _ _ _ _ _
    have st : StartS mG ok agree cl R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 := by
      rw [e] at p
      exact ⟨(mul_le_mul_of_nonneg_left (Rj_mon u.hc u.th.h1 (by omega)) (by norm_num)).trans u.per, u.lc k (by omega), p.lab, p.okm, p.pot, p.c17, p.B⟩
    have hσ' : ∀ z ∈ Bl r, ‖σ z‖ < cl.del R₀ (k + 1) := fun z hz => (hσ z hz).trans_le (del_mon u.hc u.th.h1 (by omega))
    have t : ThU cl c5 R₀ := ThU.ofTh u.th
    exact ⟨a.add (V_rel (u.md.lw A) u.low t u.ko st h0 hσ' hW a b), newFam_rel (u.md.lw A) u.low t u.ko st h0 hσ' hW a b _ _⟩

#print axioms stage_rel
end FH.W14.Rel
