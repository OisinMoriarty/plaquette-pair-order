/-
FH.W13L_Keep. One list on a retained set S of full measure, abstract model: `list_nm` with every pointwise clause asked
for the histories in S only, and the conclusion for the integral over all histories.
-/
import FH.W13L_Lists
import FH.RQ_Keep
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.R5 FH.R6 FH.PF FH.PB FH.HY
open FH.C86Z (IntJ intJ sumJ)
open FH.RiskH.NP.Part (keep lab agrees Cover)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {ok : Finset M.Cell → ML M → Prop} {S : Set M.Hist} {Ex : M.Ext → Prop}
  {Ki : (keep M S).Cb → (keep M S).Hist → ℕ}
  {agree : Finset (keep M S).Cell → (keep M S).Hist → (keep M S).Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

theorem tri_keep {κ δ : ℝ} {L : Label M 0} (h : Ok5 (M := keep M S) mG agree κ δ (lab S L)) (k : L.nF) :
    ∀ᵐ s ∂M.trLaw (L.x k) (L.r k) (M.nT 0 (L.r k)), TCl (L.x k) (L.r k) s :=
  (h.tri k).2.mono fun _ hs => (FH.RiskH.NP.Part.tr S).mp hs

theorem list_keep (v : Cover M 0 S Ex) (hM : Mod6 (keep M S) mG Ki ok 0 agree c C₅ R₀)
    (hk : OkC (M := M) ok) {E : (keep M S).Hist → ML M → ℂ} {Zb : ℝ≥0∞} {y : Fld} {r₀ r₁ Ct ct : ℝ}
    (hT : Maj (keep M S) ok 0 E Zb r₀ r₁ Ct ct)
    (mE : ∀ G, Measurable fun ω => ‖E ω G‖ₑ) (fin : ∀ G, IsFiniteMeasure ((keep M S).mu 0 G))
    {n : ℕ} {L : Fin n → Label M 0} {κ κ' c₀ : ℝ} (h0 : 0 ≤ r₀) (h1 : Ct ≤ κ') (h2 : c₀ ≤ ct)
    (hL : ∀ i, TL (M := keep M S) mG agree κ y r₀ r₁ (lab S (L i))) (hd : ∀ i j, i ≠ j → Disjoint (L i).S (L j).S)
    (H : ∀ i, M.Hist → ML M → (L i).Θ₀ → (L i).Smp → Jet α) (A : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hb : ∀ i, ∀ᵐ θ ∂(L i).π₀, ∀ s : (L i).Smp, (∀ k, TCl ((L i).x k) ((L i).r k) (s k)) → ∀ ω ∈ S, ∀ G,
      (H i ω G θ s).nm ≤ A i * Real.exp (-(κ' * M.kE ((L i).marks θ))) * (L i).ind ω G s)
    (ht : ∀ i k, ∀ᵐ s ∂M.trLaw ((L i).x k) ((L i).r k) (M.nT 0 ((L i).r k)), TCl ((L i).x k) ((L i).r k) s)
    (hl : ∀ i, ∀ ω ∈ S, ∀ G θ s, H i ω G θ s ≠ 0 → ok (L i).S ((L i).marks θ) ∧ FH.R6.CN.MSep M ((L i).marks θ) (L i).x (L i).r)
    (V : M.Hist → ML M → Jet α) (hV : ∀ G, (∃ X, ok X G) → ∀ᵐ ω ∂(keep M S).mu 0 G, er (V ω.1 G).nm ≤ ‖E ω G‖ₑ) :
    ∫⁻ θ, ∫⁻ ω, er (Jet.nm (V ω (Finset.univ.biUnion fun i => (L i).marks (θ i).1) *
        ∏ i, H i ω (Finset.univ.biUnion fun i => (L i).marks (θ i).1) (θ i).1 (θ i).2))
        ∂M.mu 0 (Finset.univ.biUnion fun i => (L i).marks (θ i).1) ∂(Measure.pi fun i => (L i).π) ≤
      Zb * ∏ i, er (A i * Real.exp (-(c₀ * (L i).fsum))) := by
  have key := list_nm (M := keep M S) hM (FH.RiskH.NP.Part.okc S hk) hT mE fin (L := fun i => lab S (L i)) h0 h1 h2 hL hd
    (fun i ω => H i ω.1) A hA (fun i => ?_) (fun i ω => hl i ω.1 ω.2) (fun ω => V ω.1) hV
  · refine le_trans (lintegral_mono fun θ => ?_) key
    exact (FH.RiskH.Part.lint_val v.ms (v.mu _) (fun ω => er (Jet.nm (V ω (Finset.univ.biUnion fun i => (L i).marks (θ i).1) *
        ∏ i, H i ω (Finset.univ.biUnion fun i => (L i).marks (θ i).1) (θ i).1 (θ i).2)))).symm.le
  · have p0 : IsProbabilityMeasure (L i).π₀ := (hL i).p0
    have pt : ∀ k, IsProbabilityMeasure (M.trLaw ((L i).x k) ((L i).r k) (M.nT 0 ((L i).r k))) := (hL i).tp
    have a1 : ∀ᵐ θ ∂(L i).π, ∀ s : (L i).Smp, (∀ k, TCl ((L i).x k) ((L i).r k) (s k)) → ∀ ω ∈ S, ∀ G,
        (H i ω G θ.1 s).nm ≤ A i * Real.exp (-(κ' * M.kE ((L i).marks θ.1))) * (L i).ind ω G s := by
      unfold Label.π; exact Measure.quasiMeasurePreserving_fst.ae (hb i)
    have a2 : ∀ᵐ θ ∂(L i).π, ∀ k, TCl ((L i).x k) ((L i).r k) (θ.2 k) := by
      unfold Label.π
      exact Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun k =>
        (Measure.quasiMeasurePreserving_eval (fun k => M.trLaw ((L i).x k) ((L i).r k) (M.nT 0 ((L i).r k))) k).ae (ht i k))
    exact (a1.and a2).mono fun θ h ω G => h.1 θ.2 h.2 ω.1 ω.2 G
#print axioms list_keep
end FH.W13.L
