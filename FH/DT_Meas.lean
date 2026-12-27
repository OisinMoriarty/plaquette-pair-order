/-
FH.DT_Meas. The torus integrand is measurable in every fixed list of
move times, including invalid labels. D.11 therefore follows directly
from Pfx on the relevant states and the empty-support normalization.
-/
import FH.DT_Pfx
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.P

theorem decode_tame (m : ℕ) {X : Type} [MeasurableSpace X] {L : X → List Timed} (h : TameA L) :
    TameA fun x => decode m (L x) := by
  have hh := h.shift 0 (unwrap m)
  simp only [add_zero] at hh
  exact hh

theorem tor_meas {Φp : State → ℕ → FHG.MPot} {S : State} {m : ℕ} {ε : ℝ}
    (h : FHG.PotOkM ε (Φp S m)) : KQ.MeasT (tor Φp S) m := by
  intro w n ev
  have ht : TameA fun ts : Fin n → ℝ => (tH w ts ev).timed m := by
    simp only [timed_ofFn]
    exact (TameA.ofFn fun i => (unitsT m (ev i),false)).chron
  exact PhiT_meas h m m (wp m w) (decode_tame m ht) []

variable {A : PriorPreds} {P₀ : Params} {c : DConst} {G14 : State → ℕ → Prop}
  {Ok : State → ℝ → Prop} {Φp : State → ℕ → FHG.MPot}

/-- **Lemma D.11 for the genuine torus potential**, after an optional fixed threshold. -/
theorem d11_tail (O : Site → Prop) (pf : KQ.Pfx P₀ c Ok Φp)
    (hOk : ∃ m₁ : ℕ, ∀ S D κ m a, Set10 A G14 P₀ c S D κ m a → m₁ ≤ m → Ok S D)
    (hsupp : ∀ S, SOk P₀ c S → ∀ h, S.Φ ∅ h = 0) :
    KQ.D_11O A G14 P₀ c O (tor Φp) := by
  refine d11_cp_local O (cut_pf_tail pf hOk hsupp) ?_
  obtain ⟨_,m₀,pr⟩ := pf
  obtain ⟨m₁,h1⟩ := hOk
  refine ⟨max m₀ m₁,fun S D κ m a hs hm => ?_⟩
  obtain ⟨p0,p1⟩ := max_le_iff.1 hm
  exact tor_meas (pr S D hs.ok.toStateOk (h1 S D κ m a hs p1) m p0 hs.dvd hs.le).1.toPotOkM

/-- **Lemma D.11** for all offsets, from the prefix input of D.16(i) and the empty-support convention. -/
theorem d11 (O : Site → Prop) (pf : KQ.Pfx P₀ c Ok Φp)
    (hOk : ∀ S D κ m a, Set10 A G14 P₀ c S D κ m a → Ok S D)
    (hsupp : ∀ S, SOk P₀ c S → ∀ h, S.Φ ∅ h = 0) :
    KQ.D_11O A G14 P₀ c O (tor Φp) :=
  d11_tail O pf ⟨0,fun S D κ m a hs _ => hOk S D κ m a hs⟩ hsupp

end FH.DT
#print axioms FH.DT.tor_meas
#print axioms FH.DT.d11
