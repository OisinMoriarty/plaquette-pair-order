/-
Exactly the C.12 condition of the restricted model, with the original
integrals, prices and radius. The only additional hypothesis in C12On
compared with FH.CN.C12At is E e, a property of the exterior free clocks.
-/
import FH.Clip_NP_General_Keep
import FH.Plus_Residual
import FH.Proof_Zero
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Part
open FH.RiskH.Part
open FH.R5 FH.R6
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

open FH.R6.CN
open FH.CN (C12At)
open FH.RiskH.Bridge (C13At)
def C12On (M : PM) (E : M.Ext → Prop) (ok : Finset M.Cell → ML M → Prop) (g R : ℝ) (U : Pot M) (r₀ K Ccl ccl : ℝ) : Prop := ∀ Q e, E e → R ≤ M.side Q → M.side Q ≤ 2 * R → M.adm g Q e → M.plain Q e → ∀ (G : ML M) (n : ℕ) (x : Fin n → M.Pt) (r : Fin n → ℝ), ok (M.cells Q) G →
    (∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) → (∀ i, r₀ ≤ r i ∧ r i ≤ M.side Q / K) →
    (∀ i, ∀ z ∈ M.B (x i) (16 * r i), z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q z) →
    (∀ i j, i ≠ j → Disjoint (M.B (x i) (16 * r i)) (M.B (x j) (16 * r j))) → MSep M G x r →
    ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω G).re) * ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i)) ∂M.ker g Q G e ≤
      (∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e) * er (Real.exp (Ccl * M.kE G - ccl * ∑ i, r i ^ (3 / 2 : ℝ)))


variable {E : M.Ext → Prop} (h : Cover M g S E)
  {R r₀ K Ccl ccl Clow : ℝ} {U : Pot M}
include h

theorem Cover.c12 :
    C12At (keep M S) ok g R (pot S U) r₀ K Ccl ccl ↔ C12On M E ok g R U r₀ K Ccl ccl := by
  classical
  have flag (Q : M.Cb) (e : M.Ext) (he : E e) (G : ML M) (n : ℕ) (x : Fin n → M.Pt)
      (r : Fin n → ℝ) :=
    h.ker_lint he Q G fun ω => er (Real.exp (U.on (M.cells Q) 0 ω G).re) * ∏ i,
      ∫⁻ t, er (M.fail g t ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i))
  have noflag (Q : M.Cb) (e : M.Ext) (he : E e) :=
    h.ker_lint he Q ∅ fun ω => er (Real.exp (U.on (M.cells Q) 0 ω ∅).re)
  constructor
  · intro a Q e he lo hi ha hp G n x r h1 h2 h3 h4 h5 h6
    rw [← flag Q e he G n x r,← noflag Q e he]
    exact a Q e lo hi ha hp G n x r h1 h2 h3 h4 h5 h6
  · intro a Q e lo hi ha hp G n x r h1 h2 h3 h4 h5 h6
    by_cases he : E e
    · have b := a Q e he lo hi ha hp G n x r h1 h2 h3 h4 h5 h6
      rw [← flag Q e he G n x r, ← noflag Q e he] at b
      exact b
    · rw [h.ker_zero he Q G,lintegral_zero_measure]
      exact bot_le

theorem Cover.c13 (a : C13At g R Clow U) : C13At g R Clow (pot S U) := by
  intro Q e lo hi ha hp
  obtain ⟨hn,hb⟩ := a Q e lo hi ha hp
  refine ⟨hn,?_⟩
  rintro ⟨ω,G,rfl⟩
  have b := hb ⟨ω.1,G,rfl⟩
  rw [← h.ker_lint (e:=(keep M S).ext Q ω G) (h.take Q ω.1 G ω.2) Q ∅
    (fun w => er (Real.exp (U.on (M.cells Q) 0 w ∅).re))] at b
  exact b

theorem Cover.lc (a : C12On M E ok g R U r₀ K Ccl ccl) (b : C13At g R Clow U) :
    LCrS (keep M S) ok g R (pot S U) r₀ K Ccl ccl Clow :=
  ⟨h.c12.mpr a,h.c13 b⟩

end FH.RiskH.NP.Part
#print axioms FH.RiskH.NP.Part.Cover.c12
#print axioms FH.RiskH.NP.Part.Cover.lc
