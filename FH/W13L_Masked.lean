/-
FH.W13L_Masked. Pay the marked coefficient, preserving old flags and first-admission weights.
(Copy of FH.W13_Masked for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Allow
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (IntJ intJ)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ B : ℝ}
  {j : ℕ} {U : Pot M}
  {L : Label M 0} {Q : M.Cb} {e : M.Ext} {G : ML M} {ω : M.Hist}
  {r C : ℝ} {n : ℕ} {q : Tr M n} {i : Fin n}

open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ insideJ markedJ denJ innerNumJ numJ trialJ triesJ
  correctionJ newPotJ resJ earlier)
open FH.B86A (liftA)
variable {W : InnerJ α M} {P : PotJ α U} {H : LabelJ α L} {F : Fam M 0}

theorem marked_mass {θ : L.Θ₀} {t : L.Smp} {A : ℝ}
    (hC : 1 ≤ C) (hr : 0 ≤ r) (ha : 0 ≤ A)
    (hw : GoodWeight C r Ki U (q.2 i) (L.marks θ) ω
      (insideJ W P (q.2 i) (L.marks θ) ω))
    (hh : (H.val ω (L.marks θ) θ t).nm ≤
      A * Real.exp (-((c.κ-1/2)*M.kE (L.marks θ))) * L.ind ω (L.marks θ) t) :
    er (markedJ W P H q i (θ,t) ω).nm ≤ FH.R6.E0 U (q.2 i) (L.marks θ) ω *
        er (factor (growth C) r c.κ (M.kE (L.marks θ)) (Ki (q.2 i) ω) A) *
        er (L.ind ω (L.marks θ) t) := by
  have hi : (Jet.base (earlier q i ω (L.marks θ)) : Jet α).nm ≤ 1 := by
    rw [Jet.nm_base]
    exact FH.R6.prodI (g:=0) n q i ω (L.marks θ)
  have h' := hw.control hC hr
  have he : 0 ≤ Real.exp (U.on (M.cells (q.2 i)) 0 ω (L.marks θ)).re :=
    (Real.exp_pos _).le
  have hf : 0 ≤ factor (growth C) r c.κ (M.kE (L.marks θ)) (Ki (q.2 i) ω) A := by
    unfold factor growth; positivity
  unfold FH.R6.E0
  rw [← ENNReal.ofReal_mul he,← ENNReal.ofReal_mul (mul_nonneg he hf)]
  apply ENNReal.ofReal_le_ofReal
  unfold markedJ
  dsimp only
  refine (Jet.nm_mul _ _).trans ((mul_le_of_le_one_right (Jet.nm_nn _) hi).trans ?_)
  refine (Jet.nm_mul _ _).trans ((mul_le_mul h' hh (Jet.nm_nn _)
    ((Jet.nm_nn _).trans h')).trans_eq ?_)
  unfold factor; ring

/-- A local entry is needed only on a cube admitted with a plain realized
exterior. The condition is almost everywhere in its actual kernel. -/
def Weighted (C r : ℝ) (Ki : M.Cb → M.Hist → ℕ) (W : InnerJ α M)
    (P : PotJ α U) (Q : M.Cb) (e : M.Ext) (G : ML M) : Prop :=
  ∀ᵐ ω ∂M.ker 0 Q G e, GoodWeight C r Ki U Q G ω (insideJ W P Q G ω)

theorem marked_estimate {δ s : ℝ} (hC : 1 ≤ C) (hr : 0 ≤ r)
    (hL : Ok5 mG agree c.κ δ L)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : ∀ᵐ θ ∂L.π₀, Weighted C r Ki W P (q.2 i) e (L.marks θ)) :
    ∀ᵐ θ ∂L.π₀, MarkedBound (growth C) r c ok U Ki (q.2 i) e (liftA s L) θ
      (fun t => markedJ W P H q i (θ,t)) := by
  haveI := fun i => (hL.tri i).1
  have good : ∀ᵐ t ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))),
      ∀ i, TCl (L.x i) (L.r i) (t i) := ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (fun i =>
      M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))) i).ae (hL.tri i).2
  refine (hw.and hh.2).mono fun θ hθ => ⟨fun hn => marked_legal hl hn,?_⟩
  exact good.mono fun t ht => hθ.1.mono fun ω hω =>
    marked_mass hC hr hh.1 hω (hθ.2 t ht ω (L.marks θ))

#print axioms marked_estimate
end FH.W13.L
