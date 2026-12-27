/-
Transport quantitative inequalities through common probability spaces.
-/
import FH.CY_Pair
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}

section
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {r : α → β → Prop}

theorem law_diag {r : α → α → Prop} [IsProbabilityMeasure μ] (p : ∀ᵐ x ∂μ, r x x) : TrC μ μ r :=
  ⟨α,_,μ,inferInstance,_,_,ME.id,ME.id,Measure.map_id,Measure.map_id,p⟩

theorem law_trim (h : TrC μ ν r) {P : α → Prop} {Q : β → Prop}
    (p : ∀ᵐ x ∂μ, P x) (q : ∀ᵐ y ∂ν, Q y) :
    TrC μ ν (fun x y => r x y ∧ P x ∧ Q y) := by
  obtain ⟨γ,_,σ,_,i,k,a,b,rfl,rfl,t⟩ := h
  exact ⟨γ,_,σ,‹_›,i,k,a,b,rfl,rfl,t.and ((a.emb.ae_map_iff.mp p).and (b.emb.ae_map_iff.mp q))⟩

theorem law_bound (h : TrC μ ν r) {f : α → ℂ} {k : β → ℂ} (d0 : 0 ≤ δ)
    (u : AEStronglyMeasurable f μ) (v : AEStronglyMeasurable k ν)
    (b : ∀ x y, r x y → ‖f x - k y‖ ≤ δ) :
    ‖(∫ x, f x ∂μ) - ∫ y, k y ∂ν‖ ≤ δ := by
  obtain ⟨γ,_,σ,_,i,j,a,c,rfl,rfl,t⟩ := h
  rw [a.emb.integral_map,c.emb.integral_map]
  have e : ∀ᵐ x ∂σ, ‖f (i x) - k (j x)‖ ≤ δ := t.mono fun _ => b _ _
  have l : Integrable (fun x => f (i x) - k (j x)) σ :=
    (integrable_const δ).mono'
      ((a.emb.aestronglyMeasurable_map_iff.mp u).sub (c.emb.aestronglyMeasurable_map_iff.mp v)) e
  by_cases z : Integrable (fun x => k (j x)) σ
  · have s : Integrable (fun x => f (i x)) σ :=
      (l.add z).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)
    rw [← integral_sub s z]
    simpa using norm_integral_le_of_norm_le_const (f:=fun x => f (i x) - k (j x)) e
  have w : ¬Integrable (fun x => f (i x)) σ := fun w =>
    z ((w.sub l).congr (Eventually.of_forall fun _ => sub_sub_cancel _ _))
  rwa [integral_undef w,integral_undef z,sub_zero,norm_zero]

end

theorem trial_law {b : M.Pt} {r : ℝ} (ea : a = b) (er : R = r) (en : n = m)
    (p : IsProbabilityMeasure (M.trLaw a R n)) (t : ∀ᵐ q ∂M.trLaw a R n, TCl a R q) :
    TrC (M.trLaw a R n) (M.trLaw b r m) (Twin a R) := by
  subst b r m
  exact law_diag (t.mono fun _ q => ⟨rfl,HEq.rfl,q⟩)

theorem flag_law {e : L.nF ≃ L'.nF} (v : Shape (L:=L) (L':=L') e)
    (p : ∀ i, IsProbabilityMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) ∧
      ∀ᵐ q ∂M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)), TCl (L.x i) (L.r i) q) :
    TrC (Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)))
      (Measure.pi fun i => M.trLaw (L'.x i) (L'.r i) (M.nT 0 (L'.r i)))
      (Flags (L:=L) (L':=L') e) := by
  haveI := fun i => (p i).1
  exact TrC.pie e (μ := fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)))
    (μ' := fun i => M.trLaw (L'.x i) (L'.r i) (M.nT 0 (L'.r i)))
    (R := fun k => Twin (L.x (e.symm k)) (L.r (e.symm k))) fun k =>
    trial_law (v.x k) (v.r k) (v.n k) (p _).1 (p _).2

#print axioms law_bound
end FH.CY
