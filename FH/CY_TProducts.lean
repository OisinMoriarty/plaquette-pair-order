/-
Transfer the local lift through clusters by coordinate projections and disjoint mark sets.
-/
import FH.CY_TRatio
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
variable {M : PM} {y : Fld} {U : Pot M} {F : Fam M 0} {L : Label M 0}
  {R c₀ ε : ℝ} {W n j : ℕ} {Q : M.Cb} {q : Tr M n}
variable {D : Drift M y}

theorem DrStage.particle (h : DrStage D U F) (s : DrSide F R W) (c₀ : ℝ)
    (p : Particle F W) :
    let L := p.asLabel U F R W c₀
    DrLabel D L ∧ IsProbabilityMeasure L.π₀ ∧ L.S ⊆ tS R W p.lab ∧
      ∀ θ z, z ∈ L.marks θ → p.tru = true ∧ M.mcell z ∈ p.lab.S := by
  cases p with
  | inl a =>
    exact ⟨h.lab a,(s.props a).prob,s.sub a,
      fun θ z hz => ⟨rfl,(s.props a).inside θ z hz⟩⟩
  | inr a =>
    refine ⟨Eventually.of_forall ?_,inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())),
      ?_,fun _ z hz => absurd hz (Finset.notMem_empty z)⟩
    · intro θ Q _ _ ω G _
      show -GA U _ R y ω G = (∏ z ∈ (∅ : ML M), D.lift Q z) * -GA U _ R 0 ω G
      rw [Finset.prod_empty,one_mul,(h.lab a.1).ga (s.props a.1) h.free (s.trial a.1 a.2)]
    · change M.B (F.lab a.1).anchor (32 * R) ⊆ tS R W (F.lab a.1)
      rw [tS,if_pos a.2]

theorem DrStage.cluster (h : DrStage D U F) (s : DrSide F R W) (c₀ : ℝ) (c : CIx F R W) :
    DrLabel D (C.cluster U F R W c₀ c) := by
  let P : Fin c.1.1 → Label M 0 := fun i => (c.1.2 i).asLabel U F R W c₀
  have hp := fun i => h.particle s c₀ (c.1.2 i)
  haveI : ∀ i, IsProbabilityMeasure (P i).π₀ := fun i => (hp i).2.1
  have each : ∀ᵐ θ ∂Measure.pi (fun i => (P i).π₀), ∀ i, DrPoint D (P i) (θ i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun i => (P i).π₀) i).ae (hp i).1
  unfold DrLabel
  filter_upwards [each] with θ e
  intro Q d g ω G a
  have dis : ∀ i ∈ (Finset.univ : Finset (Fin c.1.1)), ∀ k ∈ (Finset.univ : Finset (Fin c.1.1)),
      i ≠ k → Disjoint ((P i).marks (θ i)) ((P k).marks (θ k)) := by
    intro i _ k _ hne
    rw [Finset.disjoint_left]
    intro z h1 h2
    have a1 := (hp i).2.2.2 _ z h1
    have a2 := (hp k).2.2.2 _ z h2
    exact Finset.disjoint_left.1 (c.2.2.2 i k hne a1.1 a2.1) a1.2 a2.2
  have eq := fun i => e i Q
    (fun x hx => d x (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ i,(hp i).2.2.1 hx⟩))
    (fun z hz => g z (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ i,hz⟩)) ω G
  show _ * ∏ i, (P i).f ω G (θ i) _ y =
    (∏ z ∈ Finset.univ.biUnion (fun i => (P i).marks (θ i)), D.lift Q z) * (_ * ∏ i, (P i).f ω G (θ i) _ 0)
  rw [Finset.prod_biUnion dis]
  simp only [eq]
  rw [Finset.prod_mul_distrib]
  ring

#print axioms DrStage.cluster
end FH.CY
