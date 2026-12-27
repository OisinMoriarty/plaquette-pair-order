/-
H.8(a). Charge accounting in C.5 clusters. Only true particles carry
primitive supports. Hidden witness sets are disjoint on those supports.
An identically zero factor makes the whole product zero at both sources.
-/
import FH.C86Z_Trials

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.W13 FH.C FH.CY

variable {M : PM} {F₀ F : Fam M 0} {T X α : Type} {U : Pot M}
  {R : ℝ} {b j : ℕ} [Fintype α] [Fintype T] [Fintype X]
  {D : Profiles F₀ T} {v : T → X → α} {w : T → ℂ}
  {W W' : InnerJ α M} {P P' : PotJ α U} {H H' : FamJ α F}

def used (p : Particle F b) : Finset M.Cell := if p.tru then p.lab.S else ∅

theorem particle_law (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hf : FamLaw D v w H H') (hi : StepReady W P H R b j) (c₀ : ℝ) (p : Particle F b) :
    MarkLaw D v w (used p) (particleJ W P H R b c₀ p) (particleJ W' P' H' R b c₀ p) ∧
      IsProbabilityMeasure (p.asLabel U F R b c₀).π₀ ∧ used p ⊆ tS R b p.lab := by
  cases p with
  | inl a => exact ⟨hf a, (hi.side.props a).prob, hi.side.sub a⟩
  | inr a =>
    refine ⟨ae_of_all _ fun θ => ?_, inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())),
      Finset.empty_subset _⟩
    exact .inr ⟨0, Supports.empty _ _, fun ω G s =>
      (fixed_correction hd hw hu hi.old (hf a.1) (hi.side.trial a.1 a.2)
        (hi.trial a.1 a.2) ω G).neg⟩

theorem used_disjoint (c : CIx F R b) (i k : Fin c.1.1) (hne : i ≠ k) :
    Disjoint (used (c.1.2 i)) (used (c.1.2 k)) := by
  unfold used
  split_ifs with h h'
  · exact c.2.2.2 i k hne h h'
  all_goals simp

theorem cluster_law (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hf : FamLaw D v w H H') (hi : StepReady W P H R b j) (c₀ : ℝ) (c : CIx F R b) :
    LabelLaw D v w (clusterJ W P H R b c₀ c) (clusterJ W' P' H' R b c₀ c) := by
  let L : Fin c.1.1 → Label M 0 := fun i => (c.1.2 i).asLabel U F R b c₀
  let K := fun i => particleJ W P H R b c₀ (c.1.2 i)
  let K' := fun i => particleJ W' P' H' R b c₀ (c.1.2 i)
  let Y := fun i => used (c.1.2 i)
  have hp := fun i => particle_law hd hw hu hf hi c₀ (c.1.2 i)
  haveI : ∀ i, IsProbabilityMeasure (L i).π₀ := fun i => (hp i).2.1
  have each : ∀ᵐ θ ∂Measure.pi (fun i => (L i).π₀), ∀ i,
      MarkPoint D v w (Y i) (K i) (K' i) (θ i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun i => (L i).π₀) i).ae (hp i).1
  unfold LabelLaw MarkLaw
  filter_upwards [each] with θ e
  by_cases hz : ∃ i, ∀ ω G s, (K i).val ω G (θ i) s = 0 ∧ (K' i).val ω G (θ i) s = 0
  · obtain ⟨i,hz⟩ := hz
    left
    intro ω G s
    constructor
    · exact (congrArg ((Jet.base (c.1.1.factorial : ℂ)⁻¹ : Jet α) * ·)
        (Finset.prod_eq_zero (f := fun k => (K k).val ω G (θ k) (fun a => s ⟨k,a⟩))
        (Finset.mem_univ i) (hz ω G _).1)).trans (mul_zero _)
    · exact (congrArg ((Jet.base (c.1.1.factorial : ℂ)⁻¹ : Jet α) * ·)
        (Finset.prod_eq_zero (f := fun k => (K' k).val ω G (θ k) (fun a => s ⟨k,a⟩))
        (Finset.mem_univ i) (hz ω G _).2)).trans (mul_zero _)
  have g := fun i => (e i).resolve_left (fun t => hz ⟨i,t⟩)
  choose m hm he using g
  right
  refine ⟨∑ i, m i, Supports.union hm (used_disjoint c) ?_, ?_⟩
  · intro i x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hp i).2.2 hx⟩
  · intro ω G s
    exact (Ward.prod (c := m) (s := Finset.univ)
      (f := fun i => (K i).val ω G (θ i) (fun a => s ⟨i,a⟩))
      (g := fun i => (K' i).val ω G (θ i) (fun a => s ⟨i,a⟩))
      (fun i _ => he i ω G _)).scale (c.1.1.factorial : ℂ)⁻¹

#print axioms particle_law
#print axioms used_disjoint
#print axioms cluster_law
end FH.C86Z
