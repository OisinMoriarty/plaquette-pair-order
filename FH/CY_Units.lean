/-
The glued kernel contains exactly the prescribed units inside the cube.
-/
import FH.CY_Cash
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {Q : Box}
  {hor : Bool} {g g' u χ t R : ℝ} {G : Finset (MkB d J)} {e : ExB d J}
  {ω : Hs d} {h : HB d J}

def Units (Q : Box) (G : Finset (MkB d J)) (ω : Hs d) : Prop :=
  (∀ i, inA Q J (ω.2 i,ω.1.2.2 i) → isMk (ω.1.2.2 i) = true →
    (ω.2 i,ω.1.2.2 i) ∈ unB G) ∧ ∀ a ∈ unB G, a ∈ acs ω

theorem Units.meas (Q : Box) (G : Finset (MkB d J)) :
    MeasurableSet {ω : Hs d | Units Q G ω} := by
  refine hs_set fun c => ?_
  have h : ∀ i : Fin c.1, ∀ a : ℝ × Ac d,
      MeasurableSet {t : Fin c.1 → ℝ | (t i,c.2.2 i) = a} := by
    intro i a
    simp only [Prod.ext_iff]
    exact mand (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      (MeasurableSet.const _)
  have l : ∀ i : Fin c.1, ∀ L : List (ℝ × Ac d),
      MeasurableSet {t : Fin c.1 → ℝ | (t i,c.2.2 i) ∈ L} := by
    intro i L
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.mem_cons];exact mor (h i a) ih
  have r : ∀ L : List (ℝ × Ac d), MeasurableSet {t : Fin c.1 → ℝ |
      ∀ a ∈ L, a ∈ acs (⟨c,t⟩ : Hs d)} := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.forall_mem_cons]
      refine mand ?_ ih
      simp only [mem_acs']
      exact mex fun i => h i a
  refine mand ?_ (r (unB G))
  change MeasurableSet {t : Fin c.1 → ℝ | ∀ i, inA Q J (t i,c.2.2 i) →
    isMk (c.2.2 i) = true → (t i,c.2.2 i) ∈ unB G}
  refine mall fun i => ?_
  have pi : Measurable fun t : Fin c.1 → ℝ => t i := measurable_pi_apply i
  exact mim (pi (inA_ms (J:=J) Q (c.2.2 i))) (mimp _ (l i (unB G)))

theorem Units.glued (he : Rok Q e) (c : Lin Q J d) (t : Fin c.1.1 → ℝ) :
    Units Q G (glu Q G e c t) := by
  constructor
  · intro i mi mk
    have h := mem_glu.mp (mem_acs'.mpr ⟨i,rfl⟩ :
      ((glu Q G e c t).2 i,(glu Q G e c t).1.2.2 i) ∈ acs (glu Q G e c t))
    rcases h with o|h
    · exact (he.out _ o mi).elim
    rcases List.mem_append.mp h with a|a
    · obtain ⟨j,eq⟩ := List.mem_ofFn.mp a
      rw [←(Prod.mk.inj eq).2] at mk
      contradiction
    exact a
  exact fun a ha => mem_glu.mpr (.inr (List.mem_append_right _ ha))

theorem Units.ae (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) :
    ∀ᵐ ω ∂kerC P g Q G e, Units Q G ω.1 :=
  ker_ae Q G e (Units.meas Q G) fun he c t _ _ _ => Units.glued he c t

#print axioms Units.ae
end FH.CY
