/-
The common part of the kernels has the correct exterior, correct interior units and no pin or charged source in the cube.
-/
import FH.CY_Units
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {Q : Box}
  {hor : Bool} {g g' u χ t R : ℝ} {G : Finset (MkB d J)} {e : ExB d J}
  {ω : Hs d} {h : HB d J}

variable {U : CbB d J} {h' : HB d J} {A : Finset (MkB d J)}

structure Refill (Q : Box) (h : HB d J) (G : Finset (MkB d J)) (h' : HB d J) : Prop where
  same : SameE Q J h.1 h'.1
  kin : Kin Q J (extC (J:=J) Q h.1 ∅).1 (extC (J:=J) Q h.1 ∅).2.1 h'.1
  marked : Units Q G h'.1
  free : countAt Q J h'.1 = 0

theorem refill (P : Params) (u : CbB d J) (h : HB d J)
    (deep : ∀ z ∈ G, 0 < dep u.1 z.cell) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    Coupled (kerC P g u.1 G (extC u.1 h.1 A)) (kerC P 0 u.1 G (extC u.1 h.1 A))
      (kerC P 1 u.1 G (extC u.1 h.1 A)) g (Refill u.1 h G) := by
  let w := extC u.1 h.1 A
  have kin : ∀ᵐ x : HB d J ∂kerC P 1 u.1 G w, Kin u.1 J w.1 w.2.1 x.1 :=
    ker_ae _ _ _ (Kin_meas _ _ _) fun _ _ _ _ _ hi => hi
  refine ⟨fun x => rate g u.1 J x.1,fun x => rate 0 u.1 J x.1,
    (rate_meas g u.1).comp measurable_subtype_coe,(rate_meas 0 u.1).comp measurable_subtype_coe,
    ker_coupled P g0 _ _ _,ker_coupled P le_rfl _ _ _,?_⟩
  filter_upwards [kin, Units.ae P 1 u.1 G w,glueC (P:=P) (g:=1) u G A w deep] with x k m out
  rcases Nat.eq_zero_or_pos (countAt u.1 J x.1) with q|q
  · exact .inl ⟨rate_zero q _,rate_zero q _,(ext_same (out h rfl)).symm,k,m,q⟩
  exact .inr (rate_large g0 g1 q)

omit [NeZero J] in
theorem free_of_in (q : countAt Q J ω = 0) {a : ℝ × Ac d}
    (m : a ∈ acs ω) (inside : inA Q J a) : ¬ charged a.2 := by
  intro p
  obtain ⟨i,rfl⟩ := mem_acs'.mp m
  exact Finset.notMem_empty i (Finset.card_eq_zero.mp q ▸
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,inside,p⟩)

#print axioms refill
end FH.CY
