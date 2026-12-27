/-
The two-free-move example isolates exactly an exterior-null phenomenon.
Its original conditional mass cannot be discarded as conditional-null,
but the record itself is absent almost everywhere for the exterior law.
-/
import FH.Twin_Block
import FH.General_Cut
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.General
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

open Twin
variable {Q : Box} (B : Patch d) (C : Clock J)

theorem exceptional (ho : Outside Q B) : ¬ good (record B C Q) := by
  have m (r : Bool) : (C.t false,Sum.inl (B.ev r false)) ∈ acs (record B C Q).2.2.1 := by
    unfold record
    exact (ext_acs (e:=extC Q (path B C) (∅ : Finset (MkB d J))) rfl).mpr
      ⟨(acts B C).mpr ⟨r,false,rfl⟩,notin B C ho r false⟩
  intro h
  have bad := h _ _ _ trivial trivial (m false) (m true)
  have e : mark B C (false,false) = mark B C (true,false) :=
    Prod.ext rfl (congrArg Sum.inl bad)
  exact Bool.false_ne_true (congrArg Prod.fst (inj B C e))

theorem outer_zero (ho : Outside Q B) (P : Params) (g : ℝ) (G : Finset (MkB d J)) :
    rhoC P g Q G {record B C Q} = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp (exterior P g Q G))
  rintro e (rfl : e = _)
  exact exceptional B C ho

theorem conditional (ho : Outside Q B) (P : Params) (g : ℝ) (G : Finset (MkB d J)) :
    ∀ᵐ ω ∂kerC P g Q G (record B C Q), ¬ Simple ω.1 :=
  (simple_iff P g Q G _).mono fun _ h => mt h.mp (exceptional B C ho)

theorem removed (V : CbB d J) (ho : Outside V.1 B) (P : Params) (hor : Bool) (g : ℝ)
    (G : Finset (MkB d J)) :
    (model d J P hor).ker g V G (record B C V.1) = 0 :=
  (cover d J P hor).ker_zero (exceptional B C ho) g V G

end FH.RiskH.General
#print axioms FH.RiskH.General.outer_zero
#print axioms FH.RiskH.General.conditional
#print axioms FH.RiskH.General.removed
