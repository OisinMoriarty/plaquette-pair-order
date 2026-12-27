/-
FH.W13L_Compat. One lifted recursion for the norm and the conservation laws.
(Copy of FH.W13_Compat for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Load
import FH.C86Z_Stages
import FH.B86A_Induct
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

namespace Jet
open FH.W13.Jet

theorem inv_eq {A : Jet α} (h : A vacant ≠ 0) :
    FH.C86Z.invJ A = recip A := by
  have e := (solved (X := FH.C86Z.invJ A) (Y := 1) h).mp (FH.C86Z.mul_invJ h)
  rwa [one_mul] at e

theorem e4_eq (X : Jet α) : FH.C86Z.e4 X = taylor X := by
  have e : ∀ n : ℕ, (24 : Jet α) * base (n.factorial : ℂ)⁻¹ =
      scalar (24 * (n.factorial : ℂ)⁻¹) := by
    intro n
    rw [map_mul,map_ofNat]; rfl
  have h : 24 * FH.C86Z.e4 X = numerator X := by
    rw [FH.C86Z.e4,Finset.mul_sum]
    simp only [← mul_assoc,e]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero]
    rw [show (24:ℂ) * ((0:ℕ).factorial:ℂ)⁻¹ = 24 by norm_num,
        show (24:ℂ) * ((1:ℕ).factorial:ℂ)⁻¹ = 24 by norm_num,
        show (24:ℂ) * ((2:ℕ).factorial:ℂ)⁻¹ = 12 by norm_num [Nat.factorial],
        show (24:ℂ) * ((3:ℕ).factorial:ℂ)⁻¹ = 4 by norm_num [Nat.factorial],
        show (24:ℂ) * ((4:ℕ).factorial:ℂ)⁻¹ = 1 by norm_num [Nat.factorial]]
    simp [map_ofNat,numerator]
  rw [taylor,← h,← mul_assoc,inv_24,one_mul]

theorem exp_eq (X : Jet α) : FH.C86Z.expJ X = expJ X := by
  rw [FH.C86Z.expJ,e4_eq]; rfl

end Jet

theorem nm_resJ {F : Fam M 0} (f : FamJ α F) (W : InnerJ α M) (P : PotJ α U)
    (r : ℝ) (b j : ℕ) (Q : M.Cb) (ω : M.Hist) (G : ML M)
    {a : ℝ} (ha : a ≤ 1)
    (h : ((newPotJ W P f r b j).on (M.cells Q) ω G).nm ≤ a) :
    (resJ W P f r b j Q ω G).nm ≤ 6 * a := by
  rw [resJ,Jet.exp_eq]
  exact Jet.nresidual h ha

#print axioms Jet.exp_eq
#print axioms Jet.inv_eq
#print axioms nm_resJ
end FH.W13.L
