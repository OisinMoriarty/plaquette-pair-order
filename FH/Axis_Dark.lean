/-
The zero-field potentials and every real fibre sum agree in both
orientations, at arbitrary order and arbitrary radius.
-/
import FH.Axis_Pair
import FH.Axis_Stage
import FH.SY_LawAll
import FH.SY_Cov
open MeasureTheory FH.C FH.AR FH.PA FH.PB FH.HI
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
variable (d J : ℕ) [NeZero d] [NeZero J] (κ g : ℝ)
local notation "𝐘" => Ysy b ε hor d
local notation "𝐙" => Ysy b ε false d
open FH.R6
local notation "𝐁" => F0B b ε P hor d J κ g
local notation "𝐅" => famC (𝐁)
local notation "𝐌" => pmC d J P hor
local notation "𝐇" => common b ε P d J κ g
local notation "𝐞" => forget b ε P hor d J κ g

theorem fresh (R : ℝ) : Fresh (𝐌) g R := by
  haveI : ∀ c a r, IsFiniteMeasure ((𝐌).law c a r) :=
    fun c a r => FH.SY.lawC_fin (d:=d) (J:=J) a r c
  intro a
  infer_instance

variable (c : Cst) (R₀ : ℝ) (j : ℕ) (h : ∀ a, FinCost b ε P a d J κ)
local notation "𝐔" => Prod.fst (stage c R₀ (𝐅) j)
local notation "𝐕" => Prod.fst (stage c R₀ (𝐇) j)
include h in
def uniform : Energy (𝐔) (𝐕) :=
  (iterate (family b ε P hor d J κ g (h hor)) (f0_mass b ε P hor d J κ g)
    (common_mass b ε P d J κ g (h false)) (balgC (d:=d) (J:=J) P hor).wi0
    (fresh P hor d J g) c R₀ j).energy

variable (a : Bool)
local notation "𝐖" => Prod.fst (stage c R₀ (famC (F0B b ε P a d J κ g)) j)

include h in
theorem same_on (X : Finset (RC d J)) (ω : HB d J) (G : Finset (MkB d J)) :
    (𝐔).on X 0 ω G = (𝐖).on X 0 ω G :=
  ((uniform b ε P hor d J κ g c R₀ j h).on X ω G 0).trans
    ((uniform b ε P a d J κ g c R₀ j h).on X ω G 0).symm

include h in
theorem same_tot (ω : HB d J) (G : Finset (MkB d J)) :
    (𝐔).tot 0 ω G = (𝐖).tot 0 ω G :=
  ((uniform b ε P hor d J κ g c R₀ j h).tot ω G 0).trans
    ((uniform b ε P a d J κ g c R₀ j h).tot ω G 0).symm

include h in
theorem same_slice (T : Finset (RC d J) → Prop) (ω : HB d J) (G : Finset (MkB d J)) :
    (∑' i, if T ((𝐔).sup i) then ((𝐔).val i ω G 0).re else 0) =
      ∑' i, if T ((𝐖).sup i) then ((𝐖).val i ω G 0).re else 0 :=
  ((uniform b ε P hor d J κ g c R₀ j h).slice T ω G 0).trans
    ((uniform b ε P a d J κ g c R₀ j h).slice T ω G 0).symm
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.same_on
#print axioms FH.RiskH.Axis.same_tot
#print axioms FH.RiskH.Axis.same_slice
