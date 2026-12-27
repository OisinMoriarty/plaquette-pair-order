/-
The finite comparison on the concrete initial family, conditional on the two single-rate inputs at each common stage.
-/
import FH.CY_Stage
import FH.CY_View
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

variable {U' V' : Pot M} {A : ML M} {e : M.Ext} {i : Fin n}
  {V₁ : PairP D δ y U V}

variable {u : Pass D g δ B R c₀ ε W j y U V F F'}
  {θ : L.Θ} {θ' : L'.Θ}

theorem iteration {c : Cst} {R₀ : ℝ} (g0 : 0 ≤ g) (h : PairF D g y F F')
    (fr : ∀ i < n, Frame D g g B (c.Rj R₀ i) (c.eps R₀ i) y)
    (s : ∀ i < n, Ready D c R₀ B y F i) (t : ∀ i < n, Ready D c R₀ B y F' i) :
    StagePair D c R₀ y F F' n (fee B g (16*n)) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,fee_zero]
    exact ⟨⟨PairP.zero D g0 y⟩,⟨h⟩⟩
  | succ n ih =>
    have v := fr n n.lt_succ_self
    have prev := ih (fun i h => fr i (Nat.lt_succ_of_lt h)) (fun i h => s i (Nat.lt_succ_of_lt h))
      (fun i h => t i (Nat.lt_succ_of_lt h))
    have eq : fee B g (16*(n+1)) = fee B (fee B g (16*n)) 16 := by
      unfold fee;rw [Nat.mul_add,Nat.mul_one,pow_add,mul_assoc]
    rw [eq]
    exact paired_step prev { v with pay := v.grow _ } (s n n.lt_succ_self) (t n n.lt_succ_self)

open FH.HI FH.PA FH.PB FH.R6

def initial {D₀ : Local} (b : SBas D₀) (ε : ℝ) (P : Params) (hor : Bool)
    (d J : ℕ) [NeZero d] [NeZero J] (κ g : ℝ) (y : Fld) (h : 0 ≤ g) :
    PairF (model d J P hor) g y (famC (F0B b ε P hor d J κ g))
      (famC (F0B b ε P hor d J κ 0)) where
  e := Equiv.refl _
  lab i := by
    haveI : IsProbabilityMeasure ((famC (F0B b ε P hor d J κ g)).lab i).π₀ :=
      F0B_prob b ε P hor d J κ g i
    refine ⟨rfl,rfl,rfl,ENNReal.toReal_nonneg,Eq,Equiv.refl Empty,?_,
      ⟨fun k => Empty.elim k,fun k => Empty.elim k,fun k => Empty.elim k⟩,?_⟩
    · exact law_diag (ae_of_all _ fun _ => rfl)
    rintro θ _ rfl
    refine ⟨rfl,fun s _ _ ω G _ _ => ?_⟩
    let v := ((famC (F0B b ε P hor d J κ g)).lab i).f ω G θ s y
    change ‖v-v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) h)

#print axioms iteration
#print axioms initial
end FH.CY
