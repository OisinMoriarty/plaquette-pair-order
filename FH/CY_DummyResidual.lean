/-
A dummy residual at the two rates, with the trial cast removed before summation.
-/
import FH.CY_Dummy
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

def dummySum (U : Pot M) (F : Fam M g) (L : Label M g) (R : ℝ) (W j : ℕ) (y : Fld)
    (ω : M.Hist) (G : ML M) {n : ℕ} (q : Tr M n) :=
  excl L R ω G (-∑ i, GAi U L y q i ω G * resF U F R W j (q.2 i) y ω G)

theorem AtLabel.dummySum (r : AtLabel u L L') (t : Twin L.anchor R q q')
    (nn : (n:ℝ) ≤ B) (p : D.good (M.B L.anchor (32*R)) ω G) :
    ‖CY.dummySum U F L R W j y ω G q - CY.dummySum V F' L' R W j y ω G q'‖ ≤
      L.A * fee B δ 14 := by
  obtain ⟨l,e,t⟩ := t
  subst m
  rw [←eq_of_heq e]
  unfold CY.dummySum excl
  rw [←r.link.anchor]
  split
  · rw [sub_zero,norm_zero];exact mul_nonneg r.left.pos (u.frame.nonneg _)
  next off =>
    rw [neg_sub_neg,norm_sub_rev]
    exact u.frame.fin r.left.pos nn (fun i => r.dummySlot t i p off)

theorem AtLabel.dummyResidual (r : AtLabel u L L') :
    Pair D (fee B δ 16) y true (dumRes U F R W j c₀ ε L) (dumRes V F' R W j c₀ ε L') := by
  have c := u.frame
  have tr := u.side.trial L.anchor
  have b : 0 ≤ dA R c₀ L * ε := mul_nonneg (dummy_pos r.left) c.ε0
  refine ⟨congrArg (fun a => M.B a (32*R)) r.link.anchor,
    congrArg (·+W) r.link.m,congrArg (·*ε) r.link.dAeq,b,
    Twin L.anchor R,Equiv.refl Empty,
    trial_law r.link.anchor rfl c.stable.nT tr.1 tr.2,
    ⟨fun k => Empty.elim k,fun k => Empty.elim k,fun k => Empty.elim k⟩,
    fun _ _ h => ⟨rfl,?_⟩⟩
  intro _ _ _ ω G p _
  have m1 : 1 ≤ L.m + W := r.left.m.trans (Nat.le_add_right _ _)
  exact (r.dummySum h u.side.n p).trans ((c.reduce r.act.ratio 14).trans
    ((c.resize (dummy_pos r.left) 15).trans (c.record b m1 le_rfl)))

#print axioms AtLabel.dummyResidual
end FH.CY
