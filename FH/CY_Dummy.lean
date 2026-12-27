/-
The paired dummy comparison is valid with arbitrary ambient markers.
-/
import FH.CY_Residual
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

theorem dummy_pos (r : Basic D y L) : 0 ≤ dA R c₀ L :=
  mul_nonneg (by positivity) (mul_nonneg r.pos (Real.exp_pos _).le)

theorem AtLabel.dummyPair (r : AtLabel u L L')
    (i : Eligible F W) (i' : Eligible F' W)
    (l : F.lab i.1 = L) (l' : F'.lab i'.1 = L') :
    Pair D (fee B δ 16) y false
      (Particle.asLabel U F R W c₀ (.inr i)) (Particle.asLabel V F' R W c₀ (.inr i')) := by
  subst L L'
  refine ⟨congrArg (fun a => M.B a (32*R)) r.link.anchor,r.link.m,r.link.dAeq,
    dummy_pos r.left,fun _ _ => True,Equiv.refl Empty,TrC.unit,
    ⟨fun k => Empty.elim k,fun k => Empty.elim k,fun k => Empty.elim k⟩,
    fun _ _ _ => ⟨rfl,?_⟩⟩
  intro _ _ _ ω G p _
  change ‖-GA U (F.lab i.1) R y ω G - -GA V (F'.lab i'.1) R y ω G‖ ≤ _
  rw [neg_sub_neg,norm_sub_rev]
  exact r.dummy fun _ => D.sub (u.sub _) p

theorem AtLabel.dummySlot (r : AtLabel u L L') (t : TCl L.anchor R q)
    (i : Fin n) (p : D.good (M.B L.anchor (32*R)) ω G)
    (off : ¬M.has (M.B L.anchor (4*R)) G) :
    ‖GAi U L y q i ω G * resF U F R W j (q.2 i) y ω G -
      GAi V L' y q i ω G * resF V F' R W j (q.2 i) y ω G‖ ≤ L.A * fee B δ 13 :=
  u.frame.product r.left.pos (r.act.slot t i ω G off) (r.ratio t i (D.sub (u.sub _) p) off)
    (u.ref.res (t i) _ _) (u.residual (t i) p)

#print axioms AtLabel.dummySlot
end FH.CY
