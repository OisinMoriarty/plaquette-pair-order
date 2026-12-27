/-
The true residual comparison transports the old active flags unchanged.
-/
import FH.CY_True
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

def trueSum (U : Pot M) (F : Fam M g) (L : Label M g) (R : ℝ) (W j : ℕ) (y : Fld)
    (ω : M.Hist) (G : ML M) (θ : L.Θ) {n : ℕ} (q : Tr M n) :=
  L.f ω G θ.1 θ.2 y *
    ∑ i, chooseAt g q i ω G * resF U F R W j (q.2 i) y ω G

theorem AtLabel.trueSum (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (t : Twin L.anchor R q q') (nn : (n:ℝ) ≤ B)
    (p : D.good (M.B L.anchor (32*R)) ω G)
    (k : Only (M:=M) (M.B L.anchor (32*R)) G (L.marks θ.1)) :
    ‖CY.trueSum U F L R W j y ω G θ q - CY.trueSum V F' L' R W j y ω G θ' q'‖ ≤
      L.A * fee B δ 14 := by
  obtain ⟨l,e,t⟩ := t
  subst m
  rw [←eq_of_heq e]
  unfold CY.trueSum
  rw [Finset.mul_sum,Finset.mul_sum]
  exact u.frame.fin r.left.pos nn (fun i => r.trueSlot h t i p k)

theorem AtLabel.trueResidual (r : AtLabel u L L') :
    Pair D (fee B δ 16) y true (trueRes U F R W j ε L) (trueRes V F' R W j ε L') := by
  have c := u.frame
  have tr := u.side.trial L.anchor
  have b : 0 ≤ L.A * ε := mul_nonneg r.left.pos c.ε0
  obtain ⟨s,e,a,sh,f⟩ := r.link.law
  have k := (law_trim a r.left.norm (ae_of_all _ fun _ => trivial)).prod
    (trial_law r.link.anchor rfl c.stable.nT tr.1 tr.2)
  refine ⟨congrArg (fun a => M.B a (32*R)) r.link.anchor,
    congrArg (·+W) r.link.m,congrArg (·*ε) r.link.A,b,_,e,k,
    ⟨sh.x,sh.r,sh.n⟩,?_⟩
  intro θ θ' h
  obtain ⟨m,d⟩ := f _ _ h.1.1
  refine ⟨m,?_⟩
  intro t t' v ω G p b'
  have a : Compared D δ y L L' (θ.1,t) (θ'.1,t') :=
    ⟨m,h.1.2.1 _ (Flags.slots (L:=L) (L':=L') v),fun ω G z d' => d _ _ v ω G z fun _ => d'⟩
  have m1 : 1 ≤ L.m + W := r.left.m.trans (Nat.le_add_right _ _)
  exact (r.trueSum a h.2 u.side.n p (b' rfl)).trans
    ((c.resize r.left.pos 14).trans (c.record b m1 (by decide)))

#print axioms AtLabel.trueResidual
end FH.CY
