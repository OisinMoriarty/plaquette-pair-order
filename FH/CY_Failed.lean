/-
A new failure flag has the same outcome under both rates whenever either old coefficient contributes.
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

theorem AtLabel.marked (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (p : D.good (M.B L.anchor (32*R)) ω G)
    (k : Only (M:=M) (M.B L.anchor (32*R)) G (L.marks θ.1)) :
    ‖L.f ω G θ.1 θ.2 y - L'.f ω G θ'.1 θ'.2 y‖ ≤ L.A * (L.m * δ) :=
  h.2.2 _ _ (D.sub r.in32 p) (k.sub r.in32 (r.left.inside _))

theorem AtLabel.zero (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (b : ¬D.balanced (L.marks θ.1)) (ω : M.Hist) (G : ML M) :
    L.f ω G θ.1 θ.2 y = 0 ∧ L'.f ω G θ'.1 θ'.2 y = 0 :=
  ⟨by_contra fun k => b (r.left.balanced _ _ _ _ k),
    by_contra fun k => b (h.1.symm ▸ r.right.balanced _ _ _ _ k)⟩

theorem AtLabel.failed (r : AtLabel u L L') :
    Pair D (fee B δ 16) y true (C.failed R W L) (C.failed R W L') := by
  have c := u.frame
  refine ⟨congrArg (fun a => M.B a (32*R)) r.link.anchor,
    congrArg (·+W) r.link.m,r.link.A,r.left.pos,Compared D δ y L L',
    Equiv.refl Unit,r.link.samples r.left,
    ⟨fun _ => r.link.anchor,fun _ => rfl,fun _ => c.stable.nT⟩,
    fun θ θ' h => ⟨h.1,?_⟩⟩
  intro s s' t ω G p k
  have fee0 := mul_nonneg r.left.pos
    (mul_nonneg (Nat.cast_nonneg (L.m+W)) (c.nonneg 16))
  change ‖L.f ω G θ.1 θ.2 y * (M.fail g (s ()) ω G : ℂ) -
    L'.f ω G θ'.1 θ'.2 y * (M.fail 0 (s' ()) ω G : ℂ)‖ ≤ L.A * ((L.m + W : ℕ) * fee B δ 16)
  by_cases b : D.balanced (L.marks θ.1)
  · have d := r.deeps θ
    have v := c.failures (a:=L.anchor) (t ()) (D.sub (u.sub _) p)
      (d.sub u.side.geom.mono c.R0 (k rfl)) d b
    change M.fail g (s ()) ω G = M.fail 0 (s' ()) ω G at v
    rw [v,←sub_mul,norm_mul]
    have z : ‖(M.fail 0 (s' ()) ω G : ℂ)‖ ≤ 1 := by
      rcases R6.fail01 (g:=0) (s' ()) ω G with l|l <;> simp [l]
    refine (mul_le_of_le_one_right (norm_nonneg _) z).trans ((r.marked h p (k rfl)).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (Nat.cast_le.mpr (Nat.le_add_right _ _)) (c.grow 16) c.d0 (Nat.cast_nonneg _))
      r.left.pos
  obtain ⟨l,w⟩ := r.zero h b ω G
  simpa only [l,w,zero_mul,sub_zero,norm_zero] using fee0

#print axioms AtLabel.failed
end FH.CY
