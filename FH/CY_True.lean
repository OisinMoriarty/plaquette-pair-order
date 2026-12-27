/-
Residual charged after the first successful trial. Move the old coefficient inside each summand.
-/
import FH.CY_Failed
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

def chooseAt (g : ℝ) (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) :=
  (M.I g (q.2 i) ω G : ℂ) * before g q i ω G

theorem choose_le (g : ℝ) (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) :
    ‖chooseAt g q i ω G‖ ≤ 1 := by
  unfold chooseAt
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (before_norm _ _ _ _ _)).trans ?_
  rcases R6.I01 (g:=g) (q.2 i) ω G with l|l <;> simp [l]

theorem AtLabel.trueSlot (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (t : TCl L.anchor R q) (i : Fin n)
    (p : D.good (M.B L.anchor (32*R)) ω G)
    (k : Only (M:=M) (M.B L.anchor (32*R)) G (L.marks θ.1)) :
    ‖L.f ω G θ.1 θ.2 y * (chooseAt g q i ω G * resF U F R W j (q.2 i) y ω G) -
      L'.f ω G θ'.1 θ'.2 y * (chooseAt 0 q i ω G * resF V F' R W j (q.2 i) y ω G)‖ ≤
        L.A * fee B δ 13 := by
  have c := u.frame
  by_cases b : D.balanced (L.marks θ.1)
  · have d := r.deeps θ
    have k' := d.sub u.side.geom.mono c.R0 k
    have f := D.sub (u.sub _) p
    have e : chooseAt g q i ω G = chooseAt 0 q i ω G := by
      unfold chooseAt
      rw [c.indicators t f k' d b i,c.before t f k' d b i]
    rw [e,mul_left_comm,mul_left_comm (L'.f _ _ _ _ _),←mul_sub,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (choose_le _ _ _ _ _)).trans ?_
    exact c.product r.left.pos ((h.2.1 _ _).trans (le_mul_of_one_le_right r.left.pos c.B1))
      ((r.short (r.marked h p k)).trans (mul_le_mul_of_nonneg_left
        (c.mono (by decide : 1 ≤ 8)) r.left.pos))
      (u.ref.res (t i) _ _) (u.residual (t i) p)
  obtain ⟨l,w⟩ := r.zero h b ω G
  simpa only [l,w,zero_mul,sub_zero,norm_zero] using mul_nonneg r.left.pos (c.nonneg 13)

#print axioms AtLabel.trueSlot
end FH.CY
