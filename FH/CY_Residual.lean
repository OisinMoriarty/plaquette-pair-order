/-
The quantitative step for a true or dummy residual. Include the costs of both the dummy and the new residual allowance.
-/
import FH.CY_Increase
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

theorem Frame.reduce (c : Frame D g δ B R ε y) {K L : ℝ} (h : K ≤ L * B) (n : ℕ) :
    K * fee B δ n ≤ L * fee B δ (n+1) :=
  (mul_le_mul_of_nonneg_right h (c.nonneg n)).trans_eq
    (by rw [fee_succ];ring)

theorem Frame.resize (c : Frame D g δ B R ε y) {K : ℝ} (h : 0 ≤ K) (n : ℕ) :
    K * fee B δ n ≤ K * ε * fee B δ (n+1) :=
  c.reduce ((le_mul_of_one_le_right h c.scale).trans_eq (by ring)) n

theorem Frame.record (c : Frame D g δ B R ε y) {K : ℝ} (h : 0 ≤ K)
    (m1 : 1 ≤ m) (e : n ≤ 16) :
    K * fee B δ n ≤ K * (m * fee B δ 16) :=
  mul_le_mul_of_nonneg_left ((c.mono e).trans
    (le_mul_of_one_le_left (c.nonneg _) (by exact_mod_cast m1))) h

theorem AtLabel.dummy (r : AtLabel u L L')
    (p : ¬M.has (M.B L.anchor (4*R)) G → D.good (M.B L.anchor (4*R)) ω G) :
    ‖GA U L R y ω G - GA V L' R y ω G‖ ≤ dA R c₀ L * (L.m * fee B δ 16) := by
  have k : 0 ≤ dA R c₀ L := (norm_nonneg _).trans (r.act.ga ω G)
  exact (r.ga p).trans ((u.frame.reduce r.act.ratio 9).trans
    (u.frame.record k r.left.m (by decide)))

theorem AtLabel.short (r : AtLabel u L L') {f h : ℂ}
    (p : ‖f-h‖ ≤ L.A * (L.m * δ)) : ‖f-h‖ ≤ L.A * fee B δ 1 := by
  rw [fee_succ _ _ 0,fee_zero,mul_comm δ B]
  exact p.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right r.act.m u.frame.d0) r.left.pos)

theorem Frame.product (c : Frame D g δ B R ε y) {K : ℝ} {f h v w : ℂ}
    (k : 0 ≤ K) (f0 : ‖f‖ ≤ K * B) (d : ‖f-h‖ ≤ K * fee B δ 8)
    (v0 : ‖w‖ ≤ ε) (e : ‖v-w‖ ≤ fee B δ 11) :
    ‖f*v-h*w‖ ≤ K * fee B δ 13 := by
  calc
    _ = ‖f*(v-w)+(f-h)*w‖ := by ring_nf
    _ ≤ ‖f*(v-w)‖ + ‖(f-h)*w‖ := norm_add_le _ _
    _ ≤ K*B*fee B δ 11 + K*fee B δ 8 := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul f0 e (norm_nonneg _) (mul_nonneg k c.B0))
        ((mul_le_of_le_one_right (norm_nonneg _) (v0.trans c.small)).trans d)
    _ = K * (fee B δ 12 + fee B δ 8) := by rw [fee_succ _ _ 11];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (c.raise le_rfl (by decide : 8 ≤ 12)) k

theorem Pass.sub (u : Pass D g δ B R c₀ ε W j y U V F F') (a : M.Pt) :
    M.B a (4*R) ⊆ M.B a (32*R) := u.side.geom.mono _ _ _ (by linarith [u.frame.R0])

theorem AtLabel.in32 (r : AtLabel u L L') :
    L.S ⊆ M.B L.anchor (32*R) := (u.in4 r).trans (u.sub _)

#print axioms Frame.product
end FH.CY
