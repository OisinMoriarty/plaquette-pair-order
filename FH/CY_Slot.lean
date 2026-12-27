/-
Bounds on an eligible pair at one trial, before the outer integral.
-/
import FH.CY_Integrand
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

variable (u : Pass D g δ B R c₀ ε W j y U V F F')
include u

structure AtLabel (u : Pass D g δ B R c₀ ε W j y U V F F') (L : Label M g) (L' : Label M 0) : Prop where
  link : Pair D δ y true L L'
  left : Basic D y L
  right : Basic D y L'
  act : Active B R c₀ y U L
  act' : Active B R c₀ y V L'
  small : L.S ⊆ M.B L.anchor (R/20)

theorem Pass.eligible (l : F.ι) (e : Elig W (F.lab l)) :
    AtLabel u (F.lab l) (F'.lab (u.fam.e l)) :=
  ⟨u.fam.lab l,u.side.lab l,u.ref.lab _,u.side.active l e,
    u.ref.active _ ((u.fam.lab l).elig.mp e),u.side.geom.small l e⟩

theorem Pass.denominator (t : TC M a R Q) (p : D.good (M.B a (4*R)) ω G)
    (off : ¬M.has (M.B a (4*R)) G) :
    ‖Dint (g:=g) U y Q (M.ext Q ω G) - Dint (g:=0) V y Q (M.ext Q ω G)‖ ≤ fee B δ 5 := by
  have k := u.integral (zero_le_one : (0:ℝ) ≤ 1) t p off (A:=∅) (v:=fun _ => 1) (w:=fun _ => 1)
    (fun z hz => (Finset.notMem_empty z hz).elim) D.empty (u.side.body Q) (u.ref.body Q)
    (fun _ => by simp [body]) (fun _ => by simp [body]) (fun _ => norm_one.le)
    (fun _ _ => by simpa using u.frame.nonneg 1)
  simpa only [one_mul] using k

def before (g : ℝ) (q : Tr M n) (i : Fin n) (z : M.Hist) (A : ML M) : ℂ :=
  ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) z A : ℝ) : ℂ)

omit u in
theorem Frame.before (c : Frame D g δ B R ε y) (t : TCl a R q)
    (p : D.good (M.B a (4*R)) ω G) (k : Only (M:=M) (M.B a (4*R)) G A)
    (h : Deep a R A) (b : D.balanced A) (i : Fin n) :
    CY.before g q i ω G = CY.before 0 q i ω G := by
  unfold CY.before
  exact Finset.prod_congr rfl fun l _ => by rw [c.indicators t p k h b l]

omit u in
theorem before_norm (g : ℝ) (q : Tr M n) (i : Fin n) (z : M.Hist) (A : ML M) :
    ‖before g q i z A‖ ≤ 1 := R6.prodI _ _ _ _ _

theorem Pass.in4 (r : AtLabel u L L') :
    L.S ⊆ M.B L.anchor (4*R) :=
  r.small.trans (u.side.geom.mono _ _ _ (by linarith [u.frame.R0]))

#print axioms Pass.denominator
end FH.CY
