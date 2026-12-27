/-
Local comparison on the trial window, with actual nearby markers recorded exactly.
-/
import FH.CY_Fee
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

structure Pass (D : Domain M) (g δ B R c₀ ε : ℝ) (W j : ℕ) (y : Fld)
    (U V : Pot M) (F : Fam M g) (F' : Fam M 0) where
  frame : Frame D g δ B R ε y
  side : Side D B R c₀ ε W j y U F
  ref : Side D B R c₀ ε W j y V F'
  potential : PairP D δ y U V
  fam : PairF D δ y F F'

def Deep (a : M.Pt) (R : ℝ) (A : ML M) := ∀ z ∈ A, M.mcell z ∈ M.B a (R/20)

theorem Deep.only (p : Mono M) (r : 0 ≤ R) (h : Deep a R A) :
    Only (M:=M) (M.B a (4*R)) A A :=
  Only.self fun z hz => p _ _ _ (by linarith : R/20 ≤ 4*R) (h _ hz)

theorem Deep.sub (p : Mono M) (r : 0 ≤ R) (h : Deep a R A)
    (k : Only (M:=M) (M.B a (32*R)) G A) :
    Only (M:=M) (M.B a (4*R)) G A :=
  k.sub (p _ _ _ (by linarith)) fun z hz => p _ _ _ (by linarith : R/20 ≤ 4*R) (h _ hz)

theorem Frame.indicators (c : Frame D g δ B R ε y) (t : TCl a R q)
    (p : D.good (M.B a (4*R)) ω G) (k : Only (M:=M) (M.B a (4*R)) G A)
    (h : Deep a R A) (b : D.balanced A) :
    ∀ i, M.I g (q.2 i) ω G = M.I 0 (q.2 i) ω G := by
  intro i
  exact if_congr (c.stable.tests (t i) p k h b).2 rfl rfl

theorem Frame.failures (c : Frame D g δ B R ε y) (t : Twin a R q q')
    (p : D.good (M.B a (4*R)) ω G) (k : Only (M:=M) (M.B a (4*R)) G A)
    (h : Deep a R A) (b : D.balanced A) :
    M.fail g q ω G = M.fail 0 q' ω G := by
  obtain ⟨l,e,t⟩ := t
  subst m
  rw [←eq_of_heq e]
  exact if_congr (forall_congr' fun i =>
    not_congr (c.stable.tests (t i) p k h b).2) rfl rfl

variable (u : Pass D g δ B R c₀ ε W j y U V F F')
include u

theorem Pass.old (t : TC M a R Q) (p : D.good (M.B a (4*R)) ω A) :
    ‖Complex.exp (U.on (M.cells Q) y ω A) - Complex.exp (V.on (M.cells Q) y ω A)‖ ≤
      fee B δ 1 := by
  rw [show fee B δ 1 = δ * B from by simp [fee]]
  refine u.frame.exp_compare (u.side.on t _ _) (u.ref.on t _ _)
    (u.potential.on (fun i k => u.side.geom.near a i ?_) p)
  exact fun e => k (Disjoint.mono_right t.sub e)

theorem Pass.empty (t : TC M a R Q) (p : D.good (M.B a (4*R)) ω G) (k : ¬M.has (M.B a (4*R)) G) :
    M.net Q (M.ext Q ω G) = 0 ∧
    (M.adm g Q (M.ext Q ω G) ↔ M.adm 0 Q (M.ext Q ω G)) :=
  u.frame.stable.tests t p (Only.empty k) (fun z hz => (Finset.notMem_empty z hz).elim) D.empty

#print axioms Pass.old
end FH.CY
