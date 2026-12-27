/-
Numerator comparison for a trial, including old fail tests read after the replacement.
-/
import FH.CY_Samples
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

theorem inner_zero (l : Basic D y L) (b : ¬D.balanced (L.marks θ.1)) :
    inner U L y q i e θ = 0 := by
  have k : ∀ z, L.f z (L.marks θ.1) θ.1 θ.2 y = 0 :=
    fun z => by_contra fun v => b (l.balanced z _ _ _ v)
  simp [inner,R6.NI,k]

theorem AtLabel.inner (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (t : TCl L.anchor R q) (i : Fin n) (p : D.good (M.B L.anchor (4*R)) ω G)
    (off : ¬M.has (M.B L.anchor (4*R)) G)
    (m : Measurable (R6.NI U L y q i θ)) (m' : Measurable (R6.NI V L' y q i θ')) :
    ‖CY.inner U L y q i (M.ext (q.2 i) ω G) θ -
      CY.inner V L' y q i (M.ext (q.2 i) ω G) θ'‖ ≤ L.A * fee B δ 5 := by
  by_cases b : D.balanced (L.marks θ.1)
  · unfold CY.inner
    rw [←h.1]
    refine u.integral r.left.pos (t i) p off (r.deeps θ) b
      (v:=fun z => L.f z (L.marks θ.1) θ.1 θ.2 y * before g q i z (L.marks θ.1))
      (w:=fun z => L'.f z (L.marks θ.1) θ'.1 θ'.2 y * before 0 q i z (L.marks θ.1))
      m m' (fun _ => by simp only [R6.NI,before,mul_assoc])
      (fun _ => by simp only [R6.NI,before,mul_assoc,h.1]) ?_
      (fun _ s => r.multiplier h t b s i)
    intro z
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (before_norm _ _ _ _ _)).trans (h.2.1 z _)
  have b' : ¬D.balanced (L'.marks θ'.1) := h.1 ▸ b
  rw [inner_zero r.left b,inner_zero r.right b',sub_zero,norm_zero]
  exact mul_nonneg r.left.pos (u.frame.nonneg _)

theorem AtLabel.numerator (r : AtLabel u L L') (t : TCl L.anchor R q) (i : Fin n)
    (p : D.good (M.B L.anchor (4*R)) ω G) (off : ¬M.has (M.B L.anchor (4*R)) G) :
    ‖Nint U L y q i (M.ext (q.2 i) ω G) - Nint V L' y q i (M.ext (q.2 i) ω G)‖ ≤
      L.A * fee B δ 5 := by
  have l := law_trim (r.link.samples r.left) (r.act.inner q i) (r.act'.inner q i)
  exact law_bound l (mul_nonneg r.left.pos (u.frame.nonneg _))
    (r.act.outer q i _) (r.act'.outer q i _) (fun _ _ h => r.inner h.1 t i p off h.2.1 h.2.2)

#print axioms AtLabel.numerator
end FH.CY
