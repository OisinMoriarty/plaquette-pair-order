/-
Compare trial ratios on the common admission set. The reciprocal estimate is used only on realized exteriors.
-/
import FH.CY_Numerator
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

theorem ratio_bound (c : Frame D g δ B R ε y) {f h d e : ℂ} {K : ℝ}
    (k : 0 ≤ K) (fd : 1 ≤ B*‖d‖) (he : 1 ≤ B*‖e‖) (fk : ‖h/e‖ ≤ K*B)
    (n : ‖f-h‖ ≤ K*fee B δ 5) (r : ‖d-e‖ ≤ fee B δ 5) :
    ‖f/d - h/e‖ ≤ K*fee B δ 8 := by
  have dn : d ≠ 0 := by intro p;norm_num [p] at fd
  have en : e ≠ 0 := by intro p;norm_num [p] at he
  have z : d*(f/d - h/e) = f-h-(d-e)*(h/e) := by field_simp;ring
  have es : ‖d*(f/d - h/e)‖ ≤ K * fee B δ 7 := by
    rw [z]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add n (mul_le_mul r fk (norm_nonneg _) (c.nonneg 5))).trans ?_
    calc
      _ = K * (fee B δ 5 + fee B δ 6) := by rw [fee_succ _ _ 5];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (c.raise (by decide : 5 ≤ 6) le_rfl) k
  calc
    _ ≤ B * ‖d‖ * ‖f/d-h/e‖ := le_mul_of_one_le_left (norm_nonneg _) fd
    _ = B * ‖d*(f/d-h/e)‖ := by rw [norm_mul,mul_assoc]
    _ ≤ B * (K * fee B δ 7) := mul_le_mul_of_nonneg_left es c.B0
    _ = _ := by rw [fee_succ _ _ 7];ring

theorem AtLabel.ratio (r : AtLabel u L L') (t : TCl L.anchor R q) (i : Fin n)
    (p : D.good (M.B L.anchor (4*R)) ω G) (off : ¬M.has (M.B L.anchor (4*R)) G) :
    ‖GAi U L y q i ω G - GAi V L' y q i ω G‖ ≤ L.A * fee B δ 8 := by
  have eq := (u.empty (t i) p off).2
  by_cases h : M.adm g (q.2 i) (M.ext (q.2 i) ω G)
  · have h' := eq.mp h
    have qk := r.act'.slot (q:=q) (r.link.anchor ▸ t) i ω G (r.link.anchor ▸ off)
    simp only [GAi,if_pos h,if_pos h',←r.link.A] at qk ⊢
    exact ratio_bound u.frame r.left.pos
      (u.side.den (t i) _ _ off (u.empty (t i) p off).1 h)
      (u.ref.den (t i) _ _ off (u.empty (t i) p off).1 h') qk (r.numerator t i p off)
      (u.denominator (t i) p off)
  have h' := mt eq.mpr h
  simpa [GAi,h,h'] using mul_nonneg r.left.pos (u.frame.nonneg 8)

#print axioms AtLabel.ratio
end FH.CY
