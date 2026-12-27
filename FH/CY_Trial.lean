/-
Sum over trials and integrate the ratio with its actual exclusion rule.
-/
import FH.CY_Ratio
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

theorem Frame.fin (c : Frame D g δ B R ε y) {K : ℝ} (k : 0 ≤ K)
    {f h : Fin n → ℂ} (nn : (n:ℝ) ≤ B) (d : ∀ i, ‖f i - h i‖ ≤ K * fee B δ m) :
    ‖∑ i, f i - ∑ i, h i‖ ≤ K * fee B δ (m+1) := by
  rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => d i).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right nn (mul_nonneg k (c.nonneg _))).trans_eq ?_
  rw [fee_succ];ring

theorem AtLabel.trials (r : AtLabel u L L') (p : D.good (M.B L.anchor (4*R)) ω G)
    (off : ¬M.has (M.B L.anchor (4*R)) G) :
    ‖(∫ q, ∑ i, GAi U L y q i ω G ∂M.trLaw L.anchor R (M.nT g R)) -
      ∫ q, ∑ i, GAi V L' y q i ω G ∂M.trLaw L'.anchor R (M.nT 0 R)‖ ≤ L.A * fee B δ 9 := by
  rw [←u.frame.stable.nT,←r.link.anchor]
  obtain ⟨h,t⟩ := u.side.trial L.anchor
  have a : TrC (M.trLaw L.anchor R (M.nT g R)) (M.trLaw L.anchor R (M.nT g R))
      (fun x z => x = z ∧ TCl L.anchor R x) := law_diag (t.mono fun _ s => ⟨rfl,s⟩)
  refine law_bound a (mul_nonneg r.left.pos (u.frame.nonneg _))
    (r.act.sum ω G _).aestronglyMeasurable (r.act'.sum ω G _).aestronglyMeasurable ?_
  rintro q _ ⟨rfl,hq⟩
  exact u.frame.fin r.left.pos u.side.n (fun i => r.ratio hq i p off)

theorem AtLabel.ga (r : AtLabel u L L')
    (p : ¬M.has (M.B L.anchor (4*R)) G → D.good (M.B L.anchor (4*R)) ω G) :
    ‖GA U L R y ω G - GA V L' R y ω G‖ ≤ L.A * fee B δ 9 := by
  by_cases v : M.has (M.B L.anchor (4*R)) G
  · simpa only [GA,excl,←r.link.anchor,if_pos v,sub_zero,norm_zero]
      using mul_nonneg r.left.pos (u.frame.nonneg 9)
  have v' : ¬M.has (M.B L'.anchor (4*R)) G := r.link.anchor ▸ v
  simpa only [GA,excl,if_neg v,if_neg v'] using r.trials (p v) v

#print axioms AtLabel.ga
end FH.CY
