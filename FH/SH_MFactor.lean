/-
  Pointwise cut inequality for marked graphs, flags and piecewise tilts.
-/
import FH.SH_MPass
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

variable {rk : RankRule} {c : Case} {E : ExtM} {Fl : List Flag} {Fi : ι → List Flag}
variable {F : Tilt G} {κ : FreeEvent → ℝ≥0∞} {fee : ℝ}

theorem combine {K R a b c d : ℝ≥0∞} {f g h k : ι → ℝ≥0∞}
    (h1 : a ≤ ∏ i ∈ I, f i) (h2 : b ≤ R * ∏ i ∈ I, g i)
    (h3 : c ≤ K * ∏ i ∈ I, h i) (h4 : d ≤ ∏ i ∈ I, k i) :
    a * b * c * d ≤ K * R * ∏ i ∈ I, (f i * g i * h i * k i) := by
  refine (mul_le_mul' (mul_le_mul' (mul_le_mul' h1 h2) h3) h4).trans_eq ?_
  simp only [Finset.prod_mul_distrib]
  ac_rfl

def payments (rk : RankRule) (c : Case) (B : ι → Box) (lam : Record)
    (G : Graph) (Fi : ι → List Flag) (F : Tilt G) : Pieces ι :=
  fun i L u v => cash rk c .open_ (B i) (recP (B i) lam L u v) G (Fi i) F

theorem factor (rk : RankRule) (D : Dv I B Q S)
    (hΦ : FH.U.PotOkM c.P.ε₀ c.Φ) (he : FH.U.ExtOk E Q lam) (hw : Unrestr Q lam)
    (hF : AddVert F) (hr : ∀ e, Full Q G e → F.edge e ≤ (G.edge e).charge)
    (hf : Retain I B Fl Fi fee) (hc : CapRate I B Q S c F κ) :
    Split Q I B (times G S) (cash rk c E Q lam G Fl F)
      (payments rk c B lam G Fi F) (er (Real.exp (margin I B c.P.ε₀ fee))) κ := by
  classical
  intro ℓ hs ht hh L hL
  have h0 : Valid Q lam G ℓ := by
    by_contra h
    exact hh (by rw [cash,if_neg h])
  have ha : away G ℓ := fun y hy j ht' => (ht y hy).2.2 (.inr ⟨j,ht'.symm⟩)
  obtain ⟨u,v,p⟩ := paths D hs ha hL h0
  refine ⟨u,v,p.out,?_⟩
  have h₁ := src_le D c G
  have h₂ := pass D hc h0 (fun y hy =>
    ⟨(ht y hy).1,(ht y hy).2.1,fun h => (ht y hy).2.2 (.inl h)⟩) hL
  have h₃ := exp_sum_le (p.energy_le D hΦ he h0 hw
    (fun y hy => ⟨(ht y hy).1,(ht y hy).2.1⟩) hF hr hf)
  have h₄ := p.odds_le hf rk c.P c.H
  rw [cash,if_pos h0]
  refine (combine h₁ h₂ h₃ h₄).trans_eq ?_
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => ?_)
  unfold payments
  rw [cash]
  exact (if_pos (p.ok i hi)).symm

#print axioms factor
end FH.QG.SH.MF
