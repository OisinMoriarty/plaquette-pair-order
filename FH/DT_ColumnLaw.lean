/-
A single smallness threshold for D.9, chosen before the torus or its common starting scale. The chronological condition is only for the state potential, proved for the physical prefB model.
-/
import FH.DT_AnchorPressure
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}
variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}
variable {rk : RankRule} {X : Fixd} {Cp : ℝ}


def D9Tail (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (δ : ℝ) : Prop :=
  ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
    D₁ ≤ D → Mirror.Chron S.Φ ∧ S.P.ε₀ ≤ δ

def D9Price (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (cp : ℝ) : Prop :=
  ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
    D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp

theorem column_law [FHGR.U.Item3] (P₀ : Params) {cμ cp : ℝ} (hμ : 0 ≤ cμ) (hcp : 0 ≤ cp) :
    ∃ δ > 0, ∀ {A G14 c Φp}, DConst.cμ c = cμ → Partition.Supplies A G14 P₀ c Φp →
      D9Price A G14 P₀ c cp → D9Tail A G14 P₀ c δ → ColumnLaw A G14 P₀ c (tor Φp) := by
  obtain ⟨C,hC,hf⟩ := Transfer.bare_uniform _ _ _ P₀.hτ hμ hcp
  have g := Inspect.gross_pos P₀
  refine ⟨Inspect.tiny P₀.τ cμ cp C,Inspect.tiny_pos g,?_⟩
  intro A G14 c Φp eq sup pr ta
  subst cμ
  obtain ⟨D₀,q,e,_,he,h0,m₀,a⟩ := sup
  obtain ⟨D₁,p⟩ := pr
  obtain ⟨D₂,s⟩ := ta
  obtain ⟨M,hM⟩ := exists_nat_gt (max D₁ D₂)
  refine ⟨Anchor.payment P₀.τ C e D₀ P₀.σ,Inspect.net P₀.τ/64,
    div_pos (Inspect.net_pos g) (by norm_num),8,max m₀ M,?_⟩
  intro S D hs pri ht m _ hm hd ml t h i r l
  obtain ⟨hm',hm''⟩ := max_le_iff.1 hm
  have m2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd (NeZero.pos _) hd)
  have md : (m:ℝ) ≤ D := by
    obtain ⟨hg,hg'⟩ := hs.d1.gap
    have z : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) ml) (by linarith)
    linarith [mul_pos hg z]
  have aD := hM.le.trans ((show (M:ℝ) ≤ m by exact_mod_cast hm'').trans md)
  obtain ⟨dp,dt⟩ := max_le_iff.1 aD
  obtain ⟨⟨Φ,u⟩,tie⟩ := p S D hs pri ht dp
  obtain ⟨ch,tiny⟩ := s S D hs pri ht dt
  have ok : F4.POk S.P P₀.τ c.cμ cp := ⟨hs.same.τ,hs.eps,hs.mu,hs.nu,tie⟩
  have b : Transfer.Bare S.P S.Φ C := u.1.symm ▸ hf S.P ok Φ u.2
  rw [← hs.same.σ]
  exact Anchor.column hd m2 (a S D hs pri ht m hm' hd (NeZero.pos _) ml)
    ok ch b hC.le h0 he hs.exp.σpos tiny h r l

end FH.DT
#print axioms FH.DT.column_law

