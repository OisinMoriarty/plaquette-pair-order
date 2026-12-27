/-
D.9 for the genuine torus law now requires only the three tile estimates.
-/
import FH.DT_CrowdLaw
import FH.DT_Four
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

structure Moments3 (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m)
    (w : V3_D) (o : Site) (A' C : ℝ) : Prop where
  tile : ∀ j ≤ lastLevel P.B m, let r := rj m j
    let d : ℝ := m
    mix P Φ m w o (cutX m hm (trL P r j)) ≤
      er (C * (r/d * A' + d^2 * r^P.σ)) * Zper P Φ m w ∧
    mix P Φ m w o (cutX m hm (btL P r j)) ≤
      er (C * (d^(3*P.δ) * (r/d) * A' + d^2 * r^P.σ)) * Zper P Φ m w ∧
    mix P Φ m w o (cutX m hm (bsL P r j)) ≤
      er (C * (1 + Real.log d)^2 * (d^(3*P.δ) * (r/d) * A' + d^(2+5*P.σ))) * Zper P Φ m w

/-- The three tile estimates of D.9, on the placement lattices in O. -/
def D9Three (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (O : Site → Prop) (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C₁ : ℝ, ∀ C₂ : ℝ, ∃ C d₀ : ℝ, ∀ (S : State) (D : ℝ), SOk P₀ c S →
    SPrior_D A c S D → Tori G14 c S D → ∀ (m : ℕ) (hm : 0 < m), b₀ ∣ m → d₀ ≤ m →
    (m : ℝ) ≤ (1 - c.cgap) * D → ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ 1 / 2 →
    ∀ A' : ℝ, C₁ * V3_D.sq w * (m : ℝ) ^ 3 + (m : ℝ) ^ (2 + S.P.σ) ≤ A' → A' ≤ C₂ * (m : ℝ) ^ 3 →
    lower (S.P.p * (m : ℝ) ^ 3 - A') (Zper S.P (Ψ S) m w) →
    ∀ o : Site, O o → Moments3 S.P (Ψ S) m hm w o A' C

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}

variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}


variable {rk : RankRule} {X : Fixd} {Cp : ℝ}

/-- D.9 cell-crowding moment, for all sufficiently large periods. The pressure tie in hsup
is used only where m ≤ exp(Λ²). The actual prefix comparison is needed in both ranges. -/
theorem crowd_law
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp)) :
    ∃ C₁ C : ℝ, ∃ M : ℕ, ∀ (S : State) (D : ℝ), SOk P₀ c S →
      SPrior_D A c S D → Tori G14 c S D → ∀ (m : ℕ), 0 < m → b₀ ∣ m → M ≤ m →
      (m:ℝ) ≤ (1-c.cgap)*D → ∀ b : V3_D, Real.sqrt (V3_D.sq b) ≤ 1/2 →
      ∀ A' : ℝ, C₁ * V3_D.sq b * (m:ℝ)^3 + (m:ℝ)^(2+S.P.σ) ≤ A' →
      lower (S.P.p*(m:ℝ)^3-A') (Zper S.P (tor Φp S) m b) →
      ZperF S.P (tor Φp S) m b (crowdX S.P m) ≤
        er (C*(m:ℝ)^(2*S.P.δ)*A') * Zper S.P (tor Φp S) m b := by
  obtain ⟨cp,hcp,D₁,f⟩ := hsup
  obtain ⟨N,hN⟩ := exists_nat_gt D₁
  obtain ⟨R,hR⟩ := Charge.rates_uniform P₀ c
  obtain ⟨Cpx,m₀,p⟩ := pf
  obtain ⟨U,_,k⟩ := Charge.charge P₀ hcp hμ hA Cpx
  obtain ⟨C₃,C,m₁,d⟩ := pu
  refine ⟨4*|C₃|,8*(|C|+|U|+118),max N (max R (max m₀ m₁)),?_⟩
  intro S D hs pr t m hm hd hb hl b hw A' a low
  obtain ⟨hb,hb',h₀,h₁⟩ := by simpa only [max_le_iff] using hb
  have md : (m:ℝ) ≤ D := by
    obtain ⟨hg,hg'⟩ := hs.d1.gap
    have d : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hl) (by linarith)
    linarith [mul_pos hg d]
  have d₁ := (f S D hs pr t (hN.le.trans (le_trans (by exact_mod_cast hb) md))).2
  have px : Charge.Prefix S m Cpx (Φp S m) := p S D hs.toStateOk (ho S D hs t) m h₀ hd hl
  have kb : Charge.KBound S.P m (Φp S m) U := by
    intro lam n ts ev hl' ht he
    exact k hs pr d₁ hm hd hl px hl' ht he
  have hz := Charge.zero_exp hd hm hs.exp.σpos px.1 kb (hR m hb' S hs.toStateOk)
  have st : Real.sqrt (V3_D.sq ((2:ℝ) • b)) ≤ 1 := by
    rw [sq_smul,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    linarith
  exact Charge.crowd_bound (tor_meas px.1.toPotOkM) hm hs.exp.σpos a low
    (d S D hs pr t m h₁ hd hm hl _ st) hz


theorem d9_four_of_three
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (d9 : D9Three A G14 P₀ c O (tor Φp)) : D9Four A G14 P₀ c O (tor Φp) := by
  obtain ⟨B,H,M,z⟩ := crowd_law pf ho hμ hA hsup pu
  obtain ⟨C₁,d9⟩ := d9
  refine ⟨max 0 (max B C₁),fun C₂ => ?_⟩
  obtain ⟨C,d₀,h⟩ := d9 C₂
  refine ⟨max C H,max d₀ M,fun S D hs pr t m hm hd hb hl w hw A' a1 a2 low o ok => ?_⟩
  obtain ⟨hb,hb'⟩ := max_le_iff.1 hb
  have v : 0 ≤ V3_D.sq w := by unfold V3_D.sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sig := hs.exp.σpos
  have a : 0 ≤ A' := le_trans (le_add_of_nonneg_of_le (by positivity) (by positivity)) a1
  have u : B ≤ max 0 (max B C₁) := le_max_of_le_right (le_max_left _ _)
  have v' : C₁ ≤ max 0 (max B C₁) := le_max_of_le_right (le_max_right _ _)
  have q := h S D hs pr t m hm hd hb hl w hw A' (le_trans (by gcongr) a1) a2 low o ok
  have g := z S D hs pr t m hm hd (by exact_mod_cast hb') hl w hw A' (le_trans (by gcongr) a1) low
  have e := le_max_left C H
  have f := le_max_right C H
  refine ⟨g.trans (by gcongr),fun j hj => ?_⟩
  obtain ⟨t,b,s⟩ := q.tile j hj
  dsimp only [rj] at *
  refine ⟨t.trans ?_,b.trans ?_,s.trans ?_⟩ <;> gcongr

/-- Reduction of D.9 to the three tile estimates, in every required placement lattice. -/
theorem d9_three (hk : 0 < P₀.K)
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (d9 : D9Three A G14 P₀ c O (tor Φp)) : D9 A G14 P₀ c O (tor Φp) :=
  d9_four hk pf ho (d9_four_of_three pf ho hμ hA hsup pu d9)
end FH.DT
#print axioms FH.DT.crowd_law
#print axioms FH.DT.d9_three
