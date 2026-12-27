/-
D.9 unrestricted moments from only the mean trace and the temporal bad-tile bound.
-/
import FH.DT_RowMix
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

structure Moments2 (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m)
    (w : V3_D) (o : Site) (A' C : ℝ) : Prop where
  tile : ∀ j ≤ lastLevel P.B m, let r := rj m j
    let d : ℝ := m
    mix P Φ m w o (cutX m hm (trL P r j)) ≤
      er (C * (r/d * A' + d^2 * r^P.σ)) * Zper P Φ m w ∧
    mix P Φ m w o (cutX m hm (btL P r j)) ≤
      er (C * (d^(3*P.δ) * (r/d) * A' + d^2 * r^P.σ)) * Zper P Φ m w

/-- The trace and temporal tile estimates of D.9, on the placement lattices in O. -/
def D9Two (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (O : Site → Prop) (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C₁ : ℝ, ∀ C₂ : ℝ, ∃ C d₀ : ℝ, ∀ (S : State) (D : ℝ), SOk P₀ c S →
    SPrior_D A c S D → Tori G14 c S D → ∀ (m : ℕ) (hm : 0 < m), b₀ ∣ m → d₀ ≤ m →
    (m : ℝ) ≤ (1 - c.cgap) * D → ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ 1 / 2 →
    ∀ A' : ℝ, C₁ * V3_D.sq w * (m : ℝ) ^ 3 + (m : ℝ) ^ (2 + S.P.σ) ≤ A' → A' ≤ C₂ * (m : ℝ) ^ 3 →
    lower (S.P.p * (m : ℝ) ^ 3 - A') (Zper S.P (Ψ S) m w) →
    ∀ o : Site, O o → Moments2 S.P (Ψ S) m hm w o A' C

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}

variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}


variable {rk : RankRule} {X : Fixd} {Cp : ℝ}

set_option maxHeartbeats 750000 in
theorem d9_three_of_two
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (d9 : D9Two A G14 P₀ c O (tor Φp)) : D9Three A G14 P₀ c O (tor Φp) := by
  obtain ⟨B,H,M,z⟩ := crowd_law pf ho hμ hA hsup pu
  obtain ⟨C₁,d9⟩ := d9
  obtain ⟨R,hR⟩ := Rows.shape_uniform P₀ c
  obtain ⟨Cpx,m₀,p⟩ := pf
  refine ⟨max 0 (max B C₁),fun C₂ => ?_⟩
  obtain ⟨C,d₀,h⟩ := d9 C₂
  refine ⟨max C (Rows.coef P₀.h₀ C H),max d₀ (max M (max R m₀):ℕ),?_⟩
  intro S D hs pr t m hm hd hb hl w hw A' a1 a2 low o ok
  obtain ⟨hb,hb'⟩ := max_le_iff.1 hb
  have k : max M (max R m₀) ≤ m := by exact_mod_cast hb'
  obtain ⟨hM,hR',h₀⟩ := by simpa only [max_le_iff] using k
  have v : 0 ≤ V3_D.sq w := by unfold V3_D.sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a : 0 ≤ A' := le_trans (le_add_of_nonneg_of_le (by positivity) (by positivity)) a1
  have u : B ≤ max 0 (max B C₁) := le_max_of_le_right (le_max_left _ _)
  have v' : C₁ ≤ max 0 (max B C₁) := le_max_of_le_right (le_max_right _ _)
  have q := h S D hs pr t m hm hd hb hl w hw A' (le_trans (by gcongr) a1) a2 low o ok
  have g := z S D hs pr t m hm hd hM hl w hw A' (le_trans (by gcongr) a1) low
  have e := le_max_left C (Rows.coef P₀.h₀ C H)
  have f := le_max_right C (Rows.coef P₀.h₀ C H)
  have ms : MeasT (tor Φp S) m := tor_meas (p S D hs.toStateOk (ho S D hs t) m h₀ hd hl).1.toPotOkM
  have sr := hR m hR' S hs.toStateOk
  refine ⟨fun j hj => ?_⟩
  obtain ⟨t,b⟩ := q.tile j hj
  have s := Rows.bs_mix (C:=C) (o:=o) (hm:=hm) sr hd ms hj a (fun k h => (q.tile k h).1) g
  rw [hs.same.h₀] at s
  dsimp only [Rows.spill,rj] at *
  refine ⟨t.trans ?_,b.trans ?_,s.trans ?_⟩ <;> gcongr

/-- All six bounds of D.9 from the two remaining tile estimates, on every required translate. -/
theorem d9_two (hk : 0 < P₀.K)
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (d9 : D9Two A G14 P₀ c O (tor Φp)) : D9 A G14 P₀ c O (tor Φp) :=
  d9_three hk pf ho hμ hA hsup pu (d9_three_of_two pf ho hμ hA hsup pu d9)
end FH.DT
#print axioms FH.DT.d9_three_of_two
#print axioms FH.DT.d9_two

