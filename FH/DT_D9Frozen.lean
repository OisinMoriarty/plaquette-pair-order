/-
D.9 conditional only on the translated temporal checkerboard expectation. The multiscale trace estimate is derived from prefix and open pressure.
-/
import FH.DT_EnergyLaw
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


structure FrozenTests (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m)
    (w : V3_D) (o : Site) (A' C : ℝ) : Prop where
  tile : ∀ j ≤ lastLevel P.B m, let r := rj m j
    let d : ℝ := m
    mix P Φ m w o (cutX m hm (Squares.frozenL r j)) ≤
      er (C * (d^(3*P.δ) * (r/d) * A' + d^2 * r^P.σ)) * Zper P Φ m w

/-- The temporal checkerboard estimate of D.9, on the placement lattices in O. -/
def D9Frozen (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (O : Site → Prop) (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C₁ : ℝ, ∀ C₂ : ℝ, ∃ C d₀ : ℝ, ∀ (S : State) (D : ℝ), SOk P₀ c S →
    SPrior_D A c S D → Tori G14 c S D → ∀ (m : ℕ) (hm : 0 < m), b₀ ∣ m → d₀ ≤ m →
    (m : ℝ) ≤ (1 - c.cgap) * D → ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ 1 / 2 →
    ∀ A' : ℝ, C₁ * V3_D.sq w * (m : ℝ) ^ 3 + (m : ℝ) ^ (2 + S.P.σ) ≤ A' → A' ≤ C₂ * (m : ℝ) ^ 3 →
    lower (S.P.p * (m : ℝ) ^ 3 - A') (Zper S.P (Ψ S) m w) →
    ∀ o : Site, O o → FrozenTests S.P (Ψ S) m hm w o A' C


open Squares

set_option maxHeartbeats 750000 in
theorem tiles_of_frozen
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (hz : EnergyLaw A G14 P₀ c (tor Φp))
    (ff : D9Frozen A G14 P₀ c O (tor Φp)) : D9Tiles A G14 P₀ c O (tor Φp) := by
  obtain ⟨C,hC,M,z⟩ := hz
  obtain ⟨C₃,U,m₁,u⟩ := pu
  obtain ⟨R,hR⟩ := Rows.shape_uniform P₀ c
  obtain ⟨Cpx,m₀,p⟩ := pf
  obtain ⟨Cf,f⟩ := ff
  refine ⟨max (4*|C₃|) Cf,fun C₂ => ?_⟩
  obtain ⟨Cf',df,fr⟩ := f C₂
  let Ct := 1872 * price C U * (2 + Net.geom P₀.σ) * Net.norm
  refine ⟨max Ct Cf',max ((max M (max m₁ (max R m₀)):ℕ):ℝ) df,?_⟩
  intro S D hs pr t m hm hd hb hl w hw A' a1 a2 low o ok
  obtain ⟨hb,hf⟩ := max_le_iff.1 hb
  have k : max M (max m₁ (max R m₀)) ≤ m := by exact_mod_cast hb
  obtain ⟨hM,h₁,hR',h₀⟩ := by simpa only [max_le_iff] using k
  have v : 0 ≤ V3_D.sq w := by unfold V3_D.sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ai : 4*|C₃| * V3_D.sq w * (m:ℝ)^3 + (m:ℝ)^(2 + S.P.σ) ≤ A' :=
    le_trans (by gcongr; exact le_max_left _ _) a1
  have fx := fr S D hs pr t m hm hd hf hl w hw A' (le_trans (by gcongr; exact le_max_right _ _) a1)
    a2 low o ok
  have a : 0 ≤ A' := le_trans (le_add_of_nonneg_of_le (by positivity) (by positivity)) ai
  have ms : MeasT (tor Φp S) m := tor_meas (p S D hs.toStateOk (ho S D hs t) m h₀ hd hl).1.toPotOkM
  have sr := hR m hR' S hs.toStateOk
  have st : Real.sqrt (V3_D.sq ((2:ℝ) • w)) ≤ 1 := by
    rw [sq_smul,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    linarith
  have hU := u S D hs pr t m h₁ hd hm hl _ st
  refine ⟨fun j hj => ?_⟩
  letI : NeZero m := ⟨hm.ne'⟩
  have z₀ := z S D hs pr t m hM hd hl
  have u₀ : Net.Tilt S.P (tor Φp S) m w A' C₃ U := ⟨sr,ms,ai,low,hU⟩
  have tr := Net.trace hd hm hj u₀ hC z₀ o
  have b := fx.tile j hj
  have up := Rows.share_nn sr a j
  have bp := up.trans (Squares.le_base sr a j)
  rw [hs.same.σ] at tr
  exact ⟨tr.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) up)) _),
    b.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right _ _) bp)) _)⟩

theorem d9_frozen [FHGR.U.Item3] {C₁ C₂ : ℝ} (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hk : 0 < P₀.K)
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (d9 : D9Frozen A G14 P₀ c O (tor Φp)) : D9 A G14 P₀ c O (tor Φp) :=
  d9_tiles hk pf ho hμ hA hsup pu (tiles_of_frozen pf ho pu
    (energy_of_volume pf ho (volume_law (Partition.supplies h0 h16 hμ p4 pf hsup ho))) d9)

end FH.DT
#print axioms FH.DT.tiles_of_frozen
#print axioms FH.DT.d9_frozen

