/- A non-circular extraction of D.16 before constructing D.17′. -/
import FH.R8_DPal
import FH.J40_Final
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U FH.T.U.X FH.R5
open FH.K (dcK)
open FHG (Model Fix3 Par Thr InI Sub Pref prm HC)
open FH.T (pull XF caseOf tDf)
variable {M : Model} {F : Fix3} {T : Tl} {Cs ps Cp sep str k Df0 : ℝ}
  {rk : RankRule} {h : HC} {t : Thr} {e2s s₀ d0 : ℝ}
  {A : PriorPreds} {G : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}
  {Φ : State → ℕ → MPot} {cper cp C : ℝ} {X : Fixd}


theorem before17 [FHGR.U.Item3]
    (hk : KOk P₀ c c.k₀) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hμ : 0 ≤ c.cμ)
    (p : Per (AFu rk X Cp) G P₀ c Φ cper) (hcp : 0 ≤ cp)
    (sup : ∀ k Df0, ∃ D₁ : ℝ, ∀ S D, StateOk P₀ (c.kk k) S →
      OkAt G c k Df0 S D ∧ D₁ ≤ D → (∃ Φ, KQ.Sup S Φ) ∧ FH.F4.PTie S.P cp) :
    ∃ c₀ > 0, ∃ Cq, K.J16 (AFu rk X Cp) P₀ (c.kk k) (OkAt G c k Df0) c₀ Cq := by
  obtain ⟨D₁, hs⟩ := sup k Df0
  obtain ⟨Cb, -, hf⟩ := FH.F4.f8_of (P₀ := P₀)
  let ok := fun S D => OkAt G c k Df0 S D ∧ D₁ ≤ D
  have pot : ∀ S D, StateOk P₀ (c.kk k) S → ok S D → ∃ Φ, KQ.Sup S Φ :=
    fun S D hS ho => (hs S D hS ho).1
  have hf' := hf (c.kk k) ok cp hμ hcp pot (fun S D hS ho => (hs S D hS ho).2) Cb le_rfl
  have hi : KQ.In16 (AFu rk X Cp) P₀ (c.kk k) ok (KQ.GPr G c) Φ cper X.C₁ (|X.C₂| + 129 ^ 2 * |Cp| + 1) Cb := by
    refine ⟨pot, fun _ _ ho => ho.1.meas, ?_, KQ.p4_AFu, hf', ?_, ?_⟩
    · exact fun _ _ _ ho m hd hm hl => ⟨ho.1.g14 m hd hm hl, ho.1.pres⟩
    · exact fun S m hS => gp16_of p.gp S m (fun n => base_ok hk (hS n))
    · obtain ⟨C, m₀, h⟩ := p.pfx
      exact ⟨C, m₀, fun S D hS ho => h S D (base_ok hk hS) ⟨ho.1.g14, ho.1.pres, ho.1.meas⟩⟩
  exact ⟨cper, p.gp.1, max X.C₁ Cb, KQ.j16_tail (D₀ := D₁) (KQ.j16_of h0 h16 p.gp.1.le hi)⟩

end FH.R8
#print axioms FH.R8.before17
