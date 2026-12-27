import FH.J41_Input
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


theorem d17_proved [FHGR.U.Item3]
    (hk : KOk P₀ c c.k₀) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hμ : 0 ≤ c.cμ)
    (p : Per (AFu rk X Cp) G P₀ c Φ cper) (hcp : 0 ≤ cp)
    (sup : ∀ k Df0, ∃ D₁ : ℝ, ∀ S D, StateOk P₀ (c.kk k) S →
      OkAt G c k Df0 S D ∧ D₁ ≤ D → (∃ Φ, KQ.Sup S Φ) ∧ FH.F4.PTie S.P cp)
    (hC : 0 < C) (hf : J40.Bare P₀ c.cμ cp C)
    (small : ∃ D₁ : ℝ, ∀ S D, StateOk P₀ c S → Tori G c S D → D₁ ≤ D →
      DT.Mirror.Chron S.Φ ∧ S.P.ε₀ ≤ DT.Inspect.tiny P₀.τ c.cμ cp C)
    (e : P₀.ζ = 1-P₀.θ₁/2) : D17 (AFu rk X Cp) G P₀ c Pal := by
  refine ⟨fun k Df0 _ _ => ?_⟩
  obtain ⟨v,hv,Cq,j16⟩ := before17 (k:=k) (Df0:=Df0) hk h0 h16 hμ p hcp sup
  refine J40.d17 (rk:=rk) (X₀:=X) (Cp:=Cp) hcp hμ h0 h16 KQ.p4_AFu
    (fun _ _ h => h) (fun _ _ h w => ⟨⟨h,w.meas⟩,w.pres⟩) ?_ ?_ hC hf hv j16 e
  · intro R w
    obtain ⟨D₁,H⟩ := sup k Df0
    exact (R.top.eventually_ge_atTop D₁).mono fun n h => H _ _ (R.ok n) ⟨w n,h⟩
  · intro R w
    obtain ⟨D₁,H⟩ := small
    exact (R.top.eventually_ge_atTop D₁).mono fun n h =>
      H _ _ (base_ok hk (R.ok n)) (w n).g14 h

end FH.R8
#print axioms FH.R8.d17_proved
