/- A common threshold for all D.17′ estimates.  The caller may specify
   any prior threshold and any permitted shift, strip and separation. -/
import FH.J41_D17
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


lemma same_thr (t : Thr) : t.sup t = t := by simp [Thr.sup]

theorem d17_select [FHGR.U.Item3] {rk₀ : FH.B.RankRule} {e2 : ℝ}
    (model : Physical M) (ord : DT.Mirror.ModelChron M)
    (bc : FHGR.U.W.PartBC rk₀ M) (r : FHGR.U.X.RestG9 (pull (FH.W.rkF rk₀)) M)
    (h28 : G28L (FH.W.rkF rk₀) M h cp e2) (hcp : 0 < cp) (le : e2s ≤ e2)
    (hF : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ)
    (hCs : 0 < Cs) (s0 : 0 ≤ str) (s16 : str ≤ 16)
    (s₀ : ℝ) (t₀ : Thr) :
    ∃ t : Thr, ∀ d0 : ℝ,
      let X := XF F Cs ps
      let rk := FH.W.rkF rk₀
      let G := G14Exact rk M F h e2s (t₀.sup t) s₀ d0
      let c := dcK T F Cs ps Cp sep str
      D17 (AFu rk X Cp) G X.P₀ c Pal := by
  let X := XF F Cs ps
  let rk := FH.W.rkF rk₀
  let c := dcK T F Cs ps Cp sep str
  obtain ⟨ts, hp⟩ := bc.pfx F hF hτ
  obtain ⟨cb, hcb, htie⟩ := model.tie
  obtain ⟨tc, tie⟩ := htie F hF hτ
  obtain ⟨tp, pfx⟩ := selected_pfx bc r.ok r.pbd hF hτ s₀
  obtain ⟨tg, gp⟩ := selected_gp (c := c) (s₀:=s₀) h28 hcp le r.ok hF hτ
    (FHGR.U.W.c11_forms bc r.ok r.pbd).2.1
  obtain ⟨C,hC,hf⟩ := DT.Transfer.bare_uniform _ _ _ X.P₀.hτ (show 0 ≤ c.cμ from hCs.le) hcb
  let δ := DT.Inspect.tiny X.P₀.τ c.cμ cb C
  have hδ : 0 < δ := DT.Inspect.tiny_pos (DT.Inspect.gross_pos X.P₀)
  let t := (ts.sup tc).sup (tp.sup (tg.sup (tDf (1/δ))))
  let T := t₀.sup t
  refine ⟨t,fun d0 => ?_⟩
  let G := G14Exact rk M F h e2s T s₀ d0
  have pd : Per (AFu rk X Cp) G X.P₀ c (selected rk M F h e2s T s₀) cp :=
    ⟨gp T (fun _ hq => hq.right.right.right.left) d0,
      pfx T (fun _ hq => hq.right.right.left) d0 e2s h X.P₀ c⟩
  have bound : 1/δ ≤ T.Df0 := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine d17_proved le_rfl s0 s16 hCs.le pd hcb ?_ hC hf
    (eventual_small (Y:=DT.Mirror.Chron) hδ bound ord) hF.x.g10
  intro k Df0
  have a := eventual_sup (t:=T) (t':=T) (P₀:=X.P₀) (c:=c) (k:=k) (Df0:=Df0)
    (rk:=rk) (M:=M) (F:=F) (h:=h) (e2s:=e2s) (s₀:=s₀) (d0:=d0)
    (fun q hq μ L hL hi => (hp q hq.right.left.left μ L hL hi).2 _ le_rfl)
    (fun q hq => tie q hq.right.left.right)
  rwa [same_thr T] at a

end FH.R8
#print axioms FH.R8.d17_select
