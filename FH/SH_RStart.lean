/-
  Start at a raw cell. The size condition forces the first split,
  so the initial opposite face is never used at a terminal.
-/
import FH.SH_RReserve
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

variable {C m : ℝ}

theorem split_first (H : Setup Pal P c Q lam h δ x D) (hbig : 3 * D ≤ W.s)
    (hb : ∀ T ∈ allTiles P.B W, T.f ∈ I → Bad P h W r T → T.width W ≤ D) :
    cut P h W r I := by
  have hd := H.largeD
  have hp := B8 H.hd
  have hs : 2 * (P.B:ℝ) ≤ W.s := by linarith
  refine ⟨hs,fun v f _ hf hg => ?_⟩
  have hq : A.quarter v f ∈ allTiles P.B W := emb_mem H.B_pos hs v (FH.X.top_mem _ _ _)
  have hw := hb _ hq (by rw [A.quarter,emb_f]; exact hf) hg
  rw [A.quarter,emb_width,Tile.width,ch_s] at hw
  norm_num at hw
  linarith

theorem start (H : Setup Pal P c Q lam h δ x D) (hbig : 3 * D ≤ W.s)
    (hw : W.s ≤ Q.s) (hE : ExpOk P) (hm : m ≤ 2) (h2 : test2 P ⟨m,0,0,0⟩ Q lam)
    (h3 : test3 P Q lam) (hraw : RawFrom P.B Q lam W r I) (hr : RawBox Pal P h W r I u)
    (sep : FH.X.SepC Pal P C Q lam W r I) (hu : ∀ f ∉ I, |u f| ≤ x)
    (hn : Near c W) (hc : qAp P Q.s ≤ Q.s ^ (-C))
    (hb : ∀ T ∈ allTiles P.B W, T.f ∈ I → Bad P h W r T → T.width W ≤ D) :
    Node Pal P c Q lam h x D W r I u := by
  have hs : (P.B:ℝ) ≤ W.s := by linarith [H.largeD,B8 H.hd]
  have hq : 0 < Q.s := by linarith [B8 H.hd]
  refine ⟨hn,hs,hw,hr,?_,?_,sep.stdHalf,sep.site,hraw,hb,?_,reserve H hs hw hE hm h2 hraw hr sep hu hn,
    fun _ => root_clock hq h3 hraw hr.wf sep hc,fun _ hh => (hh (split_first H hbig hb)).elim⟩
  · intro a ha
    by_cases hk : a.kind = .added
    · exact sep.foot a (is_added ha hk)
    have he := (hr.wf a ha).2.2.2.2 hk
    cases hf : a.f <;> rw [hf] at he <;> first | exact he.1 | exact he
  · intro a ha
    cases hk : a.kind
    · rw [half_depth hr.wf ha hk]; norm_num
    · exact sep.caps _ ha hk
    · exact (sep.near a (is_added ha hk)).2.trans (by norm_num)
  · refine ⟨fun f hf => (hu f hf).trans (le_mul_of_one_le_left H.x0.le ?_),
      fun f hf _ => (hu f hf).trans (le_mul_of_one_le_left H.x0.le (A.θ_one I))⟩
    linarith [A.θ_one I]

#print axioms start
end FH.QG.SH.R
