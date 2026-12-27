/-
  Start the recursion with all six faces inherited. Only the count on
  the quarter-faces is needed to bound the number of forbidden slots.
-/
import FH.SH_ASlot
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P : Params} {Pal : Palette} {c : DConst} {a Cm R : ℝ} {Q : Box} {lam : Record}

theorem root_count {δ M : ℝ} (H : Setup Pal P c Q lam a R δ M)
    (hI : InhPorts P Cm a Q lam) (hQ : Near c Q) (hs : 2 * R ≤ Q.s) :
    (lam.acts.length:ℝ) ≤ budget P.B * Q.s^2 - 2 * spend P Q := by
  have h0 : 0 < Q.s := by linarith [H.Rbig]
  have hb : 2 * (P.B:ℝ) ≤ Q.s := by linarith [H.cut]
  have hh := big_of H.hd (by linarith [B8 H.hd]) (by linarith [B8 H.hd]) hQ
  have hl := last_half H.B_pos hb
  have hR : Rok Q lam := ⟨hI.wf,hI.half,fun b h he => by
    have := hI.plane b h (2 ^ lastLevel P.B (Q.s / 2) * 1) (by rw [hl,pow_succ]; omega)
    rw [hl,pt_J,he,sub_self,abs_zero] at this
    exact not_le.mpr (Real.rpow_pos_of_pos h0 _) this⟩
  have hv := acts_len hh hR (X := (Q.s/2)^2 / 100) fun v g _ hg => by
    have hm : emb v ⟨g,0,0,0⟩ ∈ allTiles P.B Q := emb_mem H.B_pos hb v (FH.X.top_mem _ _ g)
    have hw : (emb v ⟨g,0,0,0⟩).width Q = Q.s/2 := by
      rw [emb_width,Tile.width,ch_s]
      simp
    have := (H.raw _ hm (by rw [hw]; linarith)).cnt (by rw [emb_f]; exact hg)
    rwa [hw] at this
  unfold budget spend
  linarith only [hv,sq_nonneg Q.s]

theorem root (H : Setup Pal P c Q lam a R (width Cm Q.s) (budget P.B * Q.s^2))
    (hI : InhPorts P Cm a Q lam) (hQ : Near c Q) (hs : 2 * R ≤ Q.s) :
    Node Pal P c Q lam a R (width Cm Q.s) (budget P.B * Q.s^2) 0 Q lam univ (fun _ => 0) := by
  classical
  have h1 := H.Rbig
  have hw := width_le Cm (show 1 ≤ Q.s by linarith)
  let Y := ∑ T ∈ allTiles P.B Q, |flux P Q lam T|
  refine ⟨⟨Y,0,id,?_⟩, by linarith, rfl, Anchors.root _ _, hI.half,
    fun b hb j hj => hw.trans (hI.plane b hb j hj),
    hI.site.imp fun h he => hw.trans (h he)⟩
  refine {
    near := hQ
    s := by simp
    wf := hI.wf
    foot := fun a ha => ?_
    dep := fun a ha => by rw [half_depth hI.wf ha (hI.half a ha)]; norm_num
    net := hI.net
    par := hI.par
    opp := .inr rfl
    reg := fun g hg => absurd (mem_univ g) hg
    anch := fun g hg => absurd (mem_univ g) hg
    raw := fun T hT _ => ⟨hT,rfl,rfl,rfl,rfl,fun _ => rfl,fun x _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩
    emj := fun T => rfl
    inj := fun T _ T' _ _ _ he => he
    sub := List.filter_sublist
    half := fun a _ hf => absurd (mem_univ _) hf
    planes := fun k hk => ⟨k,hk,rfl⟩
    pne := fun a ha k hk => FH.X.ne_of_sep H.hδ (hw.trans (hI.plane a ha k hk))
    sepG := fun a _ hf => absurd (mem_univ _) hf
    pair := List.pairwise_of_forall fun a b hf => absurd (mem_univ _) hf
    site := List.pairwise_of_forall fun a b hf => absurd (mem_univ _) hf
    slot := fun a _ hf => absurd (mem_univ _) hf
    fl := fun T hT _ => single_le_sum (f := fun T => |flux P Q lam T|) (fun _ _ => abs_nonneg _) hT
    nac := root_count H hI hQ hs
    depE := fun _ _ _ => rfl }
  have := (hI.wf a ha).2.2.2.2 (by rw [hI.half a ha]; simp)
  revert this
  cases a.f <;> simp only [faceFoot] <;> first | exact fun h => h.1 | exact fun h => h

#print axioms root
end FH.QG.SH.A
