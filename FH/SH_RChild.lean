/-
  The regular and raw faces inherited by a child. Raw walls stay
  good at the top by the split criterion. The action-count reserve
  absorbs all the new crossings.
-/
import FH.SH_RLink
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
    {J : ℕ} {f : E12 → ℤ} {N : LE → ℕ → ℕ × ℕ → ℤ}
    {Z : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {w : E12 → ℝ}
    {b : E12 → ZMod 2} {s : (mkD J N b).K → ℝ} {Y : ℝ}
    {m : ℕ} {eq : Fin m ≃ (mkD J N b).K}

set_option maxHeartbeats 1000000 in
theorem Setup.child (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
    (hi : I.Nonempty) (hs : cut P h W r I)
    (S : St Pal P W r J f N Z w Y b s (lK W s eq)) (hsize : (m:ℝ) ≤ A.spend P W)
    (hy : ∀ v, A.Anchors (A.junior I v) (A.anchorsFor u w v) x)
    (h2 : ∀ κ, ∀ a ∈ r.acts, δ ≤ |s κ - a.t|)
    (h3 : ∀ κ κ', κ ≠ κ' → δ ≤ |s κ - s κ'|) (v : V8) :
    Node Pal P c Q lam h x D (ch W v) (rq Pal W r J Z b (lK W s eq) v)
      (A.junior I v) (A.anchorsFor u w v) := by
  classical
  have hb := S.big
  have E := link S I v
  have inhF : ∀ {a}, a ∈ inh W r v → tch v a.f := fun ha => SH.inh_face hb S.rok v ha
  have oI : ∀ {a}, a ∈ inh W r v → a.f ∉ A.junior I v → a.f ∉ I :=
    fun ha h hI => h (A.mem_junior.2 ⟨hI,inhF ha⟩)
  have act : (rq Pal W r J Z b (lK W s eq) v).acts = inh W r v ++ hv (ch W v) (lK W s eq) := rc_acts v
  have cl := child_clock (v := v) S (n.clk hi) Setup.q0 H.qδ H.gap h2 h3
  refine ⟨near_ch H.hd H.hk hb n.near v,by rw [ch_s];linarith [hs.1],
    by rw [ch_s];linarith [n.root,H.size n],?_,S.foot v,S.dep v,?_,?_,E.carry n,?_,hy v,?_,
    fun hv => (cl hv).mono (fun _ _ => trivial),fun hv _ => cl hv⟩
  · refine ⟨S.wf v,fun g hg => ?_,S.net v,S.even v,?_,fun T hT hf => ?_⟩
    · rw [A.anchorsFor]
      split
      next ht =>
        have h' : g ∉ I := fun h' => hg (A.mem_junior.2 ⟨h',ht⟩)
        exact reg_ch hb S.hB S.s2 (mem_IF.2 ht) (n.data.std g h') E.raw
      next ht => exact S.reg v (fun h => ht (mem_IF.1 h))
    · simp only [A.mem_junior,tch]
      refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;>
        exact absurd (h.1.2.symm.trans h.2.2) (by decide)
    · have hm : T ∈ allTiles P.B (ch W v) :=
        Finset.mem_biUnion.2 ⟨0,Finset.mem_range.2 (Nat.succ_pos _),hT⟩
      rw [E.bad hm hf]
      have ht := A.mem_junior.1 hf
      have he : emb v T = A.quarter v T.f := congrArg (emb v) (A.root_tile hT rfl)
      rw [he]
      exact hs.2 v _ ht.2 ht.1
  · intro a ha hf
    rw [act] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact n.half a (mem_inh.1 ha).1 (oI ha hf)
    obtain ⟨κ,i,-,rfl⟩ := new_face hb S.wid S.tim S.isL ha
    rfl
  · unfold FH.X.SiteGap
    rw [act,List.pairwise_append]
    refine ⟨((n.site.sublist (List.filter_sublist (p := fun a => decide (inB (ch W v) a)))).imp_of_mem
      fun {a a'} ha ha' h g1 g2 => h (oI ha g1) (oI ha' g2)),new_pair hb S.wid S.tim eq v
        (fun κ κ' hne j j' h1 h2 _ _ hs => gap_site hb S.wid S.tim hne (h1.symm.trans h2) hs),
        fun a ha a' ha' g1 _ hs => ?_⟩
    obtain ⟨κ,j,-,rfl⟩ := new_face hb S.wid S.tim S.isL ha'
    have ham := (mem_inh.1 ha).1
    exact (inside_new (s := s) hb S.wid n.data.wf ham (n.half _ ham (oI ha g1)) κ j hs).elim
  · intro T hT hf hbad
    rw [← emb_width v T]
    exact n.bad _ (emb_mem S.hB S.s2 v hT) (by rw [emb_f]; exact A.junior_sub I v hf)
      ((E.bad hT hf).1 hbad)
  · rw [act,List.length_append,A.spend_child]
    have a1 : (inh W r v).length ≤ r.acts.length := List.length_filter_le _ _
    have a2 := hv_len (ch W v) (lK W s eq)
    have a3 : (lK W s eq).length = m := by unfold lK lst; simp
    have hh : (((inh W r v).length + (hv (ch W v) (lK W s eq)).length : ℕ) : ℝ) ≤ (r.acts.length + m : ℕ) :=
      by exact_mod_cast (show (inh W r v).length + (hv (ch W v) (lK W s eq)).length ≤ r.acts.length + m by omega)
    push_cast at hh ⊢
    linarith only [n.nac,hsize,hh,A.spend_nn P W]

#print axioms Setup.child
end FH.QG.SH.R
