/-
FH.SH_Kid: `nd_child`: the children of one step satisfy the invariant `Nd` again. No axioms, no `sorry`.
-/
import FH.SH_Node
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {Pal : Palette} {P : Params} {c : DConst} {Q₀ : Box} {l₀ : Record} {G : Finset ℝ} {δ Y An M' : ℝ} {e i : ℕ} {W : Box} {r : Record} {I : Finset Face} {u : Face → ℝ} {em : Tile → Tile}
  {J : ℕ} {f : E12 → ℤ} {N : LE → ℕ → ℕ × ℕ → ℤ} {M : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {w : E12 → ℝ} {b : E12 → ZMod 2} {s : (mkD J N b).K → ℝ}
set_option maxHeartbeats 1000000 in
theorem nd_child (hd : D1 P c) (hk : KOk P c c.k₀) (n : Nd Pal P c Q₀ l₀ G δ Y An M' e i W r I u em) {m : ℕ} (eq : Fin m ≃ (mkD J N b).K) (S : St Pal P W r J f N M w Y b s (lK W s eq)) (hi : i + 1 ≤ e)
    (hAn : (1 + 24 * Y) / (W.s / 2) ^ 2 ≤ An) (hY : 0 ≤ Y) (hfit0 : Pal.lo Pal.N ≤ Q₀.len / 2 ^ lastLevel P.B Q₀.s) (hδ0 : 0 < δ) (hδ : δ ≤ Pal.gap)
    (h1 : ∀ κ, ∀ g ∈ G, δ ≤ |s κ - g|) (h2 : ∀ κ, ∀ a ∈ r.acts, δ ≤ |s κ - a.t|) (h3 : ∀ κ κ', κ ≠ κ' → δ ≤ |s κ - s κ'|) (v : V8) :
    Nd Pal P c Q₀ l₀ G δ (100 * Y + 8) An (M' + m) e (i + 1) (ch W v) (rq Pal W r J M b (lK W s eq) v) (IF v ∩ I) (fun g => if g ∈ IF v then u g else uF w v g) (fun T => em (emb v T)) := by
  classical
  have hB := S.hB; have hs := S.s2; have hb := S.big
  have lh : lastLevel P.B W.s = J + 1 := by rw [last_half hB hs, S.hJ]
  have lc : lastLevel P.B (ch W v).s = J := by rw [ch_s]; exact S.hJ.symm
  have s0 : 0 < W.s := by have : (0:ℝ) < P.B := by exact_mod_cast hB
                          linarith
  have hE := S.raw v
  have wa : ∀ e, |w e| ≤ (1 + 24 * Y) / (W.s / 2) ^ 2 := S.dat.u
  have regn : ∀ g ∉ IF v ∩ I, RegFace Pal P (ch W v) (rq Pal W r J M b (lK W s eq) v) g (if g ∈ IF v then u g else uF w v g) := fun g hg => by
    by_cases h : g ∈ IF v
    · rw [if_pos h]; exact reg_ch hb hB hs h (n.reg g fun hI => hg (Finset.mem_inter.2 ⟨h, hI⟩)) hE
    · rw [if_neg h]; exact S.reg v h
  have old : ∀ {a}, a ∈ inh W r v → a ∈ r.acts ∧ a.f ∈ IF v := fun {a} ha => ⟨(mem_inh.1 ha).1, mem_IF.2 (inh_face hb S.rok v ha)⟩
  have nw : ∀ {a}, a ∈ hv (ch W v) (lK W s eq) → ∃ κ : (mkD J N b).K, ∃ j : Fin 2, v = cv κ.1.1 j ∧ a = aK _ W s j κ := fun {a} ha => new_face hb S.wid S.tim S.isL ha
  have nwF : ∀ {a}, a ∈ hv (ch W v) (lK W s eq) → a.f ∉ IF v := fun {a} ha hf => by
    obtain ⟨κ, j, h4, rfl⟩ := nw ha; rw [h4] at hf; exact Fc_not _ _ (mem_IF.1 hf)
  have cpl : ∀ k ≤ 2 ^ J, ∃ k' ≤ 2 ^ (J + 1), tplane (ch W v) J k = tplane W (J + 1) k' := fun k hk => ⟨_, by
      have := Nat.mul_le_mul_left (2 ^ J) (fin2_le v.2.2); rw [pow_succ]; omega, ch_pt v J k⟩
  have oI : ∀ {a}, a ∈ inh W r v → a.f ∉ IF v ∩ I → a.f ∉ I := fun {a} ha h hI => h (Finset.mem_inter.2 ⟨(old ha).2, hI⟩)
  have act : (rq Pal W r J M b (lK W s eq) v).acts = inh W r v ++ hv (ch W v) (lK W s eq) := rc_acts v
  refine ⟨near_ch hd hk hb n.near v, ?_, S.wf v, S.foot v, S.dep v, S.net v, S.even v, .inl ?_, regn, fun g hg => ?_, fun T hT hf => ?_, fun T => ?_, fun T hT T' hT' hf hf' he => ?_, ?_, fun a ha hf => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ch_s, n.s, pow_succ]; field_simp
  · simp only [Finset.mem_inter, mem_IF, tch]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd (h.1.1.symm.trans h.2.1) (by decide)
  · by_cases h : g ∈ IF v
    · rw [if_pos h]; exact n.anch g fun hI => hg (Finset.mem_inter.2 ⟨h, hI⟩)
    · rw [if_neg h]; exact uF_abs (fun e => (wa e).trans hAn) _ _
  · obtain ⟨g1, g2⟩ := Finset.mem_inter.1 hf
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hE T hT g1
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := n.raw _ a0 (a1 ▸ g2)
    refine ⟨b0, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, fun ht => (b5 (a1 ▸ ht)).trans (a5 ht), fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact ((b6 x (by rw [a5 (by rw [h]; rfl)]; exact hx)).1 (a1.trans h)).trans ((a6 x hx).1 h)
    · exact ((b6 x (by rw [a5 (by rw [h]; rfl)]; exact hx)).2 (a1.trans h)).trans ((a6 x hx).2 h)
  · rw [n.emj, emb_j]; ring
  · obtain ⟨g1, g2⟩ := Finset.mem_inter.1 hf; obtain ⟨g1', g2'⟩ := Finset.mem_inter.1 hf'
    have := n.inj _ (emb_mem hB hs v hT) _ (emb_mem hB hs v hT') (by rwa [emb_f]) (by rwa [emb_f]) he
    obtain ⟨-, t1⟩ := mem_allTiles hT; obtain ⟨-, t2⟩ := mem_allTiles hT'
    exact (emb_inj hb (mem_tilesAt_D.1 t1).2 (mem_tilesAt_D.1 t2).2 (mem_IF.1 g1) (mem_IF.1 g1') this).2
  · rw [act, List.filter_append, (List.filter_eq_nil_iff.2 fun a ha => ?_ : (hv (ch W v) (lK W s eq)).filter (fun a => decide (a.f ∈ IF v ∩ I)) = []), List.append_nil]
    · refine List.Sublist.trans ?_ n.sub
      have : (inh W r v).filter (fun a => decide (a.f ∈ IF v ∩ I)) = (inh W r v).filter (fun a => decide (a.f ∈ I)) := List.filter_congr fun a ha => by
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Finset.mem_inter]; exact ⟨fun h => h.2, fun h => ⟨(old ha).2, h⟩⟩
      rw [this]
      exact List.Sublist.filter _ List.filter_sublist
    · simp only [decide_eq_true_eq, Finset.mem_inter]; exact fun h => nwF ha h.1
  · rw [act] at ha
    rcases List.mem_append.1 ha with h | h
    · exact n.half a (old h).1 (oI h hf)
    · obtain ⟨κ, j, -, rfl⟩ := nw h; rfl
  · intro k hk; rw [lc] at hk ⊢
    obtain ⟨k', a1, a2⟩ := cpl k hk
    rw [a2, ← lh]; exact n.planes k' (by rw [lh]; exact a1)
  · intro a ha k hk; rw [lc] at hk ⊢
    obtain ⟨k', a1, a2⟩ := cpl k hk
    rw [a2]
    rw [act] at ha
    rcases List.mem_append.1 ha with h | h
    · rw [← lh]; exact n.pne a (old h).1 k' (by rw [lh]; exact a1)
    · obtain ⟨κ, j, -, rfl⟩ := nw h
      intro hh
      have := gap_plane S.tim κ k'
      rw [show s κ = _ from hh, show (mkD J N b).J = J from rfl, sub_self, abs_zero] at this
      linarith [Pal.hgap]
  · intro a ha hf
    rw [act] at ha; rw [lc]
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨a1, a2⟩ := n.sepG a (old h).1 (oI h hf)
      refine ⟨a1, fun k hk => ?_⟩
      obtain ⟨k', b1, b2⟩ := cpl k hk
      rw [b2, ← lh]; exact a2 k' (by rw [lh]; exact b1)
    · obtain ⟨κ, j, -, rfl⟩ := nw h
      refine ⟨h1 κ, fun k hk => ?_⟩
      obtain ⟨k', b1, b2⟩ := cpl k hk
      rw [b2]; exact hδ.trans (gap_plane S.tim κ k')
  · rw [act, List.pairwise_append]
    refine ⟨((n.pair.sublist (List.filter_sublist (p := fun a => decide (inB (ch W v) a)))).imp_of_mem fun {a a'} ha ha' h g1 g2 => ?_), new_pair hb S.wid S.tim eq v fun κ κ' hne _ _ _ _ _ _ => h3 κ κ' hne, fun a ha a' ha' _ _ => ?_⟩
    · exact h (oI ha g1) (oI ha' g2)
    · obtain ⟨κ, j, -, rfl⟩ := nw ha'
      rw [abs_sub_comm]; exact h2 κ a (old ha).1
  · unfold FH.X.SiteGap
    rw [act, List.pairwise_append]
    refine ⟨((n.site.sublist (List.filter_sublist (p := fun a => decide (inB (ch W v) a)))).imp_of_mem fun {a a'} ha ha' h g1 g2 => ?_), new_pair hb S.wid S.tim eq v fun κ κ' hne j j' h1 h2 _ _ hs => gap_site hb S.wid S.tim hne (h1.symm.trans h2) hs, fun a ha a' ha' g1 _ hs => ?_⟩
    · exact h (oI ha g1) (oI ha' g2)
    · have ha0 := (old ha).1
      have hI := oI ha g1
      obtain ⟨κ, j, hv', rfl⟩ := nw ha'
      have sa := n.slot a ha0 hI
      have hkind := n.half a ha0 hI
      obtain ⟨w1, w2, w3, w4, w5⟩ := n.wf a ha0
      have w4 := (w4 hkind).1; have w5 := w5 (by rw [hkind]; simp)
      by_cases hax : ax a.f = κ.1.1.1
      · -- same axis: the sites are far apart
        exfalso
        have a0 := hb.x 0 (by norm_num); have a1 := hb.x 1 (by norm_num); have b0 := hb.y 0 (by norm_num); have b1 := hb.y 1 (by norm_num)
        simp only [zero_add, one_add_one_eq_two] at a0 a1 b0 b1
        have q1 := px0 W; have q2 := px2 W; have q3 := py0 W; have q4 := py2 W
        have hs' : a.u.x = site W J (lo2 _ κ.1) j := hs
        have j2 := j.2
        have hsx : κ.1.1.1 = 0 → a.u.x.1 = px W 1 - 1 + j := fun h0 => by rw [hs']; unfold site; rw [if_pos (show (lo2 _ κ.1).1.1 = 0 from h0)]
        have hsy : κ.1.1.1 = 1 → a.u.x.2 = py W 1 - 1 + j := fun h0 => by rw [hs']; unfold site; rw [if_neg (show ¬ (lo2 _ κ.1).1.1 = 0 by rw [show (lo2 _ κ.1).1.1 = _ from h0]; decide)]
        rcases f2 κ.1.1.1 with h0 | h0
        · have hsx := hsx h0
          rw [h0] at hax
          cases hf : a.f <;> rw [hf] at hax w5 <;> simp [ax] at hax
          · have := w5.2 hkind; omega
          · have := w5.2 hkind; omega
        · have hsy := hsy h0
          rw [h0] at hax
          cases hf : a.f <;> rw [hf] at hax w5 <;> simp [ax] at hax
          · have := w5.2 hkind; omega
          · have := w5.2 hkind; omega
      · refine slP_gap hfit0 sa ?_ (by rw [show (aK (mkD J N b) W s j κ).f = Fc κ.1.1.1 j from rfl, ax_Fc]; exact hax)
        have hk' : 2 ^ J * (κ.1.1.2.2 : ℕ) + κ.1.2.2 ≤ 2 ^ lastLevel P.B W.s := by rw [lh]; exact (ix_lt κ.1.1.2.2 κ.1.2.2.2).le
        obtain ⟨k', -, b2⟩ := n.planes _ hk'
        refine ⟨k', slot _ κ, S.tim.num κ, ?_, ?_, ?_⟩
        · show (2 * (κ.2 : ℕ) + (κ.1.1.1 : ℕ)) % 2 = ax (Fc κ.1.1.1 j); rw [ax_Fc]; have := κ.1.1.1.2; omega
        · rw [← b2, lh]; exact S.tim.s1 κ
        · rw [← b2, lh]; exact S.tim.s2 κ
  · intro a ha hf
    rw [act] at ha
    rcases List.mem_append.1 ha with h | h
    · exact n.slot a (old h).1 (oI h hf)
    · obtain ⟨κ, j, hv', rfl⟩ := nw h
      have hk' : 2 ^ J * (κ.1.1.2.2 : ℕ) + κ.1.2.2 ≤ 2 ^ lastLevel P.B W.s := by rw [lh]; exact (ix_lt κ.1.1.2.2 κ.1.2.2.2).le
      obtain ⟨k', -, b2⟩ := n.planes _ hk'
      refine ⟨k', slot _ κ, S.tim.num κ, ?_, ?_, ?_⟩
      · show (2 * (κ.2 : ℕ) + (κ.1.1.1 : ℕ)) % 2 = ax (Fc κ.1.1.1 j); rw [ax_Fc]; have := κ.1.1.1.2; omega
      · rw [← b2, lh]; exact S.tim.s1 κ
      · rw [← b2, lh]; exact S.tim.s2 κ
  · intro T hT hTe
    by_cases hf : T.f ∈ IF v
    · obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hE T hT hf
      rw [← (flux_of_raw (P := P) a1 a4 a5 a6).1]
      refine (n.fl _ a0 (by rw [emb_j]; omega)).trans (by linarith)
    · have r1 := (S.reg v hf).r1 T hT rfl
      have hwT : T.width (ch W v) ≤ W.s / 2 := by unfold Tile.width; rw [ch_s]; exact div_le_self (by linarith) (one_le_pow₀ (by norm_num))
      have hw0 : 0 ≤ T.width (ch W v) := by unfold Tile.width; rw [ch_s]; positivity
      have a1 : |uF w v T.f * T.width (ch W v) ^ 2| ≤ 1 + 24 * Y := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (T.width (ch W v)))]
        have := uF_abs wa v T.f
        calc _ ≤ (1 + 24 * Y) / (W.s / 2) ^ 2 * (W.s / 2) ^ 2 := by gcongr
          _ = _ := by field_simp
      have := abs_sub_abs_le_abs_sub (flux P (ch W v) (rq Pal W r J M b (lK W s eq) v) T) (uF w v T.f * T.width (ch W v) ^ 2)
      linarith
  · rw [act, List.length_append]
    have a1 : (inh W r v).length ≤ r.acts.length := List.length_filter_le _ _
    have a2 := hv_len (ch W v) (lK W s eq)
    have a3 : (lK W s eq).length = m := by unfold lK lst; simp
    have : ((inh W r v).length + (hv (ch W v) (lK W s eq)).length : ℕ) ≤ r.acts.length + m := by omega
    have : (((inh W r v).length + (hv (ch W v) (lK W s eq)).length : ℕ) : ℝ) ≤ (r.acts.length + m : ℕ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith [n.nac]
  · intro a ha hf
    obtain ⟨g1, g2⟩ := Finset.mem_inter.1 hf
    rw [act] at ha
    rcases List.mem_append.1 ha with h | h
    · rw [depth_ch hb (mem_IF.1 g1)]; exact n.depE a (old h).1 g2
    · exact absurd g1 (nwF h)
end FH.QG.SH
