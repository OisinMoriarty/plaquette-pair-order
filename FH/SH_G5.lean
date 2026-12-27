/-
FH.SH_G5: **one step of the grid for a prescribed field, with gluing** (`stepV`), from FH.SH_Step. No axioms, no `sorry`.
-/
import FH.SH_G4
import FH.SH_Step
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
theorem me_mul (a : ℝ) (g : K3 → Face → ℝ) : ∀ m κ f j k, me (fun k f => a * g k f) m κ f j k = a * me g m κ f j k
  | 0, κ, f, _, _ => rfl
  | m + 1, κ, f, 0, k => by simp only [me, me_mul a g m]; rw [← Finset.mul_sum]; ring
  | m + 1, κ, f, j + 1, k => by simp only [me, me_mul a g m]
variable {Pal : Palette} {P₀ : Params} {c : DConst} {Q₀ : Box} {l₀ : Record} {G : Finset ℝ} {δ a Y An M' : ℝ} {gg : K3 → Face → ℝ} {e i : ℕ} {κ₀ : K3} {W : Box} {r : Record} {I : Finset Face} {u : Face → ℝ} {em : Tile → Tile}
theorem NdV.mono {P : Params} {M'' : ℝ} (n : NdV Pal P c Q₀ l₀ G δ a gg Y An M' e i κ₀ W r I u em) (h : M' ≤ M'') : NdV Pal P c Q₀ l₀ G δ a gg Y An M'' e i κ₀ W r I u em := { n with nac := n.nac.trans h }
set_option maxHeartbeats 1000000 in
theorem stepV {S : State} (hS : MOk P₀ c S) (hE : Supp S.Φ) (hKO : KOk S.P c c.k₀) (hfit : Pal.Fits S.P.B) (hnum : 2 * (S.P.B ^ 2 + 16) ≤ Pal.N) (hg : NbF gg e) (hgb : ∀ k, In e k → ∑ f, gg k f = 0) (hag : ∀ k f, |a * gg k f| ≤ 1 / 128) (n : NdV Pal S.P c Q₀ l₀ G δ a gg Y An M' e i κ₀ W r I u em) (hi : i + 1 ≤ e)
    (hs : 2 * (S.P.B : ℝ) ≤ W.s) (hfit0 : Pal.lo Pal.N ≤ Q₀.len / 2 ^ lastLevel S.P.B Q₀.s) (hAn : (1 + 24 * Y) / (W.s / 2) ^ 2 ≤ An) (hY : 0 ≤ Y) (hsm : (1 + 24 * Y) / (W.s / 2) ^ 2 ≤ 1 / 128)
    (hδ0 : 0 < δ) (hδ : δ ≤ Pal.gap) (hcap : 4 * δ * ((G.card : ℝ) + M' + 8 * ((S.P.B : ℝ) ^ 2 + 8) * W.s ^ 2 + 1) ≤ Pal.len) {ext : Ext} (he : ext.ok W r) (x : V8 → ℝ)
    (hx : ∀ v r' u', NdV Pal S.P c Q₀ l₀ G δ a gg (100 * Y + 8) An (M' + 8 * ((S.P.B : ℝ) ^ 2 + 8) * W.s ^ 2) e (i + 1) (ck κ₀ v) (ch W v) r' (IF v ∩ I) u' (fun T => em (emb v T)) → lower (x v) (Zfree S 0 .open_ (ch W v) r')) :
    lower (∑ v, x v - (288 * W.s ^ 2 + 8 * ((S.P.B : ℝ) ^ 2 + 8) * W.s ^ 2 * (|Real.log (S.P.τ / 2)| + |Real.log δ|))) (Zfree S 0 ext W r) := by
  classical
  have hd := hS.d1
  have b8 := B8 hd
  have hBp : 0 < S.P.B := by have : (0:ℝ) < S.P.B := by linarith
                             exact_mod_cast this
  have hN := n.near
  have s0 : 0 < W.s := by linarith
  have hb := big_of hd (by linarith) (by linarith) hN
  set J := lastLevel S.P.B (W.s / 2) with hJ
  have hl : lastLevel S.P.B W.s = J + 1 := last_half hBp hs
  have hr := wr_of hd hs hN hJ
  have hR : Rg W r := ⟨n.wf, n.foot, n.dep, fun a ha => by
    have := n.pne a ha (2 ^ J * 1) (by rw [hl, pow_succ]; omega)
    rwa [hl, pt_J] at this, by
    have h1 := hr.len; have h2 := hr.lo
    have : W.len / 2 ^ (J + 1) ≤ W.len := div_le_self W.hlen.le (one_le_pow₀ (by norm_num))
    linarith⟩
  have me1 : e - i = e - (i + 1) + 1 := by omega
  have hsum : i + 1 + (e - (i + 1)) = e := by omega
  have t0m : ∀ g : Face, (⟨g, 0, 0, 0⟩ : Tile) ∈ allTiles S.P.B (ch W (0, 0, 0)) := fun g => Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), mem_tilesAt_D.2 ⟨rfl, by norm_num, by norm_num⟩⟩
  obtain ⟨f, N, M, w, D⟩ := dataV (P := S.P) hb hR s0 n.net (Y := Y) (t := tI a gg (e - (i + 1)) κ₀) (τ := fun v f => a * me gg (e - (i + 1)) (ck κ₀ v) f 0 (0, 0))
    (fun x j k => by unfold tI; rw [me_add, ← Finset.mul_sum]; ring)
    (fun v => by
      have h0 := me_bal hg hgb (e - (i + 1)) (i + 1) (ck κ₀ v) hsum (n.idx.ck v)
      have hu : ∀ g, ¬ tch v g → uF (fun x => tI a gg (e - (i + 1)) κ₀ x 0 (0, 0)) v g = a * me gg (e - (i + 1)) (ck κ₀ v) g 0 (0, 0) := fun g hh => by
        have := uF_tI hg hsum n.idx v hh 0 (0, 0) (a := a) (fun _ => 0)
        have z : uF (fun _ => (0:ℝ)) v g = 0 := by cases g <;> simp [uF]
        rw [z, add_zero] at this; rw [← this]; congr 1; funext x; ring
      have h0 := congrArg (a * ·) h0
      simp only [sF, mul_add, mul_zero] at h0
      have e1 := hu .x1lo; have e2 := hu .x1hi; have e3 := hu .x2lo; have e4 := hu .x2hi; have e5 := hu .tlo; have e6 := hu .thi
      simp only [uF, tch] at e1 e2 e3 e4 e5 e6
      unfold out fx fy ft
      beta_reduce
      rcases f2 v.1 with h1 | h1 <;> rcases f2 v.2.1 with h2 | h2 <;> rcases f2 v.2.2 with h3 | h3 <;> simp only [h1, h2, h3, if_true, if_false, if_neg (show ¬ (1 : Fin 2) = 0 by decide), not_true, zero_ne_one, one_ne_zero, not_false_eq_true, forall_true_left, IsEmpty.forall_iff] at e1 e2 e3 e4 e5 e6 ⊢ <;> linarith)
    (fun v g hgt => by
      have m1 : (⟨g, 0, 0, 0⟩ : Tile) ∈ allTiles S.P.B (ch W v) := Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), mem_tilesAt_D.2 ⟨rfl, by norm_num, by norm_num⟩⟩
      have h1 := n.fl _ (emb_mem hBp hs v m1) (by rw [emb_j]; simp only; omega)
      have h2 := me_emb (g := gg) (e - (i + 1)) κ₀ (v := v) (T := ⟨g, 0, 0, 0⟩) hgt (by norm_num) (by norm_num)
      rw [emb_f, me1, h2, emb_width] at h1
      have h3 : (⟨g, 0, 0, 0⟩ : Tile).width (ch W v) = W.s / 2 := by unfold Tile.width; rw [ch_s, pow_zero, div_one]
      rw [h3] at h1; exact h1) J
  have us : UsV S.P (tI a gg (e - (i + 1)) κ₀) w := fun j k x => by
    have h1 := (D.u x).trans hsm
    have h2 := me_bd (g := fun k f => a * gg k f) hag (e - (i + 1)) (ck κ₀ (es 0 x)) (hiF x.1) j k
    rw [me_mul] at h2
    have h3 : 0 ≤ 1 / (4 * (S.P.B : ℝ) ^ 2) := by positivity
    refine (abs_add_le _ _).trans ?_
    unfold tI; linarith
  obtain ⟨b, hbp⟩ := par8 (demp W r) (demp_zero hb hR n.par)
  have cK := cardKV hr D us b
  have hcnt := cnt_ofV hd hr hb D us
  let A : Finset ℝ := G ∪ (r.acts.map fun b => b.t).toFinset
  have hA : (A.card : ℝ) ≤ G.card + M' := by
    have a1 := List.toFinset_card_le (r.acts.map fun b => b.t); rw [List.length_map] at a1
    have a2 := Finset.card_union_le G (r.acts.map fun b => b.t).toFinset
    have : (A.card : ℝ) ≤ ((G.card + r.acts.length : ℕ) : ℝ) := by exact_mod_cast a2.trans (by omega)
    push_cast at this; linarith [n.nac]
  obtain ⟨eq, α, ht⟩ := times' (Pal := Pal) (D := mkD J N b) rfl hr hfit (slot_ofV hr D us b hnum) A hδ0 (le_trans (by gcongr) hcap)
  set Sl : Set (Fin (Fintype.card (mkD J N b).K) → ℝ) := Set.univ.pi fun i => Set.Icc (α i) (α i + δ) with hSl
  let e1 : Fin (Fintype.card (mkD J N b).K) → FreeEvent := fun i => evK (mkD J N b) W (eq i)
  have eL : ∀ t : Fin (Fintype.card (mkD J N b).K) → ℝ, lK W (fun κ => t (eq.symm κ)) eq = lst t e1 := fun t => by
    unfold lK; congr 1; funext i; beta_reduce; rw [Equiv.symm_apply_apply]
  have st : ∀ t ∈ Sl, StV Pal S.P W r J f N M (tI a gg (e - (i + 1)) κ₀) w Y b (fun κ => t (eq.symm κ)) (lK W (fun κ => t (eq.symm κ)) eq) := fun t h =>
    ⟨hb, hR, hr.wid, hBp, hs, hJ, D, hbp, (ht t h).2.1, lK_isL eq, hcnt⟩
  have hU : ∀ b' ∈ r.acts, b'.u.x ∈ W.sites ∧ W.t0 < b'.t ∧ b'.t < W.t1 ∧ b'.t ≠ pt W 1 := fun b' hb' => ⟨(n.wf b' hb').1, (n.wf b' hb').2.1, (n.wf b' hb').2.2.1, hR.tm b' hb'⟩
  have τ0 := S.P.hτ
  have Gl := glue (two hb) hS.pot hS.meas hE (wm := mW' Pal W J M b) hU he e1 (fun i => ok_ev hb hr.wid (eq i).1.2.1.2 (List.get_mem _ (eq i).2)) (Sl := Sl) (MeasurableSet.univ_pi fun i => measurableSet_Icc)
    (fun t h => ⟨(ht t h).1, fun i => by
      have l := (ht t h).2.1.lay (eq i)
      simp only [Equiv.symm_apply_apply] at l
      have T0 := pt0 W; have T1 := pt1 W; have T2 := pt2 W; have hq := W.hlen; have T3 : W.t1 = W.t0 + W.len := rfl
      refine ⟨?_, ?_, ?_, cr_ev hb hr.wid (eq i).1.2.1.2 _ l⟩ <;> rcases f2 (eq i).1.1.2.2 with h | h <;> rw [h] at l <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at l
      · linarith
      · linarith
      · linarith
      · linarith
      · exact l.2.ne
      · exact l.1.ne'⟩)
    (A := S.P.τ / 2) (by positivity) (fun i t => (ampz _ _ rfl).ge) x (fun t h v _ => by
      have nn := (nd_childV hd hKO hg n eq (st t h) hi hAn hY hfit0 hδ0 hδ (fun κ g hg => (ht t h).2.2.1 κ g (Finset.mem_union_left _ hg))
        (fun κ a ha => (ht t h).2.2.1 κ a.t (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)))) (ht t h).2.2.2 v).mono (add_le_add_left cK M')
      have := hx v _ _ nn
      rwa [eL] at this)
  have vS : volume Sl = er (δ ^ (Fintype.card (mkD J N b).K)) := by
    rw [hSl, volume_pi_pi]; simp [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_pow hδ0.le]
  rw [vS, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at Gl
  refine low_of (le_trans (ENNReal.ofReal_le_ofReal ?_) Gl)
  have p1 : (S.P.τ / 2) ^ (Fintype.card (mkD J N b).K) = Real.exp ((Fintype.card (mkD J N b).K) * Real.log (S.P.τ / 2)) := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have p2 : δ ^ (Fintype.card (mkD J N b).K) = Real.exp ((Fintype.card (mkD J N b).K) * Real.log δ) := by rw [Real.exp_nat_mul, Real.exp_log hδ0]
  rw [p1, p2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have bd := bd_sum hd hKO hb hN hs
  have ε1 := hS.pot.small; have ε0 := hS.eps
  have bn : (0 : ℝ) ≤ ((∑ v, (bdC (ch W v)).card : ℕ) : ℝ) := Nat.cast_nonneg _
  have be : ((∑ v, (bdC (ch W v)).card : ℕ) : ℝ) * S.P.ε₀ ≤ 144 * W.s ^ 2 := by
    calc _ ≤ 144 * W.s ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have k0 : (0 : ℝ) ≤ Fintype.card (mkD J N b).K := Nat.cast_nonneg _
  have t1 : -((Fintype.card (mkD J N b).K : ℝ) * |Real.log (S.P.τ / 2)|) ≤ (Fintype.card (mkD J N b).K : ℝ) * Real.log (S.P.τ / 2) := by rw [← mul_neg]; gcongr; exact neg_abs_le _
  have t2 : -((Fintype.card (mkD J N b).K : ℝ) * |Real.log δ|) ≤ (Fintype.card (mkD J N b).K : ℝ) * Real.log δ := by rw [← mul_neg]; gcongr; exact neg_abs_le _
  have t3 : (Fintype.card (mkD J N b).K : ℝ) * (|Real.log (S.P.τ / 2)| + |Real.log δ|) ≤ 8 * ((S.P.B : ℝ) ^ 2 + 8) * W.s ^ 2 * (|Real.log (S.P.τ / 2)| + |Real.log δ|) := by gcongr
  linarith
end FH.QG.SH
