/-
FH.SH_Step: **one step of the coarse grid of Lemma D.20, with gluing** (`step`): if every record of the eight children that satisfies the invariant `Nd` has log-kernel at least `x v`, the box has log-kernel at least `∑ x v - O(s² (1 + |log δ|))`.
The proof is that of `FH.QG.core_split8Q`, with crossing times that avoid also the times `G` of the root. No axioms, no `sorry`.
-/
import FH.SH_Kid
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
/-- `FH.QG.times` with a finite set of times to avoid, and with the mutual distances -/
theorem times' {Pal : Palette} {P : Params} {Q : Box} {J : ℕ} {D : PD} (hD : D.J = J) {r : ℝ} (h : Wr P Q J r) (hfit : Pal.Fits P.B) (hsl : ∀ κ, slot D κ < Pal.N) (A : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) (hn : 4 * δ * ((A.card : ℝ) + Fintype.card D.K + 1) ≤ Pal.len) :
    ∃ (eq : Fin (Fintype.card D.K) ≃ D.K) (a : Fin (Fintype.card D.K) → ℝ), ∀ t ∈ Set.univ.pi fun i => Set.Icc (a i) (a i + δ),
      StrictMono t ∧ Tim D Pal Q (fun κ => t (eq.symm κ)) ∧ (∀ κ, ∀ b ∈ A, δ ≤ |t (eq.symm κ) - b|) ∧ ∀ κ κ', κ ≠ κ' → δ ≤ |t (eq.symm κ) - t (eq.symm κ')| := by
  classical
  subst hD
  obtain ⟨g, g1, g2, g3⟩ := slots (fun κ => base D Q κ + Pal.lo (slot D κ)) Pal.hlen A hδ hn
  obtain ⟨eq, heq⟩ := ord g fun x y hxy he => by have := g3 x y hxy; rw [he, sub_self, abs_zero] at this; linarith
  refine ⟨eq, fun i => g (eq i), fun t ht => ?_⟩
  have ht' : ∀ i, g (eq i) ≤ t i ∧ t i ≤ g (eq i) + δ := fun i => ht i (Set.mem_univ _)
  have hk : ∀ κ, g κ ≤ t (eq.symm κ) ∧ t (eq.symm κ) ≤ g κ + δ := fun κ => by have := ht' (eq.symm κ); rwa [Equiv.apply_symm_apply] at this
  have far : ∀ {x y p q : ℝ}, 2 * δ ≤ |x - y| → x ≤ p → p ≤ x + δ → y ≤ q → q ≤ y + δ → δ ≤ |p - q| := fun {x y p q} a b1 b2 b3 b4 => by
    rcases le_abs.1 a with a | a
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  refine ⟨fun i j hij => ?_, ⟨hsl, ?_, fun κ => (g1 κ).1.trans (hk κ).1, fun κ => (hk κ).2.trans (g1 κ).2⟩, fun κ b hb => far (g2 κ b hb) (hk κ).1 (hk κ).2 le_rfl (by linarith), fun κ κ' hne => far (g3 κ κ' hne) (hk κ).1 (hk κ).2 (hk κ').1 (hk κ').2⟩
  · have a := heq hij; simp only at a
    have b := g3 (eq i) (eq j) fun he => hij.ne (eq.injective he)
    rw [abs_sub_comm, abs_of_pos (by linarith)] at b
    linarith [(ht' i).2, (ht' j).1]
  · refine le_trans hfit ?_
    have := h.len; have := h.lo; have := h.B8; linarith
variable {Pal : Palette} {P₀ : Params} {c : DConst} {Q₀ : Box} {l₀ : Record} {G : Finset ℝ} {δ Y An M' : ℝ} {e i : ℕ} {W : Box} {r : Record} {I : Finset Face} {u : Face → ℝ} {em : Tile → Tile}
theorem Nd.mono {P : Params} {M'' : ℝ} (n : Nd Pal P c Q₀ l₀ G δ Y An M' e i W r I u em) (h : M' ≤ M'') : Nd Pal P c Q₀ l₀ G δ Y An M'' e i W r I u em := { n with nac := n.nac.trans h }
set_option maxHeartbeats 1000000 in
theorem step {S : State} (hS : MOk P₀ c S) (hE : Supp S.Φ) (hKO : KOk S.P c c.k₀) (hfit : Pal.Fits S.P.B) (hnum : 2 * (S.P.B ^ 2 + 16) ≤ Pal.N) (n : Nd Pal S.P c Q₀ l₀ G δ Y An M' e i W r I u em) (hi : i + 1 ≤ e)
    (hs : 2 * (S.P.B : ℝ) ≤ W.s) (hfit0 : Pal.lo Pal.N ≤ Q₀.len / 2 ^ lastLevel S.P.B Q₀.s) (hAn : (1 + 24 * Y) / (W.s / 2) ^ 2 ≤ An) (hY : 0 ≤ Y) (hsm : (1 + 24 * Y) / (W.s / 2) ^ 2 ≤ 1 / 64)
    (hδ0 : 0 < δ) (hδ : δ ≤ Pal.gap) (hcap : 4 * δ * ((G.card : ℝ) + M' + 8 * ((S.P.B : ℝ) ^ 2 + 8) * W.s ^ 2 + 1) ≤ Pal.len) {ext : Ext} (he : ext.ok W r) (x : V8 → ℝ)
    (hx : ∀ v r' u', Nd Pal S.P c Q₀ l₀ G δ (100 * Y + 8) An (M' + 8 * ((S.P.B : ℝ) ^ 2 + 8) * W.s ^ 2) e (i + 1) (ch W v) r' (IF v ∩ I) u' (fun T => em (emb v T)) → lower (x v) (Zfree S 0 .open_ (ch W v) r')) :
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
  obtain ⟨f, N, M, w, D⟩ := data (P := S.P) hb hR s0 n.net (Y := Y) (fun v g _ => n.fl _ (emb_mem hBp hs v (by
    exact Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), mem_tilesAt_D.2 ⟨rfl, by norm_num, by norm_num⟩⟩)) (by rw [emb_j]; simp only; omega)) J
  have us : Usm S.P w := fun e => (D.u e).trans (hsm.trans (by have : 0 ≤ 1 / (4 * (S.P.B : ℝ) ^ 2) := by positivity
                                                               linarith))
  obtain ⟨b, hbp⟩ := par8 (demp W r) (demp_zero hb hR n.par)
  have cK := cardK hr D us b
  have hcnt := cnt_of hd hr hb D us
  let A : Finset ℝ := G ∪ (r.acts.map fun b => b.t).toFinset
  have hA : (A.card : ℝ) ≤ G.card + M' := by
    have a1 := List.toFinset_card_le (r.acts.map fun b => b.t); rw [List.length_map] at a1
    have a2 := Finset.card_union_le G (r.acts.map fun b => b.t).toFinset
    have : (A.card : ℝ) ≤ ((G.card + r.acts.length : ℕ) : ℝ) := by exact_mod_cast a2.trans (by omega)
    push_cast at this; linarith [n.nac]
  obtain ⟨eq, α, ht⟩ := times' (Pal := Pal) (D := mkD J N b) rfl hr hfit (slot_of hr D us b hnum) A hδ0 (le_trans (by gcongr) hcap)
  set Sl : Set (Fin (Fintype.card (mkD J N b).K) → ℝ) := Set.univ.pi fun i => Set.Icc (α i) (α i + δ) with hSl
  let e1 : Fin (Fintype.card (mkD J N b).K) → FreeEvent := fun i => evK (mkD J N b) W (eq i)
  have eL : ∀ t : Fin (Fintype.card (mkD J N b).K) → ℝ, lK W (fun κ => t (eq.symm κ)) eq = lst t e1 := fun t => by
    unfold lK; congr 1; funext i; beta_reduce; rw [Equiv.symm_apply_apply]
  have st : ∀ t ∈ Sl, St Pal S.P W r J f N M w Y b (fun κ => t (eq.symm κ)) (lK W (fun κ => t (eq.symm κ)) eq) := fun t h =>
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
      have nn := (nd_child hd hKO n eq (st t h) hi hAn hY hfit0 hδ0 hδ (fun κ g hg => (ht t h).2.2.1 κ g (Finset.mem_union_left _ hg))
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
