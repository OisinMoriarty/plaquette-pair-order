/-
  Gluing all eight children with polynomially separated slots. The
  test value of a child can depend on its raw data and anchors, which
  are independent of the chosen times in these slots.
-/
import FH.SH_RChild
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
local notation "er" => ENNReal.ofReal

def Wiring (P : Params) (W : Box) (r : Record) (I : Finset Face) (w : E12 → ℝ) : Prop :=
  ∃ g ∈ I, ∃ f, A.Controlled g (dem W r) (A.bias P W) f ∧
    ∀ e, |w e| = |(f e : ℝ) - A.bias P W e| / (W.s / 2)^2

set_option maxHeartbeats 1000000 in
theorem Setup.step {S : State} {P₀ : Params} (H : Setup Pal S.P c Q lam h δ x D)
    (hS : MOk P₀ c S) (hE : Supp S.Φ)
    (n : Node Pal S.P c Q lam h x D W r I u)
    (hsR : cut S.P h W r I) (hi : I.Nonempty) {ext : Ext} (he : ext.ok W r)
    (F : V8 → Record → (Face → ℝ) → ℝ) (y : ℝ)
    (hF : ∀ v r' r'' u', Link S.P W r I v r' → Link S.P W r I v r'' → F v r' u' = F v r'' u')
    (hx : ∀ v r' u', Node Pal S.P c Q lam h x D (ch W v) r' (A.junior I v) u' →
      lower (F v r' u') (Zfree S 0 .open_ (ch W v) r'))
    (hagg : ∀ w, Wiring S.P W r I w → ∀ z : V8 → Record, (∀ v, Link S.P W r I v (z v)) →
      y ≤ ∑ v, F v (z v) (A.anchorsFor u w v) - A.splitLoss S.P δ W.s) :
    lower y (Zfree S 0 ext W r) := by
  classical
  have hd := H.hd
  have hKO := H.hk
  have hN := n.near
  have hs : 2*(S.P.B:ℝ) ≤ W.s := hsR.1
  have C := H.control n hi hsR
  have hb := C.big
  have hR := C.rg
  have hBp := H.B_pos
  have hδ0 := H.hδ
  set J := lastLevel S.P.B (W.s/2) with hJ
  have hr := wr_of hd hs hN hJ
  obtain ⟨g,hg⟩ := hi
  have hi : I.Nonempty := ⟨g,hg⟩
  obtain ⟨f,N,M,w,D,ho,hm⟩ := A.data g hb hR C.pos C.net C.bound J
  have hy := C.child hg ho hm
  have hu (e) : |w e| ≤ A.large * x := (C.gross ho hm e).trans
    (mul_le_mul_of_nonneg_right (by linarith only [A.θ_one I,A.θ_large I]) H.x0.le)
  have us : Usm S.P w := fun e => (hu e).trans (H.tiny.trans
    (by have : 0 ≤ 1 / (4 * (S.P.B:ℝ)^2) := by positivity
        linarith))
  obtain ⟨b,hbp⟩ := par8 (demp W r) (SH.demp_zero hb hR n.data.par)
  have cK := cardK hr D us b
  have hcnt := cnt_of hd hr hb D us
  let A₀ := (r.acts.map fun b => b.t).toFinset
  have hA : (A₀.card : ℝ) ≤ limit S.P Q - 2 * A.spend S.P W := by
    have a1 := List.toFinset_card_le (r.acts.map fun b => b.t)
    rw [List.length_map] at a1
    exact le_trans (by exact_mod_cast a1 : (A₀.card:ℝ) ≤ r.acts.length) n.nac
  have hcap : 4 * δ * ((A₀.card:ℝ) + Fintype.card (mkD J N b).K + 1) ≤ Pal.len := by
    change _ ≤ A.spend S.P W at cK
    exact (mul_le_mul_of_nonneg_left (by linarith only [hA,cK,A.spend_nn S.P W])
      (by positivity : 0 ≤ 4 * δ)).trans H.cap
  obtain ⟨eq,α,ht⟩ := times' (Pal := Pal) (D := mkD J N b) rfl hr H.fit
    (slot_of hr D us b H.room) A₀ hδ0 hcap
  set Sl : Set (Fin (Fintype.card (mkD J N b).K) → ℝ) := Set.univ.pi fun i => Set.Icc (α i) (α i + δ) with hSl
  let e1 : Fin (Fintype.card (mkD J N b).K) → FreeEvent := fun i => evK (mkD J N b) W (eq i)
  have eL : ∀ t : Fin (Fintype.card (mkD J N b).K) → ℝ, lK W (fun κ => t (eq.symm κ)) eq = lst t e1 := fun t => by
    unfold lK; congr 1; funext i; beta_reduce; rw [Equiv.symm_apply_apply]
  have st : ∀ t ∈ Sl, St Pal S.P W r J f N M w (A.maxY I x W) b (fun κ => t (eq.symm κ)) (lK W (fun κ => t (eq.symm κ)) eq) := fun t h =>
    ⟨hb, hR, hr.wid, hBp, hs, hJ, D, hbp, (ht t h).2.1, lK_isL eq, hcnt⟩
  have hU : ∀ b' ∈ r.acts, b'.u.x ∈ W.sites ∧ W.t0 < b'.t ∧ b'.t < W.t1 ∧ b'.t ≠ pt W 1 := fun b' hb' => ⟨(n.data.wf b' hb').1, (n.data.wf b' hb').2.1, (n.data.wf b' hb').2.2.1, hR.tm b' hb'⟩
  have hα : α ∈ Sl := fun i _ => ⟨le_rfl, le_add_of_nonneg_right hδ0.le⟩
  let z (v : V8) := rq Pal W r J M b (lK W (fun κ => α (eq.symm κ)) eq) v
  let value (v : V8) := F v (z v) (A.anchorsFor u w v)
  have hz : ∀ v, Link S.P W r I v (z v) := link (st α hα) I
  have hbnd : y ≤ ∑ v, value v - A.splitLoss S.P δ W.s := hagg w ⟨g,hg,f,ho,hm⟩ z hz
  have τ0 := S.P.hτ
  have Gl := glue (FH.QG.two hb) hS.pot hS.meas hE (wm := mW' Pal W J M b) hU he e1 (fun i => ok_ev hb hr.wid (eq i).1.2.1.2 (List.get_mem _ (eq i).2)) (Sl := Sl) (MeasurableSet.univ_pi fun i => measurableSet_Icc)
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
    (A := S.P.τ / 2) (by positivity) (fun i t => (ampz _ _ rfl).ge) value (fun t h v _ => by
      have nc := H.child n hi hsR (st t h) cK hy
        (fun κ a ha => (ht t h).2.2.1 κ a.t (List.mem_toFinset.2 (List.mem_map.2 ⟨a,ha,rfl⟩))) (ht t h).2.2.2 v
      have := hx v _ _ nc
      rw [hF _ _ _ _ (link (st t h) I v) (hz v),eL] at this
      exact this)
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
  unfold A.splitLoss at hbnd
  linarith only [hbnd,be,t1,t2,t3]
#print axioms Setup.step
end FH.QG.SH.R
