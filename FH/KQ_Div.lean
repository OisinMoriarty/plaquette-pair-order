/-
FH.KQ_Div: **dividing a box into `gbox`es** (`div_up`): `log sup Z(Q)` over the walls of a strip `str ≥ 0` is at most the sum over the good pieces of their bounds, the crude bound B.8 for the others,
and the cost `(16+2112τ)(n₁+n₂+n₃)L²` of the seams (Lemma B.7(2), `FH.KQ_Cut`). No axioms, no `sorry`.
-/
import FH.KQ_Cut
import FH.HX_WR
import FH.GR_Grid
import FH.K_D16
import FH.U_D2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.KQ
open FH FH.HX.Cu
local notation "er" => ENNReal.ofReal
/-- `Φ` is an admissible potential of B.D5 read without markers (Theorem C.11, (A1)): supports connected and not empty -/
def Sup (S : State) (Φ : MPot) : Prop := S.Φ = (fun Y h => Φ Y h []) ∧ FHGR.U.PotOkM S.P.ε₀ Φ
theorem sup_of {S : State} {Φ : MPot} (h : S.Φ = (fun Y h => Φ Y h []) ∧ FH.U.PotOkM S.P.ε₀ Φ) : Sup S Φ :=
  ⟨h.1, ⟨FH.T.potOk_iff.2 h.2.toPotOkM, h.2.empty, h.2.conn⟩⟩
theorem zfree_zo {S : State} {Φ : MPot} (h : Sup S Φ) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) : Zfree S b .open_ Q lam = FHG.Zo S.P 0 b Φ .open_ Q lam := by
  unfold Zfree Zcirc kernel FHG.Zo FHG.ZoF FHG.kernelF; rw [h.1]; simp only [mul_one]; rfl
/-- the constant of the crude bound (Lemma B.8 at `f = 1`) -/
def Kb (τ cμ : ℝ) : ℝ := 2 * τ * |cμ| + 14 + 1056 * τ
theorem crude {S : State} {Φ : MPot} (h : Sup S Φ) {cμ : ℝ} (hμ : |S.P.μ| ≤ cμ * S.P.ε₀) (hν : |S.P.ν| ≤ 6) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) {Q : Box} (hl : 1 ≤ Q.len) (lam : Record) :
    Zfree S b .open_ Q lam ≤ er (Real.exp (Kb S.P.τ cμ * Q.vol)) := by
  have e0 := ce_nn h.2
  rw [zfree_zo h]
  have k := BR.kernelF_le (P := S.P) (g := 0) (b := b) (Ψ := FHG.PhiOnM Φ Q .open_ []) (Q := Q) (w := lam.wlo) (w' := lam.whi) (pres := lam.timed) (f := fun _ => 1) (c := 1) (A := (2 * S.P.τ * |cμ| + 14) * Q.vol) hb ENNReal.one_ne_top
    fun n ts ev => by
      rw [one_mul]
      exact FH.HX.Ex.weight_le6 e0 h.2.small hμ hν le_rfl zero_le_one hb (fun x => by
        have := FH.U.phi_boundF (Φ := Φ) ⟨(FH.T.potOk_iff (Φ := Φ)).1 h.2.toPotOkM, h.2.empty, h.2.conn⟩ e0 hl .open_ [] x
        exact this) _ _ _ ts ev
  rw [one_mul] at k
  refine (le_of_eq rfl).trans (k.trans ((mul_le_mul_left' (BR.EPi_le_one _ _ _ fun _ => le_rfl) _).trans (le_of_eq ?_)))
  rw [mul_one]; congr 2; unfold Kb; ring
/-- **division** -/
theorem div_up {S : State} {Φ : MPot} (h : Sup S Φ) {cμ : ℝ} (hμ : |S.P.μ| ≤ cμ * S.P.ε₀) (hν : |S.P.ν| ≤ 6) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) {str : ℝ} (h0 : 0 ≤ str) {Q : Box}
    {n c : ℕ × ℕ × ℕ} {a1 a2 : ℕ → ℕ} {a3 : ℕ → ℝ} (hd : FHGR.Div Q.L1 Q.L2 Q.len n a1 a2 a3) (hc : c.1 ≤ n.1 ∧ c.2.1 ≤ n.2.1 ∧ c.2.2 ≤ n.2.2) {D : ℝ} (d1 : (Q.L1 : ℝ) ≤ D) (d2 : (Q.L2 : ℝ) ≤ D) (d3 : Q.len ≤ D)
    {p A : ℝ} (H : ∀ i ∈ FHGR.grid c, openSup S str (FHGR.gbox Q a1 a2 a3 i) b ≤ ((p * (FHGR.gbox Q a1 a2 a3 i).vol + A * (FHGR.gbox Q a1 a2 a3 i).vol : ℝ) : EReal)) :
    openSup S str Q b ≤ (((16 + 2112 * S.P.τ) * ((n.1 + n.2.1 + n.2.2) * D ^ 2) + p * Q.vol + A * Q.vol + (Kb S.P.τ cμ + |p| + |A|) * (Q.vol -
      (∑ r ∈ Finset.range c.1, (a1 r : ℝ)) * (∑ r ∈ Finset.range c.2.1, (a2 r : ℝ)) * ∑ r ∈ Finset.range c.2.2, a3 r) : ℝ) : EReal) := by
  classical
  unfold openSup
  refine iSup₂_le fun lam hl => FH.K.up_iff.2 ?_
  have h1 := axZ_of n.1 a1 Q.x1
  have h2 := axZ_of n.2.1 a2 Q.x2
  have h3 := axR_of n.2.2 a3 hd.p3 Q.t0
  rw [hd.s1] at h1; rw [hd.s2] at h2; rw [hd.s3] at h3
  have hB : IsP (FHGR.gbox Q a1 a2 a3) (Finset.range n.1) (Finset.range n.2.1) (Finset.range n.2.2) (fun i => Q.x1 + ((∑ r ∈ Finset.range i, a1 r : ℕ) : ℤ)) a1 (fun i => Q.x2 + ((∑ r ∈ Finset.range i, a2 r : ℕ) : ℤ)) a2 (fun i => Q.t0 + ∑ r ∈ Finset.range i, a3 r) a3 :=
    fun i hi => ⟨rfl, rfl, rfl, rfl, rfl, FHGR.gbox_len hd hi⟩
  have ne : (Finset.range n.1 ×ˢ (Finset.range n.2.1 ×ˢ Finset.range n.2.2)).Nonempty := ⟨(0, 0, 0), by simpa using hd.n0⟩
  have Dd := prod_dv h1 h2 h3 hB
  have hτ := S.P.hτ
  have key := FH.HX.Cu.KQ.cut_dv Dd ne (P := S.P) (g := 0) le_rfl zero_le_one hb h.2 (e := .open_) (lam := lam) (fun a ha => ⟨(hl a ha).1, (hl a ha).2.1, (hl a ha).2.2.1⟩)
    (C := fun i => Unrestricted str (FHGR.gbox Q a1 a2 a3 i)) (fun i hi L u v => FH.HX.Cu.KQ.recP_str h0 Dd hi hl L u v) trivial (Csite_ok h1 h2 h3 hB)
  have cost : 2 * ((∑ i ∈ Finset.range n.1 ×ˢ (Finset.range n.2.1 ×ˢ Finset.range n.2.2), (BR.bdC (FHGR.gbox Q a1 a2 a3 i)).card : ℕ) * S.P.ε₀) +
      2 * S.P.τ * (BR.evs (Csite (Finset.range n.1) (Finset.range n.2.1) (fun i => Q.x1 + ((∑ r ∈ Finset.range i, a1 r : ℕ) : ℤ)) a1 (fun i => Q.x2 + ((∑ r ∈ Finset.range i, a2 r : ℕ) : ℤ)) a2 Q)).card * (Q.t1 - Q.t0) +
      4 * (∑ i ∈ Finset.range n.1 ×ˢ (Finset.range n.2.1 ×ˢ Finset.range n.2.2), (FHGR.gbox Q a1 a2 a3 i).sites.card : ℕ) +
      2 * S.P.τ * (BR.evs (Csite (Finset.range n.1) (Finset.range n.2.1) (fun i => Q.x1 + ((∑ r ∈ Finset.range i, a1 r : ℕ) : ℤ)) a1 (fun i => Q.x2 + ((∑ r ∈ Finset.range i, a2 r : ℕ) : ℤ)) a2 Q)).card * (Q.t1 - Q.t0) ≤
      (16 + 2112 * S.P.τ) * ((n.1 + n.2.1 + n.2.2) * D ^ 2) := by
    have n1 := bd_sum h1 h2 h3 hB d1 d2 d3
    have n2 := ev_sum h1 h2 h3 hB d1 d2 d3
    have n3 := wd_sum h1 h2 h3 hB (D := D) d1 d2
    have m1 := (mul_le_of_le_one_right (Nat.cast_nonneg _) h.2.small).trans n1
    have m2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ 2 * S.P.τ by positivity)
    rw [← mul_assoc] at m2
    simp only [Finset.card_range] at m1 m2 n3
    linarith
  have cr : ∀ i ∈ FHGR.grid n, FH.HX.Cu.KQ.SC S.P 0 b Φ (FHGR.gbox Q a1 a2 a3 i) (Unrestricted str (FHGR.gbox Q a1 a2 a3 i)) ≤ er (Real.exp (Kb S.P.τ cμ * (FHGR.gbox Q a1 a2 a3 i).vol)) := fun i hi =>
    iSup₂_le fun lam' _ => by rw [← zfree_zo h]; exact crude h hμ hν hb (by rw [FHGR.gbox_len hd hi]; exact hd.p3 _ (FHGR.mem_grid.1 hi).2.2) lam'
  have G := FHGR.grid_bound (p := p) (A := A) (B := Kb S.P.τ cμ + |p| + |A|) hd hc
    (key.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 cost)) _)) (fun i hi => ?_) (fun i hi _ => ?_)
  · rw [zfree_zo h]
    exact FH.K.up_iff.1 (by unfold Box.vol; exact G)
  · refine iSup₂_le fun lam' hl' => ?_
    have hi' : i ∈ FHGR.grid n := by have := FHGR.mem_grid.1 hi; exact FHGR.mem_grid.2 ⟨by omega, by omega, by omega⟩
    rw [← zfree_zo h, ← FHGR.gbox_vol (Q := Q) hd hi']
    exact FH.K.up_iff.1 ((le_iSup₂ (f := fun lam (_ : Unrestricted str (FHGR.gbox Q a1 a2 a3 i) lam) => logZ (Zfree S b .open_ (FHGR.gbox Q a1 a2 a3 i) lam)) lam' hl').trans (H i hi))
  · refine (cr i hi).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [← FHGR.gbox_vol (Q := Q) hd hi]
    have v0 : 0 ≤ (FHGR.gbox Q a1 a2 a3 i).vol := by unfold Box.vol; have := (FHGR.gbox Q a1 a2 a3 i).hlen; positivity
    have := mul_le_mul_of_nonneg_right (neg_abs_le p) v0
    have := mul_le_mul_of_nonneg_right (neg_abs_le A) v0
    nlinarith
end FH.KQ
#print axioms FH.KQ.div_up
