/-
FH.W_Pre: the field `preCh` (Theorem C.12(d) with (A1): change of the prefix between comparable sides) PROVED from Proposition C.10, (A1) and (LC) at rate 0.
The sum of (C17) over the stages between `J(D)` and `J(R)`, `D ≥ fR`, times the number of cells of a box with sides `≤ R` is at most `1/100`.
No axioms, no `sorry`.
-/
import FH.W_G8
import FH.U_G20
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.W
open FHG
open FH hiding RankRule MPot Marks PotOkM
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- number of cells of a box with sides at most `s` -/
theorem box_cells {Q : Box} {s : ℝ} (h1 : (Q.L1 : ℝ) ≤ s) (h2 : (Q.L2 : ℝ) ≤ s) (h3 : Q.len ≤ s) (hs : 1 ≤ s) : ((BR.cellsOf Q).card : ℝ) ≤ 3 * (s + 128) ^ 3 := by
  unfold BR.cellsOf
  rw [Finset.card_product, Int.card_Icc]
  have e : (Q.sites.card : ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]
  have t : ((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋).toNat : ℝ) ≤ s + 2 := by
    have a := Int.lt_floor_add_one Q.t0
    have b := Int.floor_le Q.t1
    have c : (((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋).toNat : ℤ) : ℝ) = ((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg]
      have : ⌊Q.t0⌋ ≤ ⌊Q.t1⌋ := Int.floor_le_floor (by unfold Box.t1; linarith [Q.hlen])
      omega
    have d : ((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋).toNat : ℝ) = (⌊Q.t1⌋ : ℝ) + 1 - ⌊Q.t0⌋ := by
      rw [← Int.cast_natCast, c]; push_cast; ring
    rw [d]; unfold Box.t1 at b; unfold Box.t1; linarith
  push_cast
  rw [e]
  have a : (Q.L1 : ℝ) * Q.L2 ≤ (s + 128) * (s + 128) := mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (by linarith)
  calc (Q.L1 : ℝ) * Q.L2 * _ ≤ ((s + 128) * (s + 128)) * (s + 2) := mul_le_mul a t (Nat.cast_nonneg _) (by positivity)
    _ ≤ ((s + 128) * (s + 128)) * (3 * (s + 128)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- `tail_of_inc` for one box: the difference of the functionals is at most `B` times the number of cells -/
theorem box_of_inc {e B N : ℝ} {Φ Φ' : MPot} (h : PotOkM e Φ) (h' : PotOkM e Φ') {β : Finset Cell → ℝ} (hd : ∀ X x mk, |Φ' X x mk - Φ X x mk| ≤ β X)
    (hB : 0 ≤ B) (h2 : ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ B) {Q : Box}
    (card : ((BR.cellsOf Q).card : ℝ) ≤ N) (ext : FHG.ExtM) (m : Marks) (x : History) : |PhiOnM Φ' Q ext m x - PhiOnM Φ Q ext m x| ≤ B * N := by
  classical
  have key : ∀ (p : Finset Cell → Prop) (y : History) (mk : Marks), (∀ X, p X → X ≠ ∅ → ∃ z ∈ BR.cellsOf Q, z ∈ X) →
      |(∑' X, if p X then Φ' X y mk else 0) - ∑' X, if p X then Φ X y mk else 0| ≤ B * N := by
    intro p y mk hp
    obtain ⟨b1, n1, n2⟩ := h.norm
    obtain ⟨b2, n3, n4⟩ := h'.norm
    have s1 := (inc_sum (v := fun X => Φ' X y mk) (fun X => n3 X y mk) n4 (BR.cellsOf Q) p fun X hX h0 => hp X hX fun hh => h0 (by rw [hh]; exact h'.empty _ _)).1
    have s2 := (inc_sum (v := fun X => Φ X y mk) (fun X => n1 X y mk) n2 (BR.cellsOf Q) p fun X hX h0 => hp X hX fun hh => h0 (by rw [hh]; exact h.empty _ _)).1
    have s3 := (inc_sum (v := fun X => Φ' X y mk - Φ X y mk) (fun X => hd X y mk) h2 (BR.cellsOf Q) p
      fun X hX h0 => hp X hX fun hh => h0 (by show Φ' X y mk - Φ X y mk = 0; rw [hh, h.empty, h'.empty, sub_zero])).2
    rw [← s1.tsum_sub s2]
    have e : (fun X => (if p X then Φ' X y mk else 0) - if p X then Φ X y mk else 0) = fun X => if p X then Φ' X y mk - Φ X y mk else 0 := by
      funext X; split <;> simp
    rw [e]
    exact s3.trans (mul_le_mul_of_nonneg_left card hB)
  cases ext with
  | open_ => exact key _ x m fun X hX h0 => BR.inside_cell hX h0
  | cond h0 m0 => exact key _ _ _ fun X hX _ => BR.meets_cell hX

/-- **`PreCh` proved** -/
theorem preCh_of (hM : M.Ok) (h0 : LC0S rk M) (h10 : C10zS rk M) (hc : C11preS rk M) : PreCh rk M := by
  obtain ⟨Cl, hCl, h0⟩ := h0
  intro F hF hτ s₀
  obtain ⟨t1, h0⟩ := h0 F hF hτ s₀
  obtain ⟨C17c, t2, h10⟩ := h10 Cl hCl F hF hτ
  obtain ⟨t3, hc⟩ := hc Cl hCl F hF hτ
  obtain ⟨d1, hd⟩ := log_small F.M
  have M0 : 0 < F.M := by have := hF.s; nlinarith [this.1, this.2.2.2.1]
  obtain ⟨S0, S1, hS⟩ := stage_sum (C := C17c) (ν := F.νt) (ρ := F.rh) (a := F.M / 2) hF.s.1 hF.s.2.1 (by linarith [hF.s.2.2.2.1])
  refine ⟨(t1.sup t2).sup t3, 1, one_pos, fun f hf => ⟨max (max d1 S0) (max (1 / f ^ 2) (max (1 / f) (Real.exp 4))), fun q μ m R D z0 b Q lam ext hR fD DR hp hμ hsb _ l1 l2 l3 => ?_⟩⟩
  simp only [max_le_iff] at hR
  obtain ⟨⟨r1, r2⟩, r3, r5, r4⟩ := hR
  have hq := hp.1
  have R1 : 1 ≤ R := S1.trans r2
  have R0 : 0 < q.R₀ := R0_pos hq
  have D1 : 1 ≤ D := by rw [div_le_iff₀ hf] at r5; linarith
  have in' : Inp rk M F q s₀ μ m (2 * Real.log (2 + R) ^ F.M) := by
    refine ⟨fun s s1 s2 => ?_, hp.2.2 R μ m R1 hμ hsb⟩
    have a := hd R r1
    have g := hF.x.gap.2.trans (min_le_right _ _)
    have s0 : 0 < s := by have := hq.Df.2; linarith
    exact hp.2.1 s μ m s1 (by nlinarith) (InI.mono hF hM hq.e0.1 s0 (by linarith) hμ) hsb
  have lc := lc_all h0 hq.left.left R1 hμ hsb in'
  have pot : ∀ J ≤ Jd F q R, PotOkM q.ε₀ (M.pref F q μ J Fld.zero 0) := fun J hJ => hc _ hq.right μ m R J R1 hμ hsb hJ fun i hi => lc i (hi.trans_le hJ)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Jd_mono (q := q) hF.ok R0 (by linarith) DR)
  set j0 := Jd F q D with hj0
  have Re : ∀ k, Rj F q (j0 + k) = Rj F q j0 * F.rh ^ k := fun k => by unfold Rj; rw [pow_add]; ring
  have Rp := Rj_pos hF.ok R0
  have N0 : 0 ≤ 3 * (R + 128) ^ 3 := by positivity
  have step : ∀ k ≤ n, ∀ mk x, |PhiOnM (M.pref F q μ (j0 + k) Fld.zero 0) Q ext mk x - PhiOnM (M.pref F q μ j0 Fld.zero 0) Q ext mk x| ≤
      (∑ i ∈ Finset.range k, |C17c| * (Rj F q j0 * F.rh ^ i) ^ (15 : ℝ) * Real.exp (-((Rj F q j0 * F.rh ^ i) ^ F.νt))) * (3 * (R + 128) ^ 3) := by
    intro k
    induction k with
    | zero => intro _ mk x; simp
    | succ k ih =>
      intro hk mk x
      obtain ⟨β, b1, b2⟩ := h10 _ hq.left.right μ m R (j0 + k) 0 R1 hμ hsb le_rfl zero_le_one fun i hi => lc i (by omega)
      have rj := Rp j0
      have rh := lt_trans one_pos hF.s.2.1
      have nn : 0 ≤ |C17c| * (Rj F q j0 * F.rh ^ k) ^ (15 : ℝ) * Real.exp (-((Rj F q j0 * F.rh ^ k) ^ F.νt)) := by positivity
      have T := box_of_inc (B := |C17c| * (Rj F q j0 * F.rh ^ k) ^ (15 : ℝ) * Real.exp (-((Rj F q j0 * F.rh ^ k) ^ F.νt)))
        (pot (j0 + k) (by omega)) (pot (j0 + k + 1) (by omega)) b1 nn
        (fun z S h => (b2 z S h).trans (by rw [Re k]; gcongr; exact le_abs_self _)) (box_cells l1 l2 l3 R1) ext mk x
      rw [Finset.sum_range_succ, add_mul, add_comm (Finset.sum _ _ * _)]
      exact (abs_sub_le _ _ _).trans (add_le_add T (ih (by omega) mk x))
  have rr : Real.log (2 + R) ^ (F.M / 2) ≤ Rj F q j0 := by
    have lR : 4 ≤ Real.log (2 + R) := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    have lD : Real.log (2 + R) / 2 ≤ Real.log (2 + D) := by
      have : Real.log (2 + R) ≤ Real.log ((2 + D) ^ 2) := by
        refine Real.log_le_log (by linarith) ?_
        have a : R ≤ (f * R) ^ 2 := by
          rw [div_le_iff₀ (by positivity)] at r3
          calc R = 1 * R := (one_mul R).symm
            _ ≤ (R * f ^ 2) * R := mul_le_mul_of_nonneg_right r3 (by linarith)
            _ = _ := by ring
        have b' : (f * R) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) fD 2
        nlinarith
      rw [Real.log_pow] at this; push_cast at this; linarith
    have sq : Real.log (2 + R) ^ (1 / 2 : ℝ) ≤ Real.log (2 + R) / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]; nlinarith
    calc Real.log (2 + R) ^ (F.M / 2) = (Real.log (2 + R) ^ (1 / 2 : ℝ)) ^ F.M := by rw [← Real.rpow_mul (by linarith)]; ring_nf
      _ ≤ Real.log (2 + D) ^ F.M := Real.rpow_le_rpow (by positivity) (sq.trans lD) M0.le
      _ ≤ _ := (Rj_mem hF.ok R0 D).le
  have fin : ∀ x, PhiOnM (Pref M F q μ R) Q ext [] x ≤ PhiOnM (Pref M F q μ D) Q ext [] x + 1 := fun x => by
    have a := (step n le_rfl [] x).trans (hS R r2 _ rr n)
    rw [← hn, hj0] at a
    have := (abs_le.1 a).2
    show PhiOnM (M.pref F q μ (Jd F q R) Fld.zero 0) Q ext [] x ≤ PhiOnM (M.pref F q μ (Jd F q D) Fld.zero 0) Q ext [] x + 1
    linarith
  refine (FH.T.kernelF_tail (prm M F q μ m) z0 b fin Q lam.wlo lam.whi lam.timed fun _ => 1).trans ?_
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))) _

#print axioms preCh_of
end FHGR.U.W
