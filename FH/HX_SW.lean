/-
FH.HX_SW: the two rotations (Lemma A.4) on the torus: `U (H₀ + εW) U† = H₀ + ε ∑ (W_e - off W_e) + ε² ∑ (A₂ - off A₂) + V`,
`V` an interaction with `sup_x ∑_{X∋x} 2^{|X|} ‖V_X‖ ≤ C ε³`; and `‖U D_x U† - D_x‖ ≤ C ε`.
-/
import FH.HX_Fam
import FH.AR_Rot

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
variable {L : ℕ} [NeZero L] {D : Local}
def H0 (D : Local) (L : ℕ) [NeZero L] : FOp L := ∑ x, D.hx (oT L) x
def WW (D : Local) (L : ℕ) [NeZero L] : FOp L := ∑ e : Link L, We D L e
def iH0 (D : Local) (L : ℕ) [NeZero L] : IA L := mk (fun x : Site L => {x}) (D.hx (oT L))
def Oe (D : Local) (L : ℕ) [NeZero L] (e : Link L) : FOp L := D.offX e.set (We D L e)
def O2 (D : Local) (L : ℕ) [NeZero L] (p : Link L × Link L) : FOp L := if Mt p.1 p.2 then D.offX (pU p) (A2 D L p.1 p.2) else 0
def A2' (D : Local) (L : ℕ) [NeZero L] (p : Link L × Link L) : FOp L := A2 D L p.1 p.2
variable (hD : D.Good)
lemma ok_H0 : Ok false (iH0 D L) := ok_mk (fun x => .hx x (Finset.mem_singleton_self x)) (fun x => Finset.singleton_nonempty x) (fun x => hx_cons _ x) fun x => by simpa using hx_herm D (oT L) x
lemma tot_H0 : tot (iH0 D L) = H0 D L := tot_mk
include hD
/-- `[S_X(A), H₀] = - off_X A` -/
lemma SX_H0 {X : Finset (Site L)} {A : FOp L} (hA : Al (oT L) X false A) : brk (D.SX (oT L) X A) (H0 D L) = -D.offX X A := by
  have h := RX_alg hD (o := oT L) X
  have e : H0 D L = kX D (oT L) X + ∑ x ∈ Finset.univ \ X, D.hx (oT L) x := by
    unfold H0 kX; rw [add_comm]; exact (Finset.sum_sdiff (Finset.subset_univ X)).symm
  have c : D.SX (oT L) X A * (∑ x ∈ Finset.univ \ X, D.hx (oT L) x) = (∑ x ∈ Finset.univ \ X, D.hx (oT L) x) * D.SX (oT L) X A := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx => ?_
    exact (Al.SX hD hA).comm (oT_inj L) (Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hx).2) (Al.hx x (Finset.mem_singleton_self x))
  rw [e]; exact FH.A.A_3_comm (kX_P hD X) (P_kX hD X) h.1 h.2.1 c
lemma br1 : brk (tot (iS1 D L)) (H0 D L) = -∑ e, Oe D L e := by
  rw [tot_S1]; unfold S1 brk; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ => SX_H0 hD (We_al e)
lemma br2 : brk (tot (iS2 D L)) (H0 D L) = -∑ p, O2 D L p := by
  unfold iS2; rw [tot_mk]; unfold brk; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold F2 O2; split_ifs
  · exact SX_H0 hD (A2_al hD _ _)
  · simp
omit hD in
lemma br1W : brk (tot (iS1 D L)) (∑ e, Be D L e) = ∑ p, A2' D L p := by
  rw [tot_S1]; unfold S1; rw [brk_sum, Fintype.sum_prod_type (α₁ := Link L) (α₂ := Link L)]; rfl
lemma Oe_al (e : Link L) : Al (oT L) e.set false (Oe D L e) := .offX hD (We_al e)
lemma Oe_cs (e : Link L) : Cons (Oe D L e) := offX_cons hD _ (We_cs e)
omit hD in
lemma Oe_hm (e : Link L) : Herm (Oe D L e) := offX_herm D _ (We_hm e)
lemma Oe_le (e : Link L) : opN (Oe D L e) ≤ 2 * wc' D := (offX_le hD _ _).trans (by have := We_le (D := D) e; linarith)
lemma O2_ok : Ok false (mk pU fun p => -O2 D L p) := by
  refine ok_mk (fun p => ?_) pU_ne (fun p => ?_) fun p => ?_
  · unfold O2; split_ifs
    · exact .neg (.offX hD (A2_al hD _ _))
    · exact .neg .zero
  · unfold O2; split_ifs
    · exact .neg (offX_cons hD _ (A2_cs hD _ _))
    · exact .neg .zero
  · simp only [Bool.false_eq_true, if_false]; unfold O2; split_ifs
    · exact (offX_herm D _ (A2_herm D L _ _)).neg
    · simp [Herm]
lemma A2_ok : Ok false (mk pU (A2' D L)) := ok_mk (fun p => A2_al hD _ _) pU_ne (fun p => A2_cs hD _ _) fun p => by simpa using A2_herm D L _ _
omit hD in
lemma tay1 (S B : FOp L) (t : ℝ) : tay S B 1 t = B := by unfold tay; simp [adn]
omit hD in
lemma tay2 (S B : FOp L) (t : ℝ) : tay S B (1+1) t = B + Complex.ofReal t • brk S B := by unfold tay; simp [Finset.sum_range_succ, adn]
omit hD in
lemma tay3 (S B : FOp L) (t : ℝ) : tay S B (2+1) t = B + Complex.ofReal t • brk S B + ((1/2:ℂ) * Complex.ofReal t ^ 2) • brk S (brk S B) := by
  unfold tay; simp [Finset.sum_range_succ, adn, Nat.factorial]; congr 1; ring
omit hD in
lemma ofR_sq (t : ℝ) : Complex.ofReal (t^2) = Complex.ofReal t ^ 2 := by push_cast; rfl
set_option maxHeartbeats 2000000 in
/-- **Lemma A.4** with a finite remainder -/
theorem SW : ∃ C ε1 : ℝ, 0 ≤ C ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε < ε1 → ∀ (L : ℕ) [NeZero L], ∃ V : IA L, Ok false V ∧ Nm (fun m => (2:ℝ)^m) V (C * ε^3) ∧
    cj (Urot D L ε) (H0 D L + (ε:ℂ) • WW D L) = H0 D L + (ε:ℂ) • ∑ e, (We D L e - Oe D L e) + ((ε^2:ℝ):ℂ) • ∑ p, (A2' D L p - O2 D L p) + tot V := by
  have w0 := wc_nn D; have a0 := aB_nn D
  have g10 : 0 ≤ g1 D := by unfold g1; positivity
  have g20 : 0 ≤ g2 D := by unfold g2; positivity
  -- constants
  set cO : ℝ := 4 * ((2*4)^2 * (2 * wc' D)) with hcO
  set cW : ℝ := 4 * ((2*4)^2 * wc' D) with hcW
  set k1 : ℝ := 24 * g1 D * 4^3 with hk1
  set k2 : ℝ := 24 * g2 D * 2^3 with hk2
  set cO2 : ℝ := 64 * ((2*2)^4 * (2 * aB D)) with hcO2
  set cQ : ℝ := 4 * ((2*2)^2 * (3 * wc' D)) with hcQ
  set cA : ℝ := 64 * ((2*2)^4 * aB D) with hcA
  set V12 : ℝ := (4 * k1^2 * cO + 1) + (4 * k1^2 * cW + 1) with hV12
  set cG : ℝ := cQ + cA + V12 with hcG
  have cO0 : 0 ≤ cO := by positivity
  have cW0 : 0 ≤ cW := by positivity
  have k10 : 0 ≤ k1 := by positivity
  have k20 : 0 ≤ k2 := by positivity
  have cO20 : 0 ≤ cO2 := by positivity
  have cQ0 : 0 ≤ cQ := by positivity
  have cA0 : 0 ≤ cA := by positivity
  have V0 : 0 ≤ V12 := by positivity
  have cG0 : 0 ≤ cG := by positivity
  refine ⟨V12 + (4 * k2 * cO2 + 1) + (4 * k2 * cG + 1), min 1 (1 / (2 * (k1 + k2 + 1))), by positivity, by positivity, min_le_left _ _, fun ε h0 hl L nz => ?_⟩
  have l1 : ε < 1 := hl.trans_le (min_le_left _ _)
  have l2 : (k1 + k2 + 1) * ε ≤ 1/2 := by
    have := hl.trans_le (min_le_right _ _); rw [lt_div_iff₀ (by positivity)] at this; linarith
  have e2 : ε^2 ≤ ε := by nlinarith
  have e3 : ε^3 ≤ ε := by nlinarith [sq_nonneg ε]
  have e32 : ε^3 ≤ ε^2 := by nlinarith [sq_nonneg ε]
  have e43 : ε^4 ≤ ε^3 := by nlinarith [pow_pos h0 3]
  have q1 : 24 * g1 D * 4^3 * ε ≤ 1/2 := by rw [← hk1]; nlinarith
  have q2 : 24 * g2 D * 2^3 * ε^2 ≤ 1/2 := by rw [← hk2]; nlinarith
  -- first rotation
  have oO : Ok false (mk Link.set fun e => -Oe D L e) := ok_mk (fun e => .neg (Oe_al hD e)) set_ne (fun e => .neg (Oe_cs hD e)) fun e => by simpa using (Oe_hm e).neg
  have oW : Ok false (mk Link.set (We D L)) := ok_mk We_al set_ne We_cs fun e => by simpa using We_hm e
  obtain ⟨V1, v1o, v1n, v1e⟩ := rotB (gn1 hD) (θ := 4) (by norm_num) (ok_H0 (D := D)) oO (by rw [tot_H0, br1 hD, tot_mk, Finset.sum_neg_distrib]) h0.le q1 cO0
    (nm_edge (θ := 2*4) (by norm_num) (a := 2 * wc' D) (by positivity) fun e => (opN_neg _).trans (Oe_le hD e)) 2 (δ := ε^3) (by positivity)
  obtain ⟨V2, v2o, v2n, v2e⟩ := rotA (gn1 hD) (θ := 4) (by norm_num) oW h0.le q1 cW0
    (nm_edge (θ := 2*4) (by norm_num) (a := wc' D) (by positivity) fun e => We_le e) 2 (δ := ε^2) (by positivity)
  rw [tot_H0] at v1e; rw [tot_mk] at v2e
  -- `Φ_G`
  have oQ : Ok false (mk Link.set fun e => We D L e - Oe D L e) := ok_mk (fun e => .sub (We_al e) (Oe_al hD e)) set_ne (fun e => (We_cs e).sub (Oe_cs hD e)) fun e => by simpa using (We_hm e).sub (Oe_hm e)
  have p4 : ∀ m : ℕ, (0:ℝ) ≤ 4^m := fun m => by positivity
  have oG := ((oQ.smul ε).add ((A2_ok hD).smul (ε^2))).add (v1o.add (v2o.smul ε))
  have nV12 : Nm (fun m => (4:ℝ)^m) (fun X => V1 X + (ε:ℂ) • V2 X) (V12 * ε^3) := by
    refine (v1n.add (v2n.smul p4 ε h0.le) p4).mono (fun _ => le_rfl) (le_of_eq ?_)
    rw [hV12, ← hk1]; ring
  have nG : Nm (fun m => (2*2:ℝ)^m) (fun X => ((ε:ℂ) • (mk Link.set fun e => We D L e - Oe D L e) X + ((ε^2:ℝ):ℂ) • mk pU (A2' D L) X) + (V1 X + (ε:ℂ) • V2 X)) (cG * ε) := by
    have p4' : ∀ m : ℕ, (0:ℝ) ≤ (2*2)^m := fun m => by positivity
    have a := nm_edge (L := L) (F := fun e => We D L e - Oe D L e) (θ := 2*2) (by norm_num) (a := 3 * wc' D) (by positivity) fun e => (opN_sub _ _).trans (by have := We_le (D := D) e; have := Oe_le hD e; linarith)
    have b := nm_pair (L := L) (F := A2' D L) (θ := 2*2) (by norm_num) a0 (fun p => A2_le hD _ _) fun p h => A2_far hD h
    refine (((a.smul p4' ε h0.le).add (b.smul p4' (ε^2) (by positivity)) p4').add (nV12.mono (fun m => by norm_num) le_rfl) p4').mono (fun _ => le_rfl) ?_
    rw [← hcQ, ← hcA, hcG]; nlinarith [mul_le_mul_of_nonneg_left e2 cA0, mul_le_mul_of_nonneg_left e3 V0]
  -- second rotation
  obtain ⟨V3, v3o, v3n, v3e⟩ := rotB (gn2 hD) (θ := 2) (by norm_num) (ok_H0 (D := D)) (O2_ok hD (L := L)) (by rw [tot_H0, br2 hD, tot_mk, Finset.sum_neg_distrib]) (sq_nonneg ε) q2 cO20
    (nm_pair (θ := 2*2) (by norm_num) (a := 2 * aB D) (by positivity) (fun p => (opN_neg _).trans (by
      unfold O2; split_ifs
      · exact (offX_le hD _ _).trans (by have := A2_le hD p.1 p.2; linarith)
      · rw [opN_zero']; positivity)) fun p h => by unfold O2; rw [if_neg h, neg_zero]) 1 (δ := ε^3) (by positivity)
  obtain ⟨V4, v4o, v4n, v4e⟩ := rotA (gn2 hD) (θ := 2) (by norm_num) oG (sq_nonneg ε) q2 (by positivity : 0 ≤ cG * ε) nG 1 (δ := ε^3) (by positivity)
  rw [tot_H0] at v3e
  have p2 : ∀ m : ℕ, (0:ℝ) ≤ 2^m := fun m => by positivity
  refine ⟨_, ((v1o.add (v2o.smul ε)).add v3o).add v4o, ?_, ?_⟩
  · refine (((nV12.mono (fun m => pow_le_pow_left₀ (by norm_num) (by norm_num) m) le_rfl).add v3n p2).add v4n p2).mono (fun _ => le_rfl) ?_
    have x1 : 4 * ε^2 * (24 * g2 D * 2^3 * ε^2)^1 * cO2 = (4 * k2 * cO2) * ε^4 := by rw [hk2]; ring
    have x2 : 4 * (24 * g2 D * 2^3 * ε^2)^1 * (cG * ε) = (4 * k2 * cG) * ε^3 := by rw [hk2]; ring
    rw [x1, x2]; have := mul_le_mul_of_nonneg_left e43 (show 0 ≤ 4 * k2 * cO2 by positivity); nlinarith
  · have eU : Urot D L ε = Et (tot (iS2 D L)) (ε^2) * Et (tot (iS1 D L)) ε := by rw [tot_S1, tot_S2]; rfl
    have cc : ∀ A : FOp L, cj (Urot D L ε) A = cj (Et (tot (iS2 D L)) (ε^2)) (cj (Et (tot (iS1 D L)) ε) A) := fun A => by
      rw [eU]; unfold cj; rw [conjTranspose_mul]; simp only [mul_assoc]
    -- after the first rotation
    have t1 : cj (Et (tot (iS1 D L)) ε) (H0 D L + (ε:ℂ) • WW D L) = H0 D L + tot (fun X => ((ε:ℂ) • (mk Link.set fun e => We D L e - Oe D L e) X + ((ε^2:ℝ):ℂ) • mk pU (A2' D L) X) + (V1 X + (ε:ℂ) • V2 X)) := by
      rw [cj_add, cj_smul, v1e, show WW D L = ∑ e, We D L e from rfl, v2e, tot_add, tot_add, tot_add, tot_smul, tot_smul, tot_smul, tot_mk, tot_mk, ← br1W]
      rw [tay3, tay2, br1 hD]
      have eB : ∑ e, Be D L e = ∑ e, We D L e - (1/2:ℂ) • ∑ e, Oe D L e := by unfold Be; rw [Finset.sum_sub_distrib, Finset.smul_sum]; rfl
      rw [eB, Finset.sum_sub_distrib]
      generalize ∑ e, We D L e = W; generalize ∑ e, Oe D L e = O; generalize tot (iS1 D L) = S; generalize tot V1 = X1; generalize tot V2 = X2
      rw [ofR_sq]; generalize Complex.ofReal ε = z; unfold brk
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]; module
    rw [cc, t1, cj_add, v3e, v4e]; repeat rw [tot_add]
    rw [ tot_smul, tot_smul, tot_smul, tot_mk, tot_mk]
    rw [tay2, tay1, br2 hD]
    rw [Finset.sum_sub_distrib (f := A2' D L)]
    generalize ∑ e, (We D L e - Oe D L e) = W; generalize ∑ p, O2 D L p = O; generalize ∑ p, A2' D L p = A; generalize tot V1 = X1; generalize tot V2 = X2; generalize tot V3 = X3; generalize tot V4 = X4
    rw [ofR_sq]; generalize Complex.ofReal ε = z; module
/-- the rotation moves `D_x` by `O(ε)` -/
theorem rot_D : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ (L : ℕ) [NeZero L] (x : Site L), opN (cj (Urot D L ε) (Dt L x) - Dt L x) ≤ C * ε := by
  have g10 : 0 ≤ g1 D := by have := wc_nn D; unfold g1; positivity
  have g20 : 0 ≤ g2 D := by have := aB_nn D; unfold g2; positivity
  refine ⟨16 * g1 D + 16 * g2 D, by positivity, fun ε h0 h1 L _ x => ?_⟩
  have key : ∀ {Ψ : IA L} {s : ℝ}, Gn Ψ s → ∀ η, 0 ≤ η → opN (cj (Et (tot Ψ) η) (Dt L x) - Dt L x) ≤ 16 * s * η := by
    intro Ψ s hG η hη
    have t := taylor (tot_sk hG.ok) 1 (Dt L x) η hη
    have e1 : tay (tot Ψ) (Dt L x) 1 η = Dt L x := by unfold tay; simp [adn]
    have e2 : adn (tot Ψ) 1 (Dt L x) = ∑ Y, if x ∈ Y then brk (Ψ Y) (Dt L x) else 0 := by
      show brk (tot Ψ) (Dt L x) = _
      unfold tot brk; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun Y _ => ?_
      split_ifs with h
      · rfl
      · have := (hG.ok.al Y).comm (oT_inj L) (Finset.disjoint_singleton_right.mpr h) (Al.Dop (Finset.mem_singleton_self x) : Al (oT L) {x} false (Dt L x))
        exact sub_eq_zero.mpr this
    have b : opN (adn (tot Ψ) 1 (Dt L x)) ≤ 16 * s := by
      rw [e2]; refine (opN_sum _ _).trans ?_
      have := hG.nm x
      calc _ ≤ ∑ Y, 16 * (if x ∈ Y then 1 * opN (Ψ Y) else 0) := by
            refine Finset.sum_le_sum fun Y _ => ?_
            split_ifs
            · refine (brk_opN _ _).trans ?_
              have := Dop_le (oT_inj L) x; have := opN_nonneg (Ψ Y); unfold Dt; nlinarith
            · rw [opN_zero']; simp
        _ ≤ _ := by rw [← Finset.mul_sum]; linarith
    rw [e1] at t; refine t.trans ?_; norm_num; nlinarith
  have k1 := key (gn1 hD) ε h0; have k2 := key (gn2 hD) (ε^2) (sq_nonneg ε)
  have eU : Urot D L ε = Et (tot (iS2 D L)) (ε^2) * Et (tot (iS1 D L)) ε := by rw [tot_S1, tot_S2]; rfl
  have cc : cj (Urot D L ε) (Dt L x) - Dt L x = cj (Et (tot (iS2 D L)) (ε^2)) (cj (Et (tot (iS1 D L)) ε) (Dt L x) - Dt L x) + (cj (Et (tot (iS2 D L)) (ε^2)) (Dt L x) - Dt L x) := by
    rw [eU, cj_sub]; unfold cj; rw [conjTranspose_mul]; simp only [mul_assoc]; abel
  have u := Et_unit (tot_sk (gn2 hD (L := L)).ok) (ε^2)
  rw [cc]; refine (opN_add _ _).trans ((add_le_add ((opN_unit u.1 u.2 _).trans k1) k2).trans ?_)
  have : ε^2 ≤ ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this g20]
#print axioms SW
#print axioms rot_D
end FH.HX
