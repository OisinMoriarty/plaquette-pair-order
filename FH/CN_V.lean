/-
FH.CN_V: copy of FH.R6_V for the corrected condition `LCrS` (FH.CN_Sep: marks separated from the flags) and the class `StartS`; only the statement of (C12) and the invariant `LokS` differ. No axioms, no `sorry`.
-/
import FH.CN_GA
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6.CN
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
theorem book0 {L : Label M g} (h : 0 ≤ L.A) (c₀ : ℝ) : 0 ≤ L.book c₀ := mul_nonneg h (Real.exp_pos _).le
/-- labels that come near `z`: their weighted values sum to the number of cells near `z` -/
theorem near_sum {Cv lamb : ℝ} (hx : Gx M Cv) (h0 : ∀ a, 0 ≤ (F.lab a).A) (hB : BLe c F lamb 1) (z : M.Cell) {ρ : ℝ} (hρ : 1 ≤ ρ) (T : Finset F.ι) (hT : ∀ a ∈ T, ∃ z' ∈ (F.lab a).S, M.dist z z' ≤ ρ) :
    ∑ a ∈ T, (F.lab a).book c.c₀ * Real.exp (lamb * (F.lab a).m) ≤ Cv * ρ ^ 3 := by
  set N := Finset.univ.filter fun z' => M.dist z z' ≤ ρ
  let v : F.ι → ℝ := fun a => (F.lab a).book c.c₀ * Real.exp (lamb * (F.lab a).m)
  have v0 : ∀ a, 0 ≤ v a := fun a => mul_nonneg (book0 (h0 a) _) (Real.exp_pos _).le
  calc ∑ a ∈ T, v a ≤ ∑ a ∈ T, ∑ z' ∈ N, (if z' ∈ (F.lab a).S then v a else 0) := Finset.sum_le_sum fun a ha => by
        obtain ⟨z', h1, h2⟩ := hT a ha
        refine le_trans ?_ (Finset.single_le_sum (f := fun z' => if z' ∈ (F.lab a).S then v a else 0) (fun z'' _ => ite_nonneg (v0 a) le_rfl) (Finset.mem_filter.2 ⟨Finset.mem_univ z', h2⟩))
        simp only [if_pos h1]; exact le_rfl
    _ = ∑ z' ∈ N, ∑ a ∈ T, (if z' ∈ (F.lab a).S then v a else 0) := Finset.sum_comm
    _ ≤ ∑ z' ∈ N, 1 := Finset.sum_le_sum fun z' _ => by
        rw [← Finset.sum_filter]; exact hB z' _ fun a ha => (Finset.mem_filter.1 ha).2
    _ = N.card := by simp
    _ ≤ _ := hx.cell_card z ρ hρ
/-- the constants with the sharp constant of (C17) -/
def cV (c : Cst) : Cst := { c with C4 := 4374 * c.Cv }
theorem cV_ok (hc : c.Ok) : (cV c).Ok := ⟨hc.c0, hc.k, hc.v, hc.K1, hc.r, hc.n, hc.P, hc.s, ⟨hc.pos.1, hc.pos.2.1, hc.pos.2.2.1, hc.pos.2.2.2.1, by show 1 ≤ 4374 * c.Cv; linarith [hc.v]⟩⟩
theorem lam0 (hc : c.Ok) (h1 : 1 ≤ R₀) (i : ℕ) : 0 ≤ c.lam R₀ i := by
  have h := lam200 hc h1 i
  have : 0 ≤ Real.log (2 * c.Rj R₀ i) := Real.log_nonneg (by linarith [Rj1 hc h1 i])
  by_contra h'; push_neg at h'
  have := mul_neg_of_neg_of_pos h' (show (0:ℝ) < 2 ^ i by positivity)
  linarith
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀) (hk : OkC ok) (st : StartS mG ok agree c R₀ j U F)
include hM hc th hk st
/-- cells of an eligible label near a cell of `B(a_A, mR)` -/
theorem el_near {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) {ρ : ℝ} (hρ : c.Rj R₀ j / 20 ≤ ρ) {z : M.Cell} (hz : z ∈ M.B (F.lab a).anchor ρ) : ∃ z' ∈ (F.lab a).S, M.dist z z' ≤ 2 * ρ + 1 := by
  have hE := El.of hM hc th st a ha
  obtain ⟨z', h⟩ := hE.o.conn.1
  exact ⟨z', h, dist_ball hM (by linarith [Rj0 hc th.h1 j]) hz (hM.bgeo.mono _ _ _ hρ (hE.S h))⟩
/-- **(C17) at stage `j`**, constant `4374 C_v` -/
theorem V17 : FH.C.C17 (cV c) R₀ (j + 1) (Vpot U F (c.Rj R₀ j) (2 ^ j) j) := by
  intro i hi z T hT
  have R0 := Rj0 hc th.h1 j
  have r1 := Rj1 hc th.h1 j
  rcases T.eq_empty_or_nonempty with rfl | ⟨a₀, h₀⟩
  · simp
  obtain rfl : j = i := (hT a₀ h₀).1
  let D := c.Rj R₀ j
  have A0 : ∀ a, 0 ≤ (F.lab a).A := fun a => (st.lab a).1.A0
  have l0 := lam0 hc th.h1 j
  have key : ∑ a ∈ T, dA D c.c₀ (F.lab a.1) ≤ 6 * D ^ 6 * (Real.exp (-(c.lam R₀ j * 2 ^ j)) * (c.Cv * (9 * D) ^ 3)) := by
    have h1 := near_sum hM.gx A0 st.B z (ρ := 9 * D) (by linarith) (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨z', h1, h2⟩ := el_near hM hc th hk st b.2 (ρ := 4 * D) (by show D / 20 ≤ _; linarith) (hT b hb).2
      exact ⟨z', h1, h2.trans (by linarith)⟩)
    rw [Finset.sum_map] at h1
    unfold dA; rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)) (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    show _ ≤ Real.exp (-(c.lam R₀ j * 2 ^ j)) * ((F.lab a.1).book c.c₀ * Real.exp (c.lam R₀ j * (F.lab a.1).m))
    rw [mul_left_comm, ← Real.exp_add]
    refine le_mul_of_one_le_right (book0 (A0 _) _) (Real.one_le_exp ?_)
    have : (2:ℝ) ^ j ≤ (F.lab a.1).m := by exact_mod_cast (st.lab a.1).2.1
    nlinarith
  calc ∑ a ∈ T, supN (c.del R₀ (j + 1)) ((Vpot U F D (2 ^ j) j).val a) ≤ ∑ a ∈ T, er (dA D c.c₀ (F.lab a.1)) := Finset.sum_le_sum fun a _ =>
        iSup_le fun ω => iSup_le fun G => iSup_le fun y => ENNReal.ofReal_le_ofReal (GA_le hM hc th hk st (El.of hM hc th st a.1 a.2) y.2)
    _ = er (∑ a ∈ T, dA D c.c₀ (F.lab a.1)) := (ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (by positivity) (book0 (A0 _) _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (key.trans (le_of_eq (by
        show _ = 4374 * c.Cv * D ^ 9 * Real.exp (-(c.lam R₀ j * 2 ^ j)); ring)))
theorem Vok : PotOkC agree c R₀ (j + 1) (Vpot U F (c.Rj R₀ j) (2 ^ j) j) := fun a => by
  have hE := El.of hM hc th st a.1 a.2
  have r1 := Rj1 hc th.h1 j
  refine ⟨Nat.lt_succ_self j, ?_, fun p q y hs => GA_reads hM hc th st hE hs y, fun ω G => GA_hol hM hc th hk st hE ω G, fun ω G y => GA_real hM hc th st hE ω G y, fun ω G y h => if_pos h, fun G y => GA_meas0 hM hc th st hE y G⟩
  exact (hM.bgeo.ball _ _ (by linarith)).trans (by show _ ≤ 9 * c.Rj R₀ j; linarith)
/-- **(C17) and `PotOkC` for the new potential** -/
theorem new_ok (h4 : 4374 * c.Cv ≤ c.C4) : FH.C.C17 c R₀ (j + 1) (U.add (Vpot U F (c.Rj R₀ j) (2 ^ j) j)) ∧ PotOkC agree c R₀ (j + 1) (U.add (Vpot U F (c.Rj R₀ j) (2 ^ j) j)) := by
  set V := Vpot U F (c.Rj R₀ j) (2 ^ j) j
  have h17 := V17 hM hc th hk st
  constructor
  · intro i hi z T hT
    have e : ∑ a ∈ T, supN (c.del R₀ (i + 1)) ((U.add V).val a) = ∑ a ∈ T.toLeft, supN (c.del R₀ (i + 1)) (U.val a) + ∑ a ∈ T.toRight, supN (c.del R₀ (i + 1)) (V.val a) := by
      have h := Finset.sum_disjSum T.toLeft T.toRight (fun a => supN (c.del R₀ (i + 1)) ((U.add V).val a))
      rw [Finset.toLeft_disjSum_toRight] at h
      exact h
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · have : T.toRight = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
        have := (hT _ (Finset.mem_toRight.1 ha)).1; exact absurd (show j = i from this) (by omega)
      rw [this, Finset.sum_empty, add_zero]
      exact st.c17 i h z _ fun a ha => hT _ (Finset.mem_toLeft.1 ha)
    · subst h
      have : T.toLeft = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
        have h1 := (hT _ (Finset.mem_toLeft.1 ha)).1
        have h2 := (st.pot a).1
        exact absurd (show U.gen a = i from h1) (by omega)
      rw [this, Finset.sum_empty, zero_add]
      refine (h17 i (Nat.lt_succ_self _) z _ fun a ha => hT _ (Finset.mem_toRight.1 ha)).trans (ENNReal.ofReal_le_ofReal ?_)
      have := Rj0 hc th.h1 i
      show 4374 * c.Cv * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i)) ≤ _
      gcongr
  · rintro (a | a)
    · obtain ⟨h1, h2⟩ := st.pot a; exact ⟨h1.trans (Nat.lt_succ_self _), h2⟩
    · exact Vok hM hc th hk st a
/-- `|V[Q]| ≤ ε'_j/2 ≤ 1/2` -/
theorem Von (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) {b : M.Pt} {Q : M.Cb} (hQ : TC M b (c.Rj R₀ j) Q) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) (ω : M.Hist) (G : ML M) :
    ‖(Vpot U F (c.Rj R₀ j) (2 ^ j) j).on (M.cells Q) y ω G‖ ≤ c.eps R₀ j / 2 ∧ c.eps R₀ j / 2 ≤ 1 := by
  set V := Vpot U F (c.Rj R₀ j) (2 ^ j) j
  have R0 := Rj0 hc th.h1 j
  have r1 := Rj1 hc th.h1 j
  have cv := hc.v
  have c4 := hc.pos.2.2.2.2
  have hV := Vok hM hc th hk st
  obtain ⟨b', b0, b1, b2, b3⟩ := maj (cV_ok hc) th.h1 (V17 hM hc th hk st) (fun a => (hV a).1) (M.cells Q) (fun i => if i = j then 1 else 0) fun i => ite_nonneg zero_le_one le_rfl
  have e : ∑ i ∈ Finset.range (j + 1), (if i = j then (1:ℝ) else 0) * xj (cV c) R₀ i = xj (cV c) R₀ j := by simp
  rw [e] at b3
  have le : ∀ a, ‖(if Disjoint (V.sup a) (M.cells Q) then 0 else V.val a ω G y)‖ ≤ b' a := fun a => by
    split_ifs with h
    · rw [norm_zero]; exact b0 a
    · obtain ⟨h3, h4⟩ := b1 a h
      have e1 : (if V.gen a = j then (1:ℝ) else 0) = 1 := if_pos rfl
      rw [h4]
      refine le_trans ?_ (le_of_eq (by rw [show (if (Vpot U F (c.Rj R₀ j) (2 ^ j) j).gen a = j then (1:ℝ) else 0) = 1 from if_pos rfl, one_mul]))
      exact toR h3 hy _ _
  constructor
  · refine (tsum_of_norm_bounded b2.hasSum le).trans (b3.trans ?_)
    calc _ ≤ 8 * c.Cv * c.Rj R₀ j ^ 3 * xj (cV c) R₀ j := mul_le_mul_of_nonneg_right (card_le hM hc hQ th.h1) (xj0 (cV_ok hc) th.h1 j)
      _ = 69984 * c.Cv ^ 2 / 2 * (c.Rj R₀ j ^ 12 * Real.exp (-(c.lam R₀ j * 2 ^ j))) := by
          show 8 * c.Cv * c.Rj R₀ j ^ 3 * (4374 * c.Cv * c.Rj R₀ j ^ 9 * Real.exp (-(c.lam R₀ j * 2 ^ j))) = _; ring
      _ ≤ c.C4 / 2 * (c.Rj R₀ j ^ 12 * Real.exp (-(c.lam R₀ j * 2 ^ j))) := by gcongr
      _ = _ := by unfold Cst.eps; ring
  · have h1 := exp200 hc th.h1 j
    have h2 : c.C4 ≤ c.Rj R₀ j := by linarith [th.h2, Rj_ge0 hc th.h1 j]
    have : c.eps R₀ j ≤ 1 := by
      unfold Cst.eps
      calc _ ≤ c.Rj R₀ j * c.Rj R₀ j ^ 12 * (1 / c.Rj R₀ j ^ 200) := by gcongr
        _ = 1 / c.Rj R₀ j ^ 187 := by field_simp
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ r1
    linarith
/-- **(C18)**: `|1 - e^{-V[Q]}| ≤ ε'_j` -/
theorem res_le (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) {b : M.Pt} {Q : M.Cb} (hQ : TC M b (c.Rj R₀ j) Q) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) (ω : M.Hist) (G : ML M) :
    ‖resF U F (c.Rj R₀ j) (2 ^ j) j Q y ω G‖ ≤ c.eps R₀ j := by
  obtain ⟨h1, h2⟩ := Von hM hc th hk st h4 hQ hy ω G
  unfold resF
  rw [← norm_neg, neg_sub]
  have := Complex.norm_exp_sub_one_le (x := -(Vpot U F (c.Rj R₀ j) (2 ^ j) j).on (M.cells Q) y ω G) (by rw [norm_neg]; exact h1.trans h2)
  rw [norm_neg] at this
  linarith
theorem res_hol (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) (Q : M.Cb) (ω : M.Hist) (G : ML M) : DifferentiableOn ℂ (fun y => resF U F (c.Rj R₀ j) (2 ^ j) j Q y ω G) (Metric.ball 0 (c.del R₀ (j + 1))) := by
  have cv := hc.v
  have h2 : 2 * (cV c).C4 ≤ R₀ := by have := th.h2; show 2 * (4374 * c.Cv) ≤ R₀; nlinarith
  have hv0 := Vok hM hc th hk st
  have hv : PotOkC agree (cV c) R₀ (j + 1) (Vpot U F (c.Rj R₀ j) (2 ^ j) j) := hv0
  exact (differentiableOn_const _).sub (on_hol (c := cV c) (cV_ok hc) th.h1 h2 (V17 hM hc th hk st) hv (M.cells Q) ω G).neg.cexp
theorem res_real (Q : M.Cb) (ω : M.Hist) (G : ML M) (y : Fin 4 → ℝ) : (resF U F (c.Rj R₀ j) (2 ^ j) j Q (fun i => (y i : ℂ)) ω G).im = 0 := by
  have h := on_real (Vok hM hc th hk st) (M.cells Q) ω G y
  have h2 : (Complex.exp (-(Vpot U F (c.Rj R₀ j) (2 ^ j) j).on (M.cells Q) (fun i => (y i : ℂ)) ω G)).im = 0 := im_exp (by rw [Complex.neg_im, h, neg_zero])
  unfold resF; rw [Complex.sub_im, h2]; simp
theorem res_reads {b : M.Pt} {Q : M.Cb} (hQ : TC M b (c.Rj R₀ j) Q) {p q : M.Hist × ML M} (h : Same M agree (M.B b (32 * c.Rj R₀ j)) p q) (y : Fld) :
    resF U F (c.Rj R₀ j) (2 ^ j) j Q y p.1 p.2 = resF U F (c.Rj R₀ j) (2 ^ j) j Q y q.1 q.2 := by
  have r1 := Rj1 hc th.h1 j
  unfold resF
  rw [on_reads (Vok hM hc th hk st) (X := M.cells Q) (X' := M.B b (32 * c.Rj R₀ j)) (fun a ha z hz => ?_) (fun h hs => Same.mono hM h hs) h y]
  obtain ⟨w, h1, h2⟩ := Finset.not_disjoint_iff.1 ha
  have d := dist_ball hM (show 0 ≤ 4 * c.Rj R₀ j by linarith) h1 hz
  exact hM.bgeo.mono _ _ _ (by linarith) (hM.gx.col b _ _ w z (by linarith) (by linarith) (hQ.sub h2) d)
theorem res_meas (y : Fld) : Measurable fun p : M.Cb × M.Hist × ML M => resF U F (c.Rj R₀ j) (2 ^ j) j p.1 y p.2.1 p.2.2 :=
  measurable_const.sub (Complex.measurable_exp.comp (on_measQ hM (Vok hM hc th hk st) y).neg)
end FH.R6.CN
#print axioms FH.R6.CN.new_ok
#print axioms FH.R6.CN.res_le
#print axioms FH.R6.CN.res_hol
#print axioms FH.R6.CN.res_reads
#print axioms FH.R6.CN.res_meas
