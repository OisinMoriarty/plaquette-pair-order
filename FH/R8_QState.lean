/-
FH.R8_QState. The G and D kernels agree in a fixed box. The distinction
between the two suprema is placement of the boxes and the strip width.
-/
import FH.R8_QRate
import FH.R8_GP
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8.Q
open FH FH.DR FH.T.U
open FHG (Model Fix3 Pref prm)
open FH.T (caseOf)
local notation "er" => ENNReal.ofReal

structure Point (M : Model) (F : Fix3) (Cp : ℝ) (c : DConst) (m : FHGR.Mem) (S : State) : Prop where
  hd : 1 ≤ m.R
  eq : ∃ p, S = st (setP (caseOf M F m.q m.μ m.m m.R ⊤ ⊤) p)
  ok : StateOk F.X.P₀ c S
  pot : KQ.Sup S (Pref M F m.q m.μ m.R)
  press : |S.P.p - (prm M F m.q m.μ m.m).p| ≤ Cp / m.R

variable {M : Model} {F : Fix3} {Cp : ℝ} {c : DConst} {m : FHGR.Mem} {S : State}
variable (h : Point M F Cp c m S)

include h in
lemma Point.fixed (h0 : 0 ≤ c.str) : Fixed S c.str c.cμ (Pref M F m.q m.μ m.R) := by
  refine ⟨h.pot, h.ok.mu, ?_, h0⟩
  have ν := abs_le.1 h.ok.d1.nu
  rw [abs_le]
  constructor <;> linarith [ν.1, ν.2]

include h in
lemma Point.amp : aR S.P m.R = m.a F := by unfold aR; rw [h.ok.same.γ]; rfl

include h in
lemma Point.z_eq (b : V3_D) (Q : Box) (lam : Record) :
    Zfree S b .open_ Q lam = FHGR.Zu M F m.q m.μ m.m m.R 0 b .open_ Q lam (fun _ => 1) := by
  rw [KQ.zfree_zo h.pot]
  obtain ⟨p, rfl⟩ := h.eq
  rfl

include h in
lemma Point.cvx (hz : FHGR.U.X.HolZ M) (h0 : 0 ≤ c.str) (j : ℕ)
    (x y : V3_D) (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (hab : α + β = 1)
    (hx : n3 (aR S.P m.R • x) ≤ 1) (hy : n3 (aR S.P m.R • y) ≤ 1)
    (hw : n3 (aR S.P m.R • (fun i => α * x i + β * y i)) ≤ 1) :
    val S c.str m.R j (fun i => α * x i + β * y i) ≤
      α * val S c.str m.R j x + β * val S c.str m.R j y := by
  have hD := zero_lt_one.trans_le h.hd
  have f := h.fixed h0
  have p : FHGR.U.PotOkM m.q.ε₀ (Pref M F m.q m.μ m.R) := by
    have a := h.pot.2
    obtain ⟨p, rfl⟩ := h.eq
    exact a
  apply (val_le_iff f hD hw j).2
  let a := aR S.P m.R
  have e : a • (fun i => α * x i + β * y i) =
      (fun i => α * (a • x) i + β * (a • y) i) := by funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have pw : ∀ r s : ℝ, 0 ≤ s → FHG.er (Real.exp r) ^ s = FHG.er (Real.exp (s * r)) := fun r s hs => by
    unfold FHG.er
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hs, ← Real.exp_mul, mul_comm]
  unfold openSup
  refine iSup₂_le fun lam hl => K.up_iff.2 ?_
  have bd (v : V3_D) (hv : n3 (aR S.P m.R • v) ≤ 1) :
      FHGR.Zu M F m.q m.μ m.m m.R 0 (a • v) .open_ (Qj m.R j) lam (fun _ => 1) ≤
      FHG.er (Real.exp (total S m.R j (val S c.str m.R j v))) := by
    rw [← h.z_eq]
    apply K.up_iff.1
    exact (le_iSup₂_of_le lam hl le_rfl).trans (val_eq f hD hv j).le
  rw [h.z_eq, e]
  refine (hz _ _ _ _ _ _ _ _ _ _ _ _ p ha hb hab).trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow (bd x hx) ha.le) (ENNReal.rpow_le_rpow (bd y hy) hb.le)).trans (le_of_eq ?_))
  rw [pw _ _ ha.le, pw _ _ hb.le, FHGR.er_exp_add]
  unfold FHG.er
  congr 2
  have : β = 1 - α := by linarith
  rw [this]
  unfold total
  ring

lemma DN_eq (D : ℝ) (j : ℕ) : ((FHGR.DN j D : ℕ) : ℝ) = side D j := (FHGR.Dj_eq j D).symm

lemma side_pos {D : ℝ} {j : ℕ} (hj : 1 ≤ dIdx D j) : 0 < FHGR.DN j D :=
  Nat.mul_pos (by decide : 0 < b₀) hj

lemma exact_origin {D : ℝ} {j : ℕ} (hj : 1 ≤ dIdx D j) :
    (Qj D j).IsCube ∧ (Qj D j).s = side D j ∧ ((Qj D j).L1 : ℝ) = side D j ∧
      (Qj D j).vol = (side D j) ^ 3 := by
  refine ⟨?_, KQ.cb_len hj, ?_, KQ.cb_vol hj⟩
  · refine ⟨⟨by simp [Qj, cubeBox], by simp [Qj, cubeBox], dvd_mul_right _ _, dvd_mul_right _ _⟩,
      rfl, ?_, rfl⟩
    simp only [Qj, cubeBox]
    push_cast
    rw [sub_self, abs_zero]
    positivity
  · simp [Qj, cubeBox, side, max_eq_left hj]

include h in
lemma Point.price {j : ℕ} (hs : side m.R j ≤ m.R) :
    |(S.P.p - (prm M F m.q m.μ m.m).p) * (side m.R j) ^ 3| ≤
      |Cp| * (side m.R j) ^ 2 := by
  have hD := zero_lt_one.trans_le h.hd
  have hd : 0 ≤ side m.R j := by unfold side; positivity
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (side m.R j) ^ 3 by positivity)]
  calc
    _ ≤ |Cp| / m.R * (side m.R j) ^ 3 := mul_le_mul_of_nonneg_right
      (h.press.trans (div_le_div_of_nonneg_right (le_abs_self _) hD.le)) (by positivity)
    _ = |Cp| * (side m.R j) ^ 2 * (side m.R j / m.R) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hD).2 hs)

include h in
lemma Point.upper {j : ℕ} {z : V3_D} {u ε : ℝ}
    (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hj : 1 ≤ dIdx m.R j) (hs : side m.R j ≤ m.R)
    (hb : n3 (aR S.P m.R • z) ≤ 1)
    (he : |Cp| * (side m.R j) ^ 2 ≤ ε * ((m.a F) ^ 2 * (side m.R j) ^ 3))
    (hu : FHGR.rat M F m j z ≤ (u : EReal)) :
    val S c.str m.R j z ≤ u + ε := by
  have hD := zero_lt_one.trans_le h.hd
  apply (val_le_iff (h.fixed h0) hD hb j).2
  obtain ⟨sq, l1, l2, hv⟩ := exact_origin hj
  apply KQ.unr_half h16
  intro lam hl
  have sup := (FHGR.rat_le hD (side_pos hj)).1 hu
  rw [DN_eq] at sup
  have bd := FHGR.le_of_upper (FHGR.supL_le.1 sup _ lam sq l1 l2 hl)
  rw [h.z_eq, h.amp]
  refine bd.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  unfold total
  dsimp only
  rw [hv, h.amp]
  linarith only [he, (abs_le.1 (h.price hs)).1]

include h in
lemma Point.parent {j : ℕ} {z : V3_D} {u ε K : ℝ}
    (hj : 1 ≤ dIdx m.R j) (hs : side m.R j ≤ m.R)
    (he : (K + |Cp|) * (side m.R j) ^ 2 ≤ ε * ((m.a F) ^ 2 * (side m.R j) ^ 3))
    (hu : ∀ Q : Box, Q.IsCube → Q.s = side m.R j → (Q.L1 : ℝ) = side m.R j →
      openSup S 16 Q (aR S.P m.R • z) ≤
      (((S.P.p + aR S.P m.R ^ 2 * u) * Q.vol + K * (side m.R j) ^ 2 : ℝ) : EReal)) :
    FHGR.rat M F m j z ≤ ((u + ε : ℝ) : EReal) := by
  have hD := zero_lt_one.trans_le h.hd
  apply (FHGR.rat_le hD (side_pos hj)).2
  rw [DN_eq]
  apply FHGR.supL_le.2
  intro Q lam sq l1 l2 hl
  have hw : Unrestricted 16 Q lam := fun a ha => (hl a ha).2
  have bd := hu Q sq l1 l2
  rw [h.amp] at bd
  have e : (fun i => m.a F * z i) = m.a F • z := rfl
  rw [e, ← h.z_eq]
  refine (le_iSup₂_of_le lam hw le_rfl).trans (bd.trans (EReal.coe_le_coe_iff.2 ?_))
  rw [FHGR.Q_vol sq l1 l2]
  linarith only [he, (abs_le.1 (h.price hs)).2]

end FH.R8.Q
#print axioms FH.R8.Q.Point.upper
#print axioms FH.R8.Q.Point.parent
#print axioms FH.R8.Q.Point.cvx
