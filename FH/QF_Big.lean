/-
FH.QF_Big: **sizes** (Theorem D.14): the constants of the filling and the inequalities for large `s`; bounds of the integers on the mesh faces. No axioms, no `sorry`.
-/
import FH.QF_Tm
import FH.QF_Pb
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
theorem lvl {B : ℕ} (hB : (8192:ℝ) ≤ B) {x : ℝ} (h : (B:ℝ) ≤ x) : (B:ℝ) * 2 ^ lastLevel B x ≤ x ∧ x < 2 * B * 2 ^ lastLevel B x := by
  have B0 : (0:ℝ) < B := by linarith
  let Q : Box := ⟨0, 0, 0, 0, 0, 1, x, ⟨(0, 0), false, false, false⟩, one_pos⟩
  have a := two_pow_lastLevel_le (B := B) (Q := Q) (by exact_mod_cast B0) h
  have b := lt_two_pow_lastLevel (B := B) (Q := Q)
  rw [le_div_iff₀ B0] at a; rw [div_lt_iff₀ B0] at b
  constructor <;> [linarith; linarith]
/-- the constants -/
def Kd (B k cP κg : ℝ) : ℝ := (2 * (256 + k) + 4 * B + 104 * B ^ 2 + 32) * (6 + 2 * κg + 2 * (256 + k) + 4 * B) + (κg * (4 + κg) + 2 * cP + 4)
def Ke (B k cP κg M : ℝ) : ℝ := 1 + 6 * M ^ 3 * Kd B k cP κg
def Ku (B k cP κg M : ℝ) : ℝ := 16 * B ^ 2 * (M ^ 2 * Ke B k cP κg M + 1)
theorem numD {B k cP κg s m r j : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ k) (c0 : 0 ≤ cP) (κ0 : 0 ≤ κg) (s1 : 1 ≤ s) (m0 : 0 ≤ m) (hm : m ≤ 2 * s) (r0 : 0 ≤ r) (hr : r ≤ 2 * B) (j0 : 0 ≤ j) (hj : j ≤ 2 * Real.log s) :
    Dl (128 * j + k) r m κg (2 * cP * s) ≤ Kd B k cP κg * (s * (1 + Real.log s)) := by
  have l0 : 0 ≤ Real.log s := Real.log_nonneg s1
  have l1 : 1 + Real.log s ≤ s := by have := Real.log_le_sub_one_of_pos (show 0 < s by linarith); linarith
  set t := 1 + Real.log s with ht
  have t1 : 1 ≤ t := by linarith
  have e1 : 128 * j + k ≤ (256 + k) * t := by nlinarith
  have r2 : r ^ 2 ≤ 4 * B ^ 2 := by nlinarith
  have f1 : 2 * (128 * j + k) + 2 * r + 2 * (13 * r ^ 2 + 6) + 20 ≤ (2 * (256 + k) + 4 * B + 104 * B ^ 2 + 32) * t := by
    have : (4 * B + 104 * B ^ 2 + 32) * 1 ≤ (4 * B + 104 * B ^ 2 + 32) * t := by gcongr
    nlinarith
  have f2 : 2 * m + 2 * κg + 2 * (128 * j + k) + 2 * r + 2 ≤ (6 + 2 * κg + 2 * (256 + k) + 4 * B) * s := by
    have h1 : (256 + k) * t ≤ (256 + k) * s := by gcongr
    have h2 : (2 * κg + 4 * B + 2) * 1 ≤ (2 * κg + 4 * B + 2) * s := by gcongr
    nlinarith
  have f3 : κg * (2 * m + κg) + 2 * cP * s + 4 ≤ (κg * (4 + κg) + 2 * cP + 4) * s := by
    have h1 : κg * (2 * m + κg) ≤ κg * (2 * (2 * s) + κg * s) := by gcongr; nlinarith
    nlinarith
  have f4 : (κg * (4 + κg) + 2 * cP + 4) * s ≤ (κg * (4 + κg) + 2 * cP + 4) * (s * t) := by
    have : s ≤ s * t := le_mul_of_one_le_right (by linarith) t1
    gcongr
  unfold Dl Kd
  have f5 := mul_le_mul f1 f2 (by positivity) (by positivity)
  nlinarith
/-- hypotheses, with the lower bounds of `s` that are used -/
structure Gn (Pal : Palette) (P : Params) (Q : Box) (lam : Record) (v : Face → ℝ) (k cP a : ℝ) (qP m Jm : ℕ) : Prop where
  B8 : (8192 : ℝ) ≤ P.B
  lat : Q.OnLattice
  L1 : |(Q.L1 : ℝ) - Q.s| ≤ k
  L2 : |(Q.L2 : ℝ) - Q.s| ≤ k
  len : |Q.len - Q.s| ≤ k
  reg : Regular Pal P Q lam v
  fit : Pal.Fits P.B
  nu : |P.ν - 1| ≤ 1 / 400
  q0 : 0 < qP
  cPq : cP = b₀ * qP
  mq : b₀ * qP ∣ m
  ms : |(m : ℝ) - Q.s / 2 ^ Jm| ≤ cP / 2
  J1 : 1 ≤ Jm
  a0 : 0 < a
  s0 : 1 ≤ Q.s
  s1 : 4 * (2 ^ Jm) ^ 2 ≤ Q.s
  s2 : cP * 2 ^ Jm ≤ Q.s
  s3 : 4 * P.B * 2 ^ Jm * κG k cP Jm ≤ Q.s
  s4 : 2 * P.B * k ≤ Q.s
  s5 : 2 * P.B * 2 ^ Jm ≤ Q.s
  l1 : Ku P.B k cP (κG k cP Jm) (2 ^ Jm) * (1 + Real.log Q.s) ≤ Q.s / 2
/-- the levels -/
def nn' (P : Params) (m : ℕ) : ℕ := lastLevel P.B (m : ℝ)
def JQ (P : Params) (Q : Box) : ℕ := lastLevel P.B Q.s
def rQ (P : Params) (Q : Box) : ℝ := Q.s / 2 ^ JQ P Q
section
variable {Pal : Palette} {P : Params} {Q : Box} {lam : Record} {v : Face → ℝ} {k cP a : ℝ} {qP m Jm : ℕ} (H : Gn Pal P Q lam v k cP a qP m Jm)
include H
theorem Gn.basic : 0 ≤ k ∧ 0 < cP ∧ 0 ≤ κG k cP Jm ∧ (m : ℝ) ≤ 2 * (Q.s / 2 ^ Jm) ∧ Q.s / 2 ^ Jm / 2 ≤ m ∧ (P.B : ℝ) ≤ m ∧ (m : ℝ) ≤ 2 * Q.s := by
  have k0 : 0 ≤ k := (abs_nonneg _).trans H.L1
  have b0 : 0 < cP := by
    have : 0 < b₀ * qP := Nat.mul_pos (by norm_num [b₀]) H.q0
    rw [H.cPq]; exact_mod_cast this
  have M1 : (1:ℝ) ≤ 2 ^ Jm := one_le_pow₀ (by norm_num)
  have M0 : (0:ℝ) < 2 ^ Jm := by linarith
  have c1 : cP ≤ Q.s / 2 ^ Jm := by rw [le_div_iff₀ M0]; exact H.s2
  have c2 : (P.B : ℝ) ≤ Q.s / 2 ^ Jm / 2 := by rw [div_div, le_div_iff₀ (by positivity)]; linarith [H.s5]
  have c3 : Q.s / 2 ^ Jm ≤ Q.s := div_le_self (by linarith [H.s0]) M1
  have ms := abs_le.1 H.ms
  refine ⟨k0, b0, by unfold κG; positivity, by linarith [ms.2], by linarith [ms.1], by linarith [ms.1], by linarith [ms.2]⟩
theorem Gn.lv : ((P.B : ℝ) * 2 ^ nn' P m ≤ m ∧ (m : ℝ) < 2 * P.B * 2 ^ nn' P m) ∧ (P.B : ℝ) * 2 ^ JQ P Q ≤ Q.s ∧ Q.s < 2 * P.B * 2 ^ JQ P Q := by
  obtain ⟨k0, b0, κ0, m1, m2, m3, m4⟩ := H.basic
  have M1 : (1:ℝ) ≤ 2 ^ Jm := one_le_pow₀ (by norm_num)
  have b8 := H.B8
  exact ⟨lvl H.B8 m3, lvl H.B8 (by have := H.s5; nlinarith)⟩
theorem Gn.hm : Hm Q k cP qP m Jm (nn' P m) := by
  obtain ⟨k0, b0, κ0, m1, m2, m3, m4⟩ := H.basic
  obtain ⟨⟨l1, l2⟩, -⟩ := H.lv
  have b8 := H.B8
  have M0 : (0:ℝ) < 2 ^ Jm := by positivity
  have p0 : (0:ℝ) < 2 ^ nn' P m := by positivity
  refine ⟨H.lat, H.L1, H.L2, H.len, H.q0, H.cPq, H.mq, H.ms, H.J1, ?_, ?_⟩
  · have e : 2 * P.B * κG k cP Jm ≤ Q.s / 2 ^ Jm / 2 := by rw [div_div, le_div_iff₀ (by positivity)]; linarith [H.s3]
    have : 2 * (P.B:ℝ) * κG k cP Jm < 2 * P.B * 2 ^ nn' P m := by linarith
    exact (lt_of_mul_lt_mul_left this (by positivity)).le
  · rw [le_div_iff₀ p0]; nlinarith
theorem Gn.nq : NQ Q k (JQ P Q) (rQ P Q) ∧ (P.B:ℝ) ≤ rQ P Q ∧ rQ P Q ≤ 2 * P.B := by
  obtain ⟨-, l1, l2⟩ := H.lv
  have b8 := H.B8
  have p0 : (0:ℝ) < 2 ^ JQ P Q := by positivity
  have a1 : (P.B:ℝ) ≤ rQ P Q := by unfold rQ; rw [le_div_iff₀ p0]; exact l1
  refine ⟨⟨H.lat, H.L1, H.L2, H.len, ?_, rfl, by linarith⟩, a1, by unfold rQ; rw [div_le_iff₀ p0]; exact l2.le⟩
  have : 2 * (P.B:ℝ) * k < 2 * P.B * 2 ^ JQ P Q := by linarith [H.s4]
  exact (lt_of_mul_lt_mul_left this (by positivity)).le
theorem Gn.jq : ((JQ P Q : ℕ) : ℝ) ≤ 2 * Real.log Q.s ∧ (2:ℝ) ^ JQ P Q ≤ Q.s := by
  obtain ⟨-, l1, -⟩ := H.lv
  have b8 := H.B8
  have p0 : (0:ℝ) < 2 ^ JQ P Q := by positivity
  have h : (2:ℝ) ^ JQ P Q ≤ Q.s := by nlinarith
  refine ⟨?_, h⟩
  have := Real.log_le_log p0 h
  rw [Real.log_pow] at this
  have l2 : (1:ℝ) / 2 ≤ Real.log 2 := by have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num); norm_num at this ⊢; linarith
  have : (0:ℝ) ≤ JQ P Q := Nat.cast_nonneg _
  nlinarith
/-- the total error -/
theorem Gn.er : 1 + 6 * ((2 ^ Jm : ℕ) : ℝ) ^ 3 * Dl (128 * (JQ P Q : ℕ) + k) (rQ P Q) m (κG k cP Jm) (2 * cP * Q.s) ≤ Ke P.B k cP (κG k cP Jm) (2 ^ Jm) * (Q.s * (1 + Real.log Q.s)) := by
  obtain ⟨k0, b0, κ0, m1, m2, m3, m4⟩ := H.basic
  obtain ⟨-, r1, r2⟩ := H.nq
  have b8 := H.B8
  have s0 := H.s0
  have l0 := Real.log_nonneg s0
  have d := numD (B := P.B) (by linarith) k0 b0.le κ0 s0 (Nat.cast_nonneg m) m4 (by linarith) r2 (Nat.cast_nonneg _) H.jq.1
  have st : 1 ≤ Q.s * (1 + Real.log Q.s) := by nlinarith
  unfold Ke; push_cast
  calc _ ≤ 1 + 6 * (2 ^ Jm : ℝ) ^ 3 * (Kd P.B k cP (κG k cP Jm) * (Q.s * (1 + Real.log Q.s))) := by gcongr
    _ ≤ _ := by nlinarith
theorem Gn.et : |(m : ℝ) ^ 2 - Q.s ^ 2 / ((2 ^ Jm : ℕ) : ℝ) ^ 2| ≤ 2 * cP * Q.s := by
  obtain ⟨k0, b0, κ0, m1, m2, m3, m4⟩ := H.basic
  have s0 := H.s0
  have M1 : (1:ℝ) ≤ 2 ^ Jm := one_le_pow₀ (by norm_num)
  have c3 : Q.s / 2 ^ Jm ≤ Q.s := div_le_self (by linarith) M1
  have c4 : 0 ≤ Q.s / 2 ^ Jm := by positivity
  push_cast
  have : (m : ℝ) ^ 2 - Q.s ^ 2 / (2 ^ Jm) ^ 2 = ((m : ℝ) - Q.s / 2 ^ Jm) * (m + Q.s / 2 ^ Jm) := by field_simp; ring
  rw [this, abs_mul, abs_of_nonneg (show 0 ≤ (m:ℝ) + Q.s / 2 ^ Jm by positivity)]
  calc _ ≤ cP / 2 * (2 * Q.s + Q.s) := by gcongr; exact H.ms
    _ ≤ _ := by nlinarith
/-- anchors -/
theorem Gn.vb {h : ℝ} (hh : ∀ f, |meanNorm P a Q lam f| ≤ h) (f : Face) : |v f| * rQ P Q ^ 2 ≤ 16 * P.B ^ 2 * h * a + 16 * P.B ^ 2 * (1 + Real.log Q.s) / Q.s := by
  obtain ⟨-, r1, r2⟩ := H.nq
  have b8 := H.B8
  have s0 := H.s0
  have a0 := H.a0
  have l0 := Real.log_nonneg s0
  have s2 : 0 < Q.s ^ 2 := by positivity
  have h0 : 0 ≤ h := (abs_nonneg _).trans (hh f)
  have fr := (H.reg.face f).r1 ⟨f, 0, 0, 0⟩ (by unfold allTiles; exact Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), mem_tilesAt_D.2 ⟨rfl, by norm_num, by norm_num⟩⟩) rfl
  have wd : (⟨f, 0, 0, 0⟩ : Tile).width Q = Q.s := by unfold Tile.width; simp
  rw [wd] at fr
  have g := hh f; unfold meanNorm at g
  rw [abs_div, abs_of_pos (show 0 < a * Q.s ^ 2 by positivity), div_le_iff₀ (by positivity)] at g
  have e : |v f| * Q.s ^ 2 ≤ h * (a * Q.s ^ 2) + 4 := by
    have := abs_sub_le (v f * Q.s ^ 2) (flux P Q lam ⟨f, 0, 0, 0⟩) 0
    rw [sub_zero, sub_zero, abs_mul, abs_of_pos s2, abs_sub_comm] at this; linarith
  have e2 : |v f| ≤ h * a + 4 * ((1 + Real.log Q.s) / Q.s) := by
    have : |v f| ≤ h * a + 4 / Q.s ^ 2 := by
      rw [← sub_le_iff_le_add', le_div_iff₀ s2]; nlinarith
    refine this.trans ?_
    have : 4 / Q.s ^ 2 ≤ 4 * ((1 + Real.log Q.s) / Q.s) := by
      rw [mul_div_assoc', div_le_div_iff₀ s2 (by linarith)]
      have : 1 ≤ (1 + Real.log Q.s) * Q.s := by nlinarith
      nlinarith
    linarith
  have r3 : rQ P Q ^ 2 ≤ 4 * P.B ^ 2 := by nlinarith
  calc _ ≤ (h * a + 4 * ((1 + Real.log Q.s) / Q.s)) * (4 * P.B ^ 2) := by gcongr
    _ ≤ _ := by have : 0 ≤ h * a * P.B ^ 2 := by positivity
                rw [mul_div_assoc]; nlinarith
theorem Gn.rr : ((2 ^ nn' P m : ℕ) : ℝ) ≤ m ∧ ∀ X : ℝ, 0 ≤ X → X / ((2 ^ nn' P m : ℕ) : ℝ) ^ 2 ≤ 16 * P.B ^ 2 * (2 ^ Jm) ^ 2 * (X / Q.s ^ 2) := by
  obtain ⟨k0, b0, κ0, m1, m2, m3, m4⟩ := H.basic
  obtain ⟨⟨l1, l2⟩, -⟩ := H.lv
  have b8 := H.B8
  have s0 := H.s0
  have p0 : (0:ℝ) < 2 ^ nn' P m := by positivity
  have M0 : (0:ℝ) < 2 ^ Jm := by positivity
  push_cast
  refine ⟨by nlinarith, fun X hX => ?_⟩
  have e : Q.s ≤ 4 * P.B * 2 ^ Jm * 2 ^ nn' P m := by
    rw [div_div, div_le_iff₀ (by positivity)] at m2
    have := mul_le_mul_of_nonneg_right l2.le (show (0:ℝ) ≤ 2 ^ Jm * 2 by positivity)
    nlinarith
  have e2 : Q.s ^ 2 ≤ 16 * P.B ^ 2 * (2 ^ Jm) ^ 2 * (2 ^ nn' P m) ^ 2 := by
    calc _ ≤ (4 * (P.B:ℝ) * 2 ^ Jm * 2 ^ nn' P m) ^ 2 := by gcongr
      _ = _ := by ring
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left e2 hX; linarith
/-- widths of mesh cells and of elementary intervals -/
theorem Gn.w {θ : ℝ} (hθ : θ ∈ Set.Ico 0 cP) : MW (Gθ Q cP qP m Jm (nn' P m) θ) m (κG k cP Jm) ∧ ∀ i, ∀ b < (Gθ Q cP qP m Jm (nn' P m) θ).N, (Gθ Q cP qP m Jm (nn' P m) θ).P i (b + 1) - (Gθ Q cP qP m Jm (nn' P m) θ).P i b ≤ 3 * P.B := by
  have S := H.hm.sh hθ
  have b8 := H.B8
  constructor
  · intro i b hb
    have hb : b < 2 ^ Jm := hb
    have e1 : b + 1 - b = 1 := by omega
    have M2 := S.M2
    unfold Gθ; fin_cases i
    · have := (pm_d (lo := (Q.x1 : ℝ)) (hi := (Q.x1 : ℝ) + Q.L1) S.M2 S.κ0 S.x1.1 S.x1.2 (Nat.lt_succ_self b) hb (by omega)).1
      show |((((GG _ _ _ _ _ _ _ _).X 0 _ : ℤ) : ℝ) - (((GG _ _ _ _ _ _ _ _).X 0 _ : ℤ) : ℝ)) - _| ≤ _
      simp only [GG_x, if_true, pm_cast]; push_cast
      rw [Nat.succ_eq_add_one, e1] at this; push_cast at this; rwa [one_mul] at this
    · have := (pm_d (lo := (Q.x2 : ℝ)) (hi := (Q.x2 : ℝ) + Q.L2) S.M2 S.κ0 S.x2.1 S.x2.2 (Nat.lt_succ_self b) hb (by omega)).1
      show |((((GG _ _ _ _ _ _ _ _).X 1 _ : ℤ) : ℝ) - (((GG _ _ _ _ _ _ _ _).X 1 _ : ℤ) : ℝ)) - _| ≤ _
      simp only [GG_x, if_neg (show ¬ (1:Fin 2) = 0 by decide), pm_cast]; push_cast
      rw [Nat.succ_eq_add_one, e1] at this; push_cast at this; rwa [one_mul] at this
    · have := (pm_d S.M2 S.κ0 S.tt.1 S.tt.2 (Nat.lt_succ_self b) hb (by omega)).1
      show |((GG _ _ _ _ _ _ _ _).T _ - (GG _ _ _ _ _ _ _ _).T _) - _| ≤ _
      rw [GG_t, GG_t]
      rw [Nat.succ_eq_add_one, e1] at this; push_cast at this; rwa [one_mul] at this
  · intro i b hb
    have := (abs_le.1 (GG_w S i hb)).2
    have l2 := H.lv.1.2
    have : (m : ℝ) / 2 ^ nn' P m ≤ 2 * P.B := by rw [div_le_iff₀ (by positivity)]; exact l2.le
    unfold Gθ; linarith
end
end FH.QF
#print axioms FH.QF.Gn.er
#print axioms FH.QF.Gn.vb
#print axioms FH.QF.Gn.w
