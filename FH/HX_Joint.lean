/-
FH.HX_Joint: joint grid averages of `γ^a Z_y^b` as walk counts, without wrapping, and the bound `E[wc(γ,Z_y)] ≤ 0.06491·2^40` for every `y ≠ 0`.
-/
import FH.HX_Mom2
import FH.HX_Scal

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

lemma cnt_sum (a : ℕ) (p q : ℤ) : ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (a+1), ((a.choose i * a.choose j : ℕ) : ℝ) * (if ((i:ℤ) + j - a = p ∧ (i:ℤ) - j = q) then 1 else 0) = cnt a p q := by
  unfold cnt
  by_cases h : p.natAbs + q.natAbs ≤ a ∧ (a - (p.natAbs + q.natAbs)) % 2 = 0
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := h
    set k := (a - (p.natAbs + q.natAbs)) / 2 with hk
    have hk2 : 2 * k + p.natAbs + q.natAbs = a := by omega
    obtain ⟨i0, j0, hi, hj, ci, cj⟩ : ∃ i0 j0 : ℕ, i0 ≤ a ∧ j0 ≤ a ∧ ((i0:ℤ) + j0 - a = p ∧ (i0:ℤ) - j0 = q) ∧ a.choose i0 * a.choose j0 = a.choose k * a.choose (k + q.natAbs) := by
      have s1 : a.choose (a - k) = a.choose k := Nat.choose_symm (by omega)
      have s2 : a.choose (a - (k + q.natAbs)) = a.choose (k + q.natAbs) := Nat.choose_symm (by omega)
      rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
      · exact ⟨a - k, a - (k + q.natAbs), by omega, by omega, by omega, by rw [s1, s2]⟩
      · exact ⟨a - (k + q.natAbs), a - k, by omega, by omega, by omega, by rw [s1, s2, mul_comm]⟩
      · exact ⟨k + q.natAbs, k, by omega, by omega, by omega, by rw [mul_comm]⟩
      · exact ⟨k, k + q.natAbs, by omega, by omega, by omega, rfl⟩
    rw [Finset.sum_eq_single i0, Finset.sum_eq_single j0, if_pos ci, mul_one, cj]
    · intro j _ hj'; rw [if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro i _ hi'; exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg h]; push_cast
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    rw [if_neg (by intro hc; apply h; omega), mul_zero]
/-- sum over walks as a sum over end points -/
lemma walk_sum {a n : ℕ} (h : a ≤ n) (F : ℤ → ℤ → ℝ) : ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (a+1), ((a.choose i * a.choose j : ℕ) : ℝ) * F ((i:ℤ) + j - a) ((i:ℤ) - j) =
    ∑ p ∈ Finset.Icc (-(n:ℤ)) n, ∑ q ∈ Finset.Icc (-(n:ℤ)) n, (cnt a p q : ℝ) * F p q := by
  simp only [← cnt_sum, Finset.sum_mul]
  have e : ∀ p : ℤ, ∑ q ∈ Finset.Icc (-(n:ℤ)) n, ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (a+1), ((a.choose i * a.choose j : ℕ) : ℝ) * (if ((i:ℤ) + j - a = p ∧ (i:ℤ) - j = q) then 1 else 0) * F p q =
      ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (a+1), if (i:ℤ) + j - a = p then ((a.choose i * a.choose j : ℕ) : ℝ) * F p ((i:ℤ) - j) else 0 := by
    intro p; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    rw [Finset.sum_eq_single ((i:ℤ) - j)]
    · by_cases h : (i:ℤ) + j - a = p <;> simp [h]
    · intro q _ hq; rw [if_neg (fun h => hq h.2.symm)]; ring
    · intro h; exact absurd (Finset.mem_Icc.mpr (by omega)) h
  simp only [e]
  symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_Icc.mpr (by omega))]
lemma cnt_neg (a : ℕ) (X Y : ℤ) : cnt a (-X) (-Y) = cnt a X Y := by unfold cnt; rw [Int.natAbs_neg, Int.natAbs_neg]
lemma cnt_zero {a : ℕ} {X Y : ℤ} (h : a < X.natAbs + Y.natAbs) : cnt a X Y = 0 := by unfold cnt; rw [if_neg (by omega)]
section
variable {L : ℕ} [NeZero L]
lemma wd_z (A B : Site L) (a i j : ℕ) (hj : j ≤ a) : wd A B a i j = ((i:ℤ) + j - a) • A + ((i:ℤ) - j) • B := by
  unfold wd
  have h1 : (a - j) • B = ((a:ℤ) - j) • B := by rw [← natCast_zsmul B (a - j), Nat.cast_sub hj]
  have h2 : i • (A + B) = (i:ℤ) • (A + B) := (natCast_zsmul _ _).symm
  have h3 : j • A = (j:ℤ) • A := (natCast_zsmul _ _).symm
  have h4 : a • (A + B) = (a:ℤ) • (A + B) := (natCast_zsmul _ _).symm
  rw [h1, h2, h3, h4]; module
def cs (Y1 Y2 : ℤ) : Site L := ((Y1 : ZMod L), (Y2 : ZMod L))
/-- joint moments -/
theorem av_mom {Y1 Y2 : ℤ} (hY : 1000 * max Y1.natAbs Y2.natAbs ≤ L) (hL : 1000 ≤ L) {a b : ℕ} (ha : a ≤ 24) (hb : b ≤ 16) :
    av (fun q : Site L => gam q ^ a * Zy (cs Y1 Y2) q ^ b) = ((4:ℝ)^a * 4^b)⁻¹ * ∑ p ∈ Finset.Icc (-16:ℤ) 16, ∑ q ∈ Finset.Icc (-16:ℤ) 16, (cnt b p q : ℝ) * cnt a (p * Y1 - q * Y2) (p * Y2 + q * Y1) := by
  have h := av_joint (e1 L false) (e1 L true) (cs Y1 Y2) (perp (cs Y1 Y2)) a b
  simp only [← gam_AB, ← Zy_AB] at h
  rw [h]; congr 1
  have w1 : ∀ i j, j ∈ Finset.range (b+1) → wd (cs Y1 Y2) (perp (cs Y1 Y2)) b i j = (cs (((i:ℤ) + j - b) * Y1 - ((i:ℤ) - j) * Y2) (((i:ℤ) + j - b) * Y2 + ((i:ℤ) - j) * Y1) : Site L) := fun i j hj => by
    rw [wd_z _ _ _ _ _ (by have := Finset.mem_range.mp hj; omega)]; unfold cs perp; ext <;> simp <;> ring
  have w2 : ∀ i j, j ∈ Finset.range (a+1) → wd (e1 L false) (e1 L true) a i j = (cs ((i:ℤ) + j - a) ((i:ℤ) - j) : Site L) := fun i j hj => by
    rw [wd_z _ _ _ _ _ (by have := Finset.mem_range.mp hj; omega)]; unfold cs; ext <;> simp [e1]
  let G : ℤ → ℤ → ℤ → ℤ → ℝ := fun P Q p q => if (cs P Q + cs (p * Y1 - q * Y2) (p * Y2 + q * Y1) : Site L) = 0 then 1 else 0
  have e : ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (a+1), ∑ i' ∈ Finset.range (b+1), ∑ j' ∈ Finset.range (b+1),
      ((a.choose i * a.choose j * (b.choose i' * b.choose j') : ℕ) : ℝ) * (if wd (e1 L false) (e1 L true) a i j + wd (cs Y1 Y2) (perp (cs Y1 Y2)) b i' j' = 0 then 1 else 0) =
      ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (a+1), ((a.choose i * a.choose j : ℕ) : ℝ) * ∑ p ∈ Finset.Icc (-(16:ℕ):ℤ) (16:ℕ), ∑ q ∈ Finset.Icc (-(16:ℕ):ℤ) (16:ℕ), (cnt b p q : ℝ) * G ((i:ℤ) + j - a) ((i:ℤ) - j) p q := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [← walk_sum hb, Finset.mul_sum]; refine Finset.sum_congr rfl fun i' hi' => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' hj' => ?_
    rw [w1 _ _ hj', w2 _ _ hj]; simp only [G]; push_cast; ring
  rw [e, walk_sum (n := 24) ha (fun P Q => ∑ p ∈ Finset.Icc (-(16:ℕ):ℤ) (16:ℕ), ∑ q ∈ Finset.Icc (-(16:ℕ):ℤ) (16:ℕ), (cnt b p q : ℝ) * G P Q p q)]
  -- exchange
  have sw : ∑ P ∈ Finset.Icc (-(24:ℕ):ℤ) (24:ℕ), ∑ Q ∈ Finset.Icc (-(24:ℕ):ℤ) (24:ℕ), (cnt a P Q : ℝ) * ∑ p ∈ Finset.Icc (-(16:ℕ):ℤ) (16:ℕ), ∑ q ∈ Finset.Icc (-(16:ℕ):ℤ) (16:ℕ), (cnt b p q : ℝ) * G P Q p q =
      ∑ p ∈ Finset.Icc (-(16:ℕ):ℤ) (16:ℕ), ∑ q ∈ Finset.Icc (-(16:ℕ):ℤ) (16:ℕ), (cnt b p q : ℝ) * ∑ P ∈ Finset.Icc (-(24:ℕ):ℤ) (24:ℕ), ∑ Q ∈ Finset.Icc (-(24:ℕ):ℤ) (24:ℕ), (cnt a P Q : ℝ) * G P Q p q := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun P _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl fun P _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    ring
  rw [sw]
  refine Finset.sum_congr (by norm_num) fun p hp => Finset.sum_congr (by norm_num) fun q hq => ?_
  congr 1
  rw [Finset.mem_Icc] at hp hq
  set X := p * Y1 - q * Y2 with hX
  set Y := p * Y2 + q * Y1 with hYY
  have bY : ∀ (p q Y1 Y2 : ℤ), |p| ≤ 16 → |q| ≤ 16 → 1000 * |Y1| ≤ L → 1000 * |Y2| ≤ L → 1000 * |p * Y1 + q * Y2| ≤ 32 * L := by
    intro p q Y1 Y2 h1 h2 h3 h4
    have := abs_add_le (p * Y1) (q * Y2); rw [abs_mul, abs_mul] at this
    have a1 := mul_le_mul h1 h3 (by positivity) (by norm_num); have a2 := mul_le_mul h2 h4 (by positivity) (by norm_num)
    nlinarith
  have hy1 : 1000 * |Y1| ≤ L := by rw [Int.abs_eq_natAbs]; have := le_max_left Y1.natAbs Y2.natAbs; exact_mod_cast (by omega : 1000 * Y1.natAbs ≤ L)
  have hy2 : 1000 * |Y2| ≤ L := by rw [Int.abs_eq_natAbs]; have := le_max_right Y1.natAbs Y2.natAbs; exact_mod_cast (by omega : 1000 * Y2.natAbs ≤ L)
  have hp' : |p| ≤ 16 := abs_le.mpr (by push_cast at hp; exact hp)
  have hq' : |q| ≤ 16 := abs_le.mpr (by push_cast at hq; exact hq)
  have bX : 1000 * |X| ≤ 32 * L := by have := bY p (-q) Y1 Y2 hp' (by rw [abs_neg]; exact hq') hy1 hy2; rwa [neg_mul, ← sub_eq_add_neg] at this
  have bYY : 1000 * |Y| ≤ 32 * L := bY p q Y2 Y1 hp' hq' hy2 hy1
  have key : ∀ P ∈ Finset.Icc (-(24:ℕ):ℤ) (24:ℕ), ∀ Q ∈ Finset.Icc (-(24:ℕ):ℤ) (24:ℕ), (cnt a P Q : ℝ) * G P Q p q = if P = -X then (if Q = -Y then (cnt a X Y : ℝ) else 0) else 0 := by
    intro P hP Q hQ; rw [Finset.mem_Icc] at hP hQ
    have : (cs P Q + cs X Y : Site L) = 0 ↔ P = -X ∧ Q = -Y := by
      unfold cs; rw [Prod.mk_add_mk, Prod.mk_eq_zero, ← Int.cast_add, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨h1, h2⟩
        have a1 := Int.eq_zero_of_abs_lt_dvd h1 (by have := abs_add_le P X; have : |P| ≤ 24 := abs_le.mpr (by push_cast at hP; exact hP); omega)
        have a2 := Int.eq_zero_of_abs_lt_dvd h2 (by have := abs_add_le Q Y; have : |Q| ≤ 24 := abs_le.mpr (by push_cast at hQ; exact hQ); omega)
        omega
      · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
    simp only [G]; rw [if_congr this rfl rfl]
    by_cases h1 : P = -X <;> by_cases h2 : Q = -Y <;> simp [h1, h2, cnt_neg]
  rw [Finset.sum_congr rfl fun P hP => Finset.sum_congr rfl fun Q hQ => key P hP Q hQ]
  by_cases hin : X.natAbs + Y.natAbs ≤ 24
  · rw [Finset.sum_eq_single (-X), Finset.sum_eq_single (-Y)]
    · simp
    · intro Q _ hQ; simp [hQ]
    · intro h; exact absurd (Finset.mem_Icc.mpr (by push_cast; omega)) h
    · intro P _ hP; simp [hP]
    · intro h; exact absurd (Finset.mem_Icc.mpr (by push_cast; omega)) h
  · rw [cnt_zero (show a < _ by omega)]; simp
end
section
variable {L : ℕ} [NeZero L]
/-- averages of polynomials -/
lemma av_row {Y1 Y2 : ℤ} (hY : 1000 * max Y1.natAbs Y2.natAbs ≤ L) (hL : 1000 ≤ L) {a : ℕ} (ha : a ≤ 24) (l : List ℤ) : ∀ b, b + l.length = 17 →
    av (fun q : Site L => gam q ^ a * (Zy (cs Y1 Y2) q ^ b * ph l (Zy (cs Y1 Y2) q))) = ((4:ℝ)^a * 4^16)⁻¹ * ∑ p ∈ Finset.Icc (-16:ℤ) 16, ∑ q ∈ Finset.Icc (-16:ℤ) 16, (rw1 p q l b : ℝ) * cnt a (p * Y1 - q * Y2) (p * Y2 + q * Y1) := by
  induction l with
  | nil =>
    intro b hb
    have : ∀ q : Site L, gam q ^ a * (Zy (cs Y1 Y2) q ^ b * ph [] (Zy (cs Y1 Y2) q)) = 0 * 0 := fun q => by show _ * (_ * 0) = _; ring
    simp only [this]; rw [av_smul]; simp [rw1]
  | cons c l ih =>
    intro b hb; rw [List.length_cons] at hb
    have e : ∀ q : Site L, gam q ^ a * (Zy (cs Y1 Y2) q ^ b * ph (c::l) (Zy (cs Y1 Y2) q)) = c * (gam q ^ a * Zy (cs Y1 Y2) q ^ b) + gam q ^ a * (Zy (cs Y1 Y2) q ^ (b+1) * ph l (Zy (cs Y1 Y2) q)) := fun q => by
      show gam q ^ a * (Zy (cs Y1 Y2) q ^ b * ((c:ℝ) + Zy (cs Y1 Y2) q * ph l (Zy (cs Y1 Y2) q))) = _; rw [pow_succ]; ring
    simp only [e]; rw [av_add, av_smul, ih (b+1) (by omega), av_mom hY hL ha (by omega)]
    have e2 : ∀ p q : ℤ, ((rw1 p q (c::l) b : ℤ) : ℝ) = (c:ℝ) * 4^l.length * cnt b p q + rw1 p q l (b+1) := fun p q => by
      show ((c * ((4 ^ l.length * cnt b p q : ℕ) : ℤ) + rw1 p q l (b+1) : ℤ) : ℝ) = _; push_cast; ring
    simp only [e2, add_mul, Finset.sum_add_distrib]; rw [mul_add]; congr 1
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have : (4:ℝ)^16 = 4^b * 4^l.length := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
lemma av_pol {Y1 Y2 : ℤ} (hY : 1000 * max Y1.natAbs Y2.natAbs ≤ L) (hL : 1000 ≤ L) (P : List (List ℤ)) : (∀ r ∈ P, r.length = 17) → ∀ a, a + P.length = 25 →
    av (fun q : Site L => gam q ^ a * pe P (gam q) (Zy (cs Y1 Y2) q)) = ((4:ℝ)^40)⁻¹ * ∑ p ∈ Finset.Icc (-16:ℤ) 16, ∑ q ∈ Finset.Icc (-16:ℤ) 16, (rw2 p q (p * Y1 - q * Y2) (p * Y2 + q * Y1) P a : ℝ) := by
  induction P with
  | nil =>
    intro _ a ha
    have : ∀ q : Site L, gam q ^ a * pe [] (gam q) (Zy (cs Y1 Y2) q) = 0 * 0 := fun q => by show _ * 0 = _; ring
    simp only [this]; rw [av_smul]; simp [rw2]
  | cons c l ih =>
    intro hP a ha; rw [List.length_cons] at ha
    have e : ∀ q : Site L, gam q ^ a * pe (c::l) (gam q) (Zy (cs Y1 Y2) q) = gam q ^ a * (Zy (cs Y1 Y2) q ^ 0 * ph c (Zy (cs Y1 Y2) q)) + gam q ^ (a+1) * pe l (gam q) (Zy (cs Y1 Y2) q) := fun q => by
      show gam q ^ a * (ph c _ + gam q * pe l _ _) = _; rw [pow_succ]; ring
    simp only [e]; rw [av_add, ih (fun r hr => hP r (List.mem_cons_of_mem _ hr)) (a+1) (by omega), av_row hY hL (by omega) c 0 (by rw [hP c (List.mem_cons_self ..)])]
    have e2 : ∀ p q X Y : ℤ, ((rw2 p q X Y (c::l) a : ℤ) : ℝ) = (rw1 p q c 0 : ℝ) * 4^l.length * cnt a X Y + rw2 p q X Y l (a+1) := fun p q X Y => by
      show (((if cnt a X Y = 0 then 0 else rw1 p q c 0 * ((4 ^ l.length * cnt a X Y : ℕ) : ℤ)) + rw2 p q X Y l (a+1) : ℤ) : ℝ) = _
      split_ifs with h
      · rw [h]; push_cast; ring
      · push_cast; ring
    simp only [e2, Finset.sum_add_distrib]; rw [mul_add]; congr 1
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have : (4:ℝ)^40 = 4^a * 4^16 * 4^l.length := by rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]; field_simp
end
lemma rw2_zero (p q : ℤ) {X Y : ℤ} (h : 24 < X.natAbs + Y.natAbs) (P : List (List ℤ)) : ∀ a, a + P.length = 25 → rw2 p q X Y P a = 0 := by
  induction P with
  | nil => intro _ _; rfl
  | cons c l ih =>
    intro a ha; rw [List.length_cons] at ha
    show (if cnt a X Y = 0 then 0 else _) + rw2 p q X Y l (a+1) = 0
    rw [ih (a+1) (by omega), if_pos (cnt_zero (by omega))]; rfl
lemma wc_len : (∀ r ∈ wc, r.length = 17) ∧ 0 + wc.length = 25 := by decide +kernel
/-- total for a displacement -/
def tt' (Y1 Y2 : ℤ) : ℤ := ∑ p ∈ Finset.Icc (-16:ℤ) 16, ∑ q ∈ Finset.Icc (-16:ℤ) 16, rw2 p q (p * Y1 - q * Y2) (p * Y2 + q * Y1) wc 0
lemma sZ_eq (f : ℤ → ℤ) (R n : ℕ) : sZ f R n = ∑ i ∈ Finset.range n, f ((i:ℤ) - R) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl
lemma sZ_Icc (f : ℤ → ℤ) (R : ℕ) : sZ f R (2*R+1) = ∑ p ∈ Finset.Icc (-(R:ℤ)) R, f p := by
  rw [sZ_eq]
  refine Finset.sum_bij (fun i _ => (i:ℤ) - R) (fun i hi => ?_) (fun i _ j _ h => by have h : (i:ℤ) - R = (j:ℤ) - R := h; omega) (fun p hp => ?_) (fun _ _ => rfl)
  · rw [Finset.mem_range] at hi; show (i:ℤ) - R ∈ _; rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_Icc] at hp; exact ⟨(p + R).toNat, Finset.mem_range.mpr (by omega), by show (((p + R).toNat : ℕ):ℤ) - R = p; omega⟩
lemma vis_eq (Y1 Y2 p q : ℤ) : vis Y1 Y2 p q = rw2 p q (p * Y1 - q * Y2) (p * Y2 + q * Y1) wc 0 := by
  unfold vis; split_ifs with h
  · rfl
  · exact (rw2_zero p q (by omega) wc 0 wc_len.2).symm
/-- size of a displacement -/
lemma disp_sq (p q Y1 Y2 : ℤ) : (p^2 + q^2) * (Y1^2 + Y2^2) ≤ (((p * Y1 - q * Y2).natAbs + (p * Y2 + q * Y1).natAbs : ℕ) : ℤ)^2 := by
  push_cast; rw [add_sq, sq_abs, sq_abs]
  have : 0 ≤ 2 * |p * Y1 - q * Y2| * |p * Y2 + q * Y1| := by positivity
  nlinarith
lemma tt_small {Y1 Y2 : ℤ} {m : ℕ} (hm : 1 ≤ m) (hY : (m:ℤ)^2 ≤ Y1^2 + Y2^2) : tt' Y1 Y2 = tR Y1 Y2 (min 16 (24/m)) := by
  set R := min 16 (24/m) with hR
  have out : ∀ p q : ℤ, (p < -(R:ℤ) ∨ (R:ℤ) < p ∨ q < -(R:ℤ) ∨ (R:ℤ) < q) → -16 ≤ p → p ≤ 16 → -16 ≤ q → q ≤ 16 → vis Y1 Y2 p q = 0 := by
    intro p q h h1 h2 h3 h4
    rw [vis_eq]; refine rw2_zero p q ?_ wc 0 wc_len.2
    have hr : 24/m < 16 ∧ R = 24/m := by omega
    have h5 : 24 < (R+1) * m := by rw [hr.2]; have := Nat.lt_div_mul_add (a := 24) (b := m) (by omega); nlinarith
    have R0 : (0:ℤ) ≤ R := Int.natCast_nonneg _
    have h6 : ((R:ℤ)+1)^2 ≤ p^2 + q^2 := by
      have : (R:ℤ)+1 ≤ |p| ∨ (R:ℤ)+1 ≤ |q| := by
        rcases h with h | h | h | h
        · left; rw [abs_of_neg (by linarith)]; linarith
        · left; rw [abs_of_pos (by linarith)]; linarith
        · right; rw [abs_of_neg (by linarith)]; linarith
        · right; rw [abs_of_pos (by linarith)]; linarith
      rcases this with h | h
      · have := pow_le_pow_left₀ (by positivity) h 2; rw [sq_abs] at this; nlinarith [sq_nonneg q]
      · have := pow_le_pow_left₀ (by positivity) h 2; rw [sq_abs] at this; nlinarith [sq_nonneg p]
    have h7 := disp_sq p q Y1 Y2
    have h8 : (24:ℤ)^2 < (((R:ℤ)+1) * m)^2 := by have : (24:ℤ) < ((R:ℤ)+1) * m := by exact_mod_cast h5
                                                 nlinarith
    have h9 : (((R:ℤ)+1) * m)^2 ≤ (p^2 + q^2) * (Y1^2 + Y2^2) := by rw [mul_pow]; exact mul_le_mul h6 hY (by positivity) (by positivity)
    have := lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_lt_of_le h8 (h9.trans h7))
    exact_mod_cast this
  unfold tt' tR; simp only [← vis_eq, sZ_Icc]
  have hR16 : R ≤ 16 := min_le_left _ _
  have sub : Finset.Icc (-(R:ℤ)) R ⊆ Finset.Icc (-16:ℤ) 16 := Finset.Icc_subset_Icc (by omega) (by omega)
  rw [← Finset.sum_subset sub fun p hp hp' => ?_]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_subset sub fun q hq hq' => ?_]
    have := sub hp; rw [Finset.mem_Icc] at this hq hq'; exact out p q (by omega) this.1 this.2 hq.1 hq.2
  · refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.mem_Icc] at hp hp' hq; exact out p q (by omega) hp.1 hp.2 hq.1 hq.2
lemma tt_far {Y1 Y2 : ℤ} (hY : 24 < Y1.natAbs + Y2.natAbs) : tt' Y1 Y2 = rw2 0 0 0 0 wc 0 := by
  have hs : (25:ℤ)^2 ≤ 2 * (Y1^2 + Y2^2) := by
    have h1 : (25:ℤ) ≤ |Y1| + |Y2| := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast (by omega : 25 ≤ Y1.natAbs + Y2.natAbs)
    have := pow_le_pow_left₀ (by norm_num) h1 2
    nlinarith [sq_nonneg (|Y1| - |Y2|), sq_abs Y1, sq_abs Y2]
  have z : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → rw2 p q (p * Y1 - q * Y2) (p * Y2 + q * Y1) wc 0 = 0 := by
    intro p q h; refine rw2_zero p q ?_ wc 0 wc_len.2
    by_cases h2 : 2 ≤ p^2 + q^2
    · have h7 := disp_sq p q Y1 Y2
      have : (24:ℤ)^2 < (((p * Y1 - q * Y2).natAbs + (p * Y2 + q * Y1).natAbs : ℕ) : ℤ)^2 := by nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ Y1^2 + Y2^2 by positivity)]
      have := lt_of_pow_lt_pow_left₀ 2 (by positivity) this
      exact_mod_cast this
    · have b1 : -1 ≤ p ∧ p ≤ 1 := by constructor <;> nlinarith [sq_nonneg q]
      have b2 : -1 ≤ q ∧ q ≤ 1 := by constructor <;> nlinarith [sq_nonneg p]
      obtain ⟨p1, p2⟩ := b1; obtain ⟨q1, q2⟩ := b2
      interval_cases p <;> interval_cases q <;> simp at h h2 ⊢ <;> omega
  unfold tt'; rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp
  · intro q _ hq; exact z _ _ (Or.inr hq)
  · intro h; exact absurd (Finset.mem_Icc.mpr (by norm_num)) h
  · intro p _ hp; exact Finset.sum_eq_zero fun q _ => z _ _ (Or.inl hp)
  · intro h; exact absurd (Finset.mem_Icc.mpr (by norm_num)) h
lemma row_get {m : ℕ} (h : row m = true) {j : ℕ} (hj : j < min (m+1) (25-m)) : bnd (tR m j (min 16 (24/m))) = true ∧ bnd (tR j m (min 16 (24/m))) = true := by
  unfold row at h
  revert hj; generalize min (m+1) (25-m) = n at h
  induction n with
  | zero => intro hj; omega
  | succ n ih =>
    intro hj
    have h' : (_ && (bnd (tR m n (min 16 (24/m))) && bnd (tR n m (min 16 (24/m))))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h2 | h2
    · exact ih h'.1 h2
    · subst h2; exact h'.2
lemma rows : ∀ m, 1 ≤ m → m ≤ 24 → row m = true := by
  intro m h1 h2
  interval_cases m
  exacts [row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24]
theorem tt_le {Y1 Y2 : ℤ} (h1 : 0 ≤ Y1) (h2 : 0 ≤ Y2) (h : Y1 ≠ 0 ∨ Y2 ≠ 0) : tt' Y1 Y2 * 100000 ≤ 6491 * 2^120 := by
  by_cases hf : 24 < Y1.natAbs + Y2.natAbs
  · rw [tt_far hf]; exact of_decide_eq_true far_ok
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h1; obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h2
    simp only [Int.natAbs_natCast] at hf
    rcases le_total b a with hab | hab
    · have ha : 1 ≤ a := by omega
      rw [tt_small ha (by nlinarith [sq_nonneg (b:ℤ)])]
      exact of_decide_eq_true (row_get (rows a ha (by omega)) (by omega)).1
    · have hb : 1 ≤ b := by omega
      rw [tt_small hb (by nlinarith [sq_nonneg (a:ℤ)])]
      exact of_decide_eq_true (row_get (rows b hb (by omega)) (by omega)).2
section
variable {L : ℕ} [NeZero L]
lemma Zy_perp (y q : Site L) : Zy (perp y) q = Zy y q := by
  have : perp (perp y) = -y := by unfold perp; ext <;> simp
  unfold Zy; rw [this, cos_neg_x]; ring
lemma rot_quad (Y1 Y2 : ℤ) : ∃ Z1 Z2 : ℤ, 0 ≤ Z1 ∧ 0 ≤ Z2 ∧ (Y1 ≠ 0 ∨ Y2 ≠ 0 → Z1 ≠ 0 ∨ Z2 ≠ 0) ∧ max Z1.natAbs Z2.natAbs = max Y1.natAbs Y2.natAbs ∧ ∀ q : Site L, Zy (cs Z1 Z2) q = Zy (cs Y1 Y2) q := by
  have p : ∀ Y1 Y2 : ℤ, (cs (-Y2) Y1 : Site L) = perp (cs Y1 Y2) := fun Y1 Y2 => by unfold cs perp; push_cast; rfl
  have r : ∀ (Y1 Y2 : ℤ) (q : Site L), Zy (cs (-Y2) Y1) q = Zy (cs Y1 Y2) q := fun Y1 Y2 q => by rw [p, Zy_perp]
  rcases le_total 0 Y1 with h1 | h1 <;> rcases le_total 0 Y2 with h2 | h2
  · exact ⟨Y1, Y2, h1, h2, id, rfl, fun _ => rfl⟩
  · exact ⟨-Y2, Y1, by omega, h1, by omega, by omega, r Y1 Y2⟩
  · refine ⟨Y2, -Y1, h2, by omega, by omega, by omega, fun q => ?_⟩
    have := r Y2 (-Y1) q; rw [neg_neg] at this; exact this.symm
  · refine ⟨-Y1, -Y2, by omega, by omega, by omega, by omega, fun q => ?_⟩
    rw [← r Y1 Y2, ← r (-Y2) Y1]
theorem av_wc (hL : 1000 ≤ L) {y : Site L} (hy : y ≠ 0) (hd : 1000 * dinf y ≤ L) : av (fun q => pe wc (gam q) (Zy y q)) ≤ 0.06491 * 2^40 := by
  have ey : y = cs (rep L y.1) (rep L y.2) := by unfold cs; rw [rep_cast, rep_cast]
  obtain ⟨Z1, Z2, h1, h2, h3, h4, h5⟩ := rot_quad (L := L) (rep L y.1) (rep L y.2)
  have hne := h3 (by by_contra hc; push_neg at hc; exact hy (Prod.ext ((rep_eq_zero _).mp hc.1) ((rep_eq_zero _).mp hc.2)))
  have := av_pol (L := L) (Y1 := Z1) (Y2 := Z2) (by rw [h4]; exact hd) hL wc wc_len.1 0 wc_len.2
  simp only [pow_zero, one_mul, h5, ← ey] at this
  rw [this]
  have t := tt_le h1 h2 hne
  have t' : (tt' Z1 Z2 : ℝ) * 100000 ≤ 6491 * 2^120 := by exact_mod_cast t
  unfold tt' at t'; push_cast at t'
  rw [inv_mul_le_iff₀ (by positivity)]; norm_num at t' ⊢; linarith
end
#print axioms av_wc
end FH.HX
