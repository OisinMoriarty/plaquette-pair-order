/-
FH.HX_Far: steps 3 and 5 of Lemma I.15 in the limit: `far_zero`: `σ_k((S^α_x - S^α_z)B_k) → 0` for `B_k = S^β_{y_k}`, `{x,z}` an edge far from `y_k`.
-/
import FH.HX_Lim
import FH.HX_Orb
import FH.HX_Abs

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## approximable families -/
section Apx
variable {Lk : ℕ → ℕ} [nz : ∀ k, NeZero (Lk k)] {y : ∀ k, Site (Lk k)}
/-- Hermitian, supported near `y_k`, bounded, all uniformly -/
def LH (y : ∀ k, Site (Lk k)) (R : ℕ) (M : ℝ) (Y : Fam Lk) : Prop := ∀ k, Herm (Y k) ∧ Lo (Bl (y k) R) (Y k) ∧ opN (Y k) ≤ M
/-- uniform approximation together with the bracket -/
def Ap (y : ∀ k, Site (Lk k)) (X : Fam Lk) : Prop := ∀ η > 0, ∃ (R : ℕ) (M : ℝ) (Y : Fam Lk), LH y R M Y ∧ ∀ k, opN (X k - Y k) ≤ η ∧ opN (DD (X k) - DD (Y k)) ≤ η
def al (t : ℝ) (X : Fam Lk) : Fam Lk := fun k => cj (Et (iH (Lk k)) t) (X k)
lemma al_DD (t : ℝ) (X : Fam Lk) (k : ℕ) : DD (al t X k) = cj (Et (iH (Lk k)) t) (DD (X k)) := by
  have := Et_S (iH_sk (L := Lk k)) t (X k); rw [iH_brk, iH_brk, cj_smul] at this
  exact smul_right_injective _ Complex.I_ne_zero this
lemma al_le {L : ℕ} [NeZero L] (t : ℝ) (A : SOp L) : opN (cj (Et (iH L) t) A) ≤ opN A := opN_unit (Et_unit iH_sk t).1 (Et_unit iH_sk t).2 A
lemma adn_lo {L : ℕ} [NeZero L] {c : Site L} : ∀ (N : ℕ) {R : ℕ} {A : SOp L}, Lo (Bl c R) A → Lo (Bl c (R+N)) (adn (iH L) N A) := by
  intro N; induction N with
  | zero => intro R A h; exact h
  | succ N ih => intro R A h
                 have : Lo (Bl c (R+1)) (brk (iH L) A) := by rw [iH_brk]; exact (DD_lo h).smul _
                 have := ih this; rwa [show R + 1 + N = R + (N+1) by ring] at this
lemma adn_hm {L : ℕ} [NeZero L] : ∀ (N : ℕ) {A : SOp L}, Herm A → Herm (adn (iH L) N A) := by
  intro N; induction N with
  | zero => intro A h; exact h
  | succ N ih => intro A h
                 refine ih ?_
                 rw [iH_brk]; unfold Herm; rw [conjTranspose_smul]
                 have := DD_star A; rw [show Aᴴ = A from h] at this
                 have e : (DD A)ᴴ = -DD A := by rw [← neg_eq_iff_eq_neg]; exact this.symm
                 rw [e]; simp
lemma tay_DD {L : ℕ} [NeZero L] (N : ℕ) (t : ℝ) (A : SOp L) : DD (tay (iH L) A N t) = tay (iH L) (DD A) N t := by
  have c : ∀ (k : ℕ) (A : SOp L), DD (adn (iH L) k A) = adn (iH L) k (DD A) := by
    intro k; induction k with
    | zero => intro A; rfl
    | succ k ih => intro A; show DD (adn (iH L) k (brk (iH L) A)) = adn (iH L) k (brk (iH L) (DD A)); rw [ih, iH_brk, iH_brk, DD_smul]
  unfold tay DD; rw [brk_sumr]; refine Finset.sum_congr rfl fun k _ => ?_
  show DD _ = _; rw [DD_smul, c]; rfl
section Gen
variable {n : Type*} [Fintype n] [DecidableEq n]
lemma adn_neg (S : Matrix n n ℂ) : ∀ (N : ℕ) (A : Matrix n n ℂ), adn (-S) N A = (((-1:ℝ)^N : ℝ) : ℂ) • adn S N A := by
  have ls : ∀ (N : ℕ) (A : Matrix n n ℂ), adn S N (-A) = -adn S N A := by
    intro N; induction N with
    | zero => intro A; rfl
    | succ N ih => intro A; show adn S N (brk S (-A)) = -adn S N (brk S A); rw [← ih]; congr 1; unfold brk; noncomm_ring
  intro N; induction N with
  | zero => intro A; simp [adn]
  | succ N ih => intro A
                 show adn (-S) N (brk (-S) A) = _ • adn S N (brk S A)
                 rw [ih, show brk (-S) A = -brk S A by unfold brk; noncomm_ring, ls, pow_succ, mul_neg_one]; push_cast; rw [neg_smul, smul_neg]
lemma taylor2 {S : Matrix n n ℂ} (h : Skew S) (N : ℕ) (B : Matrix n n ℂ) (t : ℝ) : opN (cj (Et S t) B - tay S B N t) ≤ |t|^N / N.factorial * opN (adn S N B) := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0]; exact taylor h N B t h0
  · rw [abs_of_nonpos h0]
    have e : tay S B N t = tay (-S) B N (-t) := by
      unfold tay; refine Finset.sum_congr rfl fun k _ => ?_
      rw [adn_neg, smul_smul]; congr 1
      rw [← Complex.ofReal_mul]; congr 1; rw [neg_pow t k]
      have : ((-1:ℝ)^k)*(-1)^k = 1 := by rw [← mul_pow]; norm_num
      calc _ = ((-1:ℝ)^k * (-1)^k) * (t^k / k.factorial) := by rw [this, one_mul]
        _ = _ := by ring
    have hsk : Skew (-S) := by unfold Skew at *; rw [conjTranspose_neg, h]
    have t2 := taylor hsk N B (-t) (by linarith)
    rw [Et_neg h, neg_neg, ← e] at t2
    refine t2.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (pow_nonneg (by linarith) _) (by positivity)))
    rw [adn_neg]; refine (opN_smul' _ _).trans ?_; rw [Complex.norm_real, norm_pow, norm_neg, norm_one, one_pow, one_mul]
end Gen
/-- `rem` for both signs of `t` -/
lemma rem2 {L : ℕ} [NeZero L] {X : Finset (Site L)} {A : SOp L} (h : Lo X A) {s : ℕ} (hs : X.card ≤ s) (N : ℕ) {t : ℝ} (ht : |t| ≤ 1/64) : opN (cj (Et (iH L) t) A - tay (iH L) A N t) ≤ 2^s * (1/4)^N * opN A := by
  refine (taylor2 iH_sk N A t).trans ?_
  have k := Tc.iter (s := s) (j := 0) N (Tc.of h (by simpa using hs)) (opN_nonneg A)
  simp only [add_zero, Nat.choose_zero_right, Nat.factorial_zero, mul_one, Nat.cast_one, zero_add] at k
  have c : ((s + N).choose N : ℝ) ≤ 2^(s+N) := by exact_mod_cast Nat.choose_le_two_pow _ _
  have a := opN_nonneg A
  have q : |t|^N ≤ (1/64)^N := pow_le_pow_left₀ (abs_nonneg _) ht N
  push_cast at k
  generalize opN (adn (iH L) N A) = z at k ⊢
  generalize opN A = z' at k a ⊢
  calc _ ≤ |t|^N / N.factorial * (8^N * z' * ((s+N).choose N * N.factorial)) := mul_le_mul_of_nonneg_left k (by positivity)
    _ = |t|^N * 8^N * z' * (s+N).choose N := by field_simp
    _ ≤ (1/64)^N * 8^N * z' * 2^(s+N) := mul_le_mul (by gcongr) c (by positivity) (by positivity)
    _ = 2^s * ((1/64)^N * 8^N * 2^N) * z' := by rw [pow_add]; ring
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
lemma DD_cj {L : ℕ} [NeZero L] (t : ℝ) (B : SOp L) : DD (cj (Et (iH L) t) B) = cj (Et (iH L) t) (DD B) := by
  have := Et_S (iH_sk (L := L)) t B; rw [iH_brk, iH_brk, cj_smul] at this
  exact smul_right_injective _ Complex.I_ne_zero this
lemma DD2 {L : ℕ} [NeZero L] (B : SOp L) : opN (brk (iH L) (brk (iH L) B)) ≤ opN (DD (DD B)) := by
  rw [iH_brk, iH_brk, DD_smul]; refine (opN_smul' _ _).trans ?_; rw [Complex.norm_I, one_mul]; refine (opN_smul' _ _).trans ?_; rw [Complex.norm_I, one_mul]
lemma orbA {L : ℕ} [NeZero L] (B : SOp L) (t t' : ℝ) :
    opN (cj (Et (iH L) t') B - cj (Et (iH L) t) B - (((t' - t : ℝ) : ℂ) * Complex.I) • DD (cj (Et (iH L) t) B)) ≤ (t' - t)^2 * opN (DD (DD B)) := by
  have e2 : cj (Et (iH L) t') B - cj (Et (iH L) t) B - (((t' - t : ℝ) : ℂ) * Complex.I) • DD (cj (Et (iH L) t) B) = cj (Et (iH L) t) (cj (Et (iH L) (t' - t)) B - B - ((t' - t : ℝ) : ℂ) • brk (iH L) B) := by
    rw [cj_sub, cj_sub, ← cj_Et_add iH_sk, add_sub_cancel, iH_brk, smul_smul, cj_smul, DD_cj]
  rw [e2]; exact (al_le _ _).trans ((tayB2 iH_sk _ _).trans (mul_le_mul_of_nonneg_left (DD2 B) (sq_nonneg _)))
lemma orbB {L : ℕ} [NeZero L] (B : SOp L) (t t' : ℝ) : opN (DD (cj (Et (iH L) t') B) - DD (cj (Et (iH L) t) B)) ≤ |t' - t| * opN (DD (DD B)) := by
  have e2 : DD (cj (Et (iH L) t') B) - DD (cj (Et (iH L) t) B) = cj (Et (iH L) t) (cj (Et (iH L) (t' - t)) (DD B) - DD B) := by
    rw [cj_sub, ← cj_Et_add iH_sk, add_sub_cancel, DD_cj, DD_cj]
  rw [e2]; refine (al_le _ _).trans ((tayB1 iH_sk _ _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  rw [iH_brk]; refine (opN_smul' _ _).trans ?_; rw [Complex.norm_I, one_mul]
/-- one short time step -/
lemma Ap.short {X : Fam Lk} (h : Ap y X) {t : ℝ} (t1 : |t| ≤ 1/64) : Ap y (al t X) := fun η hη => by
  obtain ⟨R, M, Y, hY, ha⟩ := h (η/2) (by positivity)
  set c : ℝ := 2^(9^(R+1)) * (M + 8 * 9^R * M) with hc
  have M0 : 0 ≤ M := (opN_nonneg _).trans (hY 0).2.2
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < η/2 / (c + 1) by positivity) (show (1/4:ℝ) < 1 by norm_num)
  have hN' : 2^(9^(R+1)) * (1/4)^N * (M + 8 * 9^R * M) ≤ η/2 := by
    rw [lt_div_iff₀ (by positivity)] at hN
    calc _ = (1/4)^N * c := by rw [hc]; ring
      _ ≤ (1/4)^N * (c+1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := hN.le
  let Z : Fam Lk := fun k => tay (iH (Lk k)) (Y k) N t
  have r1 : ∀ k, opN (cj (Et (iH (Lk k)) t) (Y k) - Z k) ≤ η/2 := fun k => by
    have := rem2 (hY k).2.1 (s := 9^(R+1)) ((Bl_card _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))) N t1
    refine this.trans (le_trans (mul_le_mul_of_nonneg_left ((hY k).2.2.trans ?_) (by positivity)) hN'); have : 0 ≤ 8 * 9^R * M := by positivity
    linarith
  have r2 : ∀ k, opN (cj (Et (iH (Lk k)) t) (DD (Y k)) - DD (Z k)) ≤ η/2 := fun k => by
    have := rem2 (DD_lo (hY k).2.1) (s := 9^(R+1)) (Bl_card (y k) (R+1)) N t1
    show opN (_ - DD (tay _ _ _ _)) ≤ _; rw [tay_DD]
    refine this.trans (le_trans (mul_le_mul_of_nonneg_left ((DD_bd (hY k).2.1 (hY k).2.2).trans ?_) (by positivity)) hN'); linarith
  refine ⟨R + N, M + η/2, Z, fun k => ⟨?_, ?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · exact Herm.sum _ fun j => (adn_hm j (hY k).1).rsmul _
  · exact Lo.sum _ fun j hj => ((adn_lo j (hY k).2.1).mono (Bl_mono _ (by have := Finset.mem_range.mp hj; omega))).smul _
  · have e : Z k = cj (Et (iH (Lk k)) t) (Y k) - (cj (Et (iH (Lk k)) t) (Y k) - Z k) := by abel
    rw [e]; exact (opN_sub _ _).trans (add_le_add ((al_le _ _).trans (hY k).2.2) (r1 k))
  · have e : al t X k - Z k = cj (Et (iH (Lk k)) t) (X k - Y k) + (cj (Et (iH (Lk k)) t) (Y k) - Z k) := by rw [cj_sub]; unfold al; abel
    rw [e]; refine (opN_add _ _).trans ((add_le_add ((al_le _ _).trans (ha k).1) (r1 k)).trans (by linarith))
  · have e : DD (al t X k) - DD (Z k) = cj (Et (iH (Lk k)) t) (DD (X k) - DD (Y k)) + (cj (Et (iH (Lk k)) t) (DD (Y k)) - DD (Z k)) := by rw [al_DD, cj_sub]; abel
    rw [e]; refine (opN_add _ _).trans ((add_le_add ((al_le _ _).trans (ha k).2) (r2 k)).trans (by linarith))

lemma al_zero (X : Fam Lk) : al 0 X = X := by funext k; unfold al cj; rw [Et_zero iH_sk]; simp
lemma al_add (s t : ℝ) (X : Fam Lk) : al (s + t) X = al s (al t X) := by funext k; exact cj_Et_add iH_sk s t _
lemma Ap.all {X : Fam Lk} (h : Ap y X) (t : ℝ) : Ap y (al t X) := by
  have key : ∀ (n : ℕ) (t : ℝ), |t| ≤ n * (1/64) → Ap y (al t X) := by
    intro n; induction n with
    | zero => intro t ht; have : t = 0 := abs_eq_zero.mp (le_antisymm (by simpa using ht) (abs_nonneg _)); rw [this, al_zero]; exact h
    | succ n ih =>
      intro t ht; push_cast at ht
      have p : (0:ℝ) < n + 1 := by positivity
      have e : t = t / (n+1) + t * (n / (n+1)) := by field_simp; ring
      have a1 : |t / (n+1)| ≤ 1/64 := by rw [abs_div, abs_of_pos p, div_le_iff₀ p]; linarith
      have a2 : |t * (n / (n+1))| ≤ n * (1/64) := by
        rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ n/(n+1) by positivity), mul_div_assoc', div_le_iff₀ p]
        have : (0:ℝ) ≤ n := by positivity
        nlinarith
      rw [e, al_add]; exact (ih _ a2).short a1
  obtain ⟨n, hn⟩ := exists_nat_ge (|t| * 64)
  exact key n t (by linarith)
end Apx

/-! ## the orbit in the Hilbert space -/
section Orbit
variable {Lk : ℕ → ℕ} [nz : ∀ k, NeZero (Lk k)] {σ : ∀ k, SOp (Lk k)} {y : ∀ k, Site (Lk k)} {U : Ultrafilter ℕ}
set_option maxHeartbeats 1600000 in
/-- **steps 3 and 5** -/
theorem far_zero (h : Hyp σ U) (e : ∀ k, Link (Lk k)) (far : ∀ R, ∀ᶠ k in U, Disjoint (e k).set (Bl (y k) R)) (G G' : ∀ k, Site (Lk k) → SOp (Lk k))
    (hG : (∀ k, G k = s1 (Lk k)) ∨ ∀ k, G k = s2 (Lk k)) (hG' : (∀ k, G' k = s1 (Lk k)) ∨ ∀ k, G' k = s2 (Lk k)) :
    Tendsto (fun k => ex (σ k) ((G k (e k).fst - G k (e k).snd) * G' k (y k))) U (𝓝 0) := by
  haveI : St σ := ⟨h.st⟩
  have gg : ∀ (G : ∀ k, Site (Lk k) → SOp (Lk k)), ((∀ k, G k = s1 (Lk k)) ∨ ∀ k, G k = s2 (Lk k)) → ∀ k (x : Site (Lk k)) (X : Finset (Site (Lk k))), x ∈ X → Herm (G k x) ∧ Lo X (G k x) ∧ opN (G k x) ≤ 1 := by
    rintro G hG k x X hx
    have b1 := bS_le (L := Lk k) x; have b2 := (opN_star_le (bS (Lk k) x)).trans b1
    rcases hG with g | g <;> rw [g]
    · refine ⟨by rw [s1_S]; exact S1h x, ((bS_lo hx).add (bS_lo hx).star).smul _, (opN_smul' _ _).trans ?_⟩
      have := opN_add (bS (Lk k) x) (bS (Lk k) x)ᴴ; norm_num; linarith
    · refine ⟨by rw [s2_S]; exact S2h x, ((bS_lo hx).sub (bS_lo hx).star).smul _, (opN_smul' _ _).trans ?_⟩
      have := opN_sub (bS (Lk k) x) (bS (Lk k) x)ᴴ; norm_num; linarith
  let B : Fam Lk := fun k => G' k (y k)
  have hB : LH y 0 1 B := fun k => gg G' hG' k (y k) _ (by simp [Bl])
  have apB : Ap y B := fun η hη => ⟨0, 1, B, hB, fun k => by rw [sub_self, sub_self, opN_zero']; exact ⟨hη.le, hη.le⟩⟩
  let A : Fam Lk := fun k => G k (e k).fst - G k (e k).snd
  have hA1 := fun k => gg G hG k (e k).fst (e k).set (by simp [Link.set])
  have hA2 := fun k => gg G hG k (e k).snd (e k).set (by simp [Link.set])
  have hA : ∀ k, Herm (A k) := fun k => (hA1 k).1.sub (hA2 k).1
  have lA : ∀ k, Lo (e k).set (A k) := fun k => (hA1 k).2.1.sub (hA2 k).2.1
  have nA : ∀ k, opN (A k) ≤ 2 := fun k => (opN_sub _ _).trans (by have := (hA1 k).2.2; have := (hA2 k).2.2; linarith)
  -- bounds of the brackets
  have d1 : ∀ k, opN (DD (B k)) ≤ 8 := fun k => by have := DD_bd (hB k).2.1 (hB k).2.2; norm_num at this; exact this
  have d2 : ∀ k, opN (DD (DD (B k))) ≤ 576 := fun k => by
    have := DD_bd (R := 1) (c := y k) (DD_lo (hB k).2.1) (d1 k); norm_num at this; exact this
  let bB : ℝ → BF (fun k => Spin (Lk k)) := fun t => ⟨al t B, 1, fun k => (al_le _ _).trans (hB k).2.2⟩
  let dB : ℝ → BF (fun k => Spin (Lk k)) := fun t => ⟨fun k => DD (al t B k), 8, fun k => by show opN (DD (al t B k)) ≤ 8; rw [al_DD]; exact (al_le _ _).trans (d1 k)⟩
  let b : ℝ → HS σ U := fun t => cl σ U (bB t)
  let d : ℝ → HS σ U := fun t => cl σ U (dB t)
  have n1 : ∀ t, ‖b t‖ ≤ 1 := fun t => cl_norm (bB t) zero_le_one fun k => (al_le (L := Lk k) t (B k)).trans (hB k).2.2
  have n2 : ∀ t, ‖d t‖ ≤ 8 := fun t => cl_norm (dB t) (by norm_num) fun k => by
    show opN (DD (al t B k)) ≤ 8; rw [al_DD]; exact (al_le _ _).trans (d1 k)
  have n3 : ∀ t t' : ℝ, ‖b t' - b t - (t' - t) • (Complex.I • d t)‖ ≤ 576 * (t' - t)^2 := fun t t' => by
    have e1 : b t' - b t - (t' - t) • (Complex.I • d t) = cl σ U (bB t' - bB t - (((t' - t : ℝ) : ℂ) * Complex.I) • dB t) := by
      rw [cl_sub, cl_sub, cl_smul, ← Complex.coe_smul (t' - t), smul_smul]
    rw [e1]; refine cl_norm (bB t' - bB t - (((t' - t : ℝ) : ℂ) * Complex.I) • dB t) (by positivity) fun k => ?_
    have := orbA (B k) t t'
    exact this.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (d2 k) (sq_nonneg _))
  have n4 : ∀ t t' : ℝ, ‖d t' - d t‖ ≤ 576 * |t' - t| := fun t t' => by
    have e1 : d t' - d t = cl σ U (dB t' - dB t) := (cl_sub _ _).symm
    rw [e1]; refine cl_norm (dB t' - dB t) (by positivity) fun k => ?_
    have := orbB (B k) t t'
    exact this.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (d2 k) (abs_nonneg _))
  have orb : Orb b d 576 := ⟨by norm_num, fun t => (n1 t).trans (by norm_num), fun t => (n2 t).trans (by norm_num), n3, n4⟩
  -- local vectors
  let P : BF (fun k => Spin (Lk k)) → BF (fun k => Spin (Lk k)) → Prop := fun X X' => ∃ R, LF y R X.1 ∧ ∀ k, X'.1 k = DD (X.1 k)
  let W0 : Submodule ℂ (HS σ U × HS σ U) :=
    { carrier := {p | ∃ X X', P X X' ∧ p = (cl σ U X, cl σ U X')}
      zero_mem' := ⟨0, 0, ⟨0, fun k => Lo.zero, fun k => by show (0 : SOp (Lk k)) = DD 0; unfold DD brk; simp⟩, by
        have : cl σ U (0 : BF fun k => Spin (Lk k)) = 0 := by have := cl_smul (σ := σ) (U := U) 0 0; rwa [zero_smul, zero_smul] at this
        rw [this]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨X, X', ⟨R, l, hX⟩, rfl⟩ ⟨Y, Y', ⟨R', l', hY⟩, rfl⟩
        refine ⟨X + Y, X' + Y', ⟨max R R', fun k => ((l k).mono (Bl_mono _ (le_max_left _ _))).add ((l' k).mono (Bl_mono _ (le_max_right _ _))), fun k => ?_⟩, by rw [cl_add, cl_add]; rfl⟩
        show X'.1 k + Y'.1 k = DD (X.1 k + Y.1 k); rw [hX, hY, DD_add]
      smul_mem' := by
        rintro c _ ⟨X, X', ⟨R, l, hX⟩, rfl⟩
        refine ⟨c • X, c • X', ⟨R, fun k => (l k).smul c, fun k => ?_⟩, by rw [cl_smul, cl_smul]; rfl⟩
        show c • X'.1 k = DD (c • X.1 k); rw [hX, DD_smul] }
  let Wh0 : Submodule ℝ (HS σ U × HS σ U) :=
    { carrier := {p | ∃ X X', (P X X' ∧ ∀ k, Herm (X.1 k)) ∧ p = (cl σ U X, cl σ U X')}
      zero_mem' := ⟨0, 0, ⟨⟨0, fun k => Lo.zero, fun k => by show (0 : SOp (Lk k)) = DD 0; unfold DD brk; simp⟩, fun k => by show (0 : SOp (Lk k))ᴴ = 0; simp⟩, by
        have : cl σ U (0 : BF fun k => Spin (Lk k)) = 0 := by have := cl_smul (σ := σ) (U := U) 0 0; rwa [zero_smul, zero_smul] at this
        rw [this]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨X, X', ⟨⟨R, l, hX⟩, sX⟩, rfl⟩ ⟨Y, Y', ⟨⟨R', l', hY⟩, sY⟩, rfl⟩
        refine ⟨X + Y, X' + Y', ⟨⟨max R R', fun k => ((l k).mono (Bl_mono _ (le_max_left _ _))).add ((l' k).mono (Bl_mono _ (le_max_right _ _))), fun k => ?_⟩, fun k => (sX k).add (sY k)⟩, by rw [cl_add, cl_add]; rfl⟩
        show X'.1 k + Y'.1 k = DD (X.1 k + Y.1 k); rw [hX, hY, DD_add]
      smul_mem' := by
        rintro c _ ⟨X, X', ⟨⟨R, l, hX⟩, sX⟩, rfl⟩
        refine ⟨(c:ℂ) • X, (c:ℂ) • X', ⟨⟨R, fun k => (l k).smul c, fun k => ?_⟩, fun k => (sX k).rsmul c⟩, by rw [cl_smul, cl_smul, Prod.smul_mk, Complex.coe_smul, Complex.coe_smul]⟩
        show (c:ℂ) • X'.1 k = DD ((c:ℂ) • X.1 k); rw [hX, DD_smul] }
  have near : ∀ t, ∀ ε > 0, ∃ X X', (P X X' ∧ ∀ k, Herm (X.1 k)) ∧ dist (b t, d t) (cl σ U X, cl σ U X') < ε := fun t ε hε => by
    obtain ⟨R, M, Y, hY, ha⟩ := apB.all t (ε/2) (by positivity)
    refine ⟨⟨Y, M, fun k => (hY k).2.2⟩, ⟨fun k => DD (Y k), _, fun k => DD_bd (hY k).2.1 (hY k).2.2⟩, ⟨⟨R, fun k => (hY k).2.1, fun k => rfl⟩, fun k => (hY k).1⟩, ?_⟩
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, ← cl_sub, ← cl_sub]
    exact max_lt (lt_of_le_of_lt (cl_norm _ (by positivity) fun k => (ha k).1) (by linarith)) (lt_of_le_of_lt (cl_norm _ (by positivity) fun k => (ha k).2) (by linarith))
  let aB : BF (fun k => Spin (Lk k)) := ⟨A, 2, nA⟩
  have re {f : ℕ → ℂ} {z : ℂ} (hf : Tendsto f U (𝓝 z)) : Tendsto (fun k => (f k).re) U (𝓝 z.re) := (Complex.continuous_re.tendsto _).comp hf
  have ci : ∀ (v : HS σ U), Continuous fun x : HS σ U × HS σ U => (inner ℂ v x.1 : ℂ) := fun v => continuous_const.inner continuous_fst
  have c12 : Continuous fun x : HS σ U × HS σ U => (inner ℂ x.1 x.2 : ℂ) := continuous_fst.inner continuous_snd
  have aO : ∀ X : BF (fun k => Spin (Lk k)), Tendsto (fun k => ex (σ k) (A k * X.1 k)) U (𝓝 (inner ℂ (cl σ U aB) (cl σ U X))) := fun X => by
    refine (cl_tend aB X).congr fun k => ?_
    show ex (σ k) ((A k)ᴴ * X.1 k) = _; rw [show (A k)ᴴ = A k from hA k]
  have realh : ∀ x ∈ Wh0, (inner ℂ (cl σ U aB) x.1 : ℂ).im = 0 := by
    rintro _ ⟨X, X', ⟨⟨R, l, hX⟩, sX⟩, rfl⟩
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (aO X)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [far R] with k hk
    refine (ex_real (h.st k).herm ?_).symm
    unfold Herm; rw [conjTranspose_mul, show (A k)ᴴ = A k from hA k, show (X.1 k)ᴴ = X.1 k from sX k]; exact ((lA k).comm (l k) hk).symm
  have z := orbit_zero orb W0.topologicalClosure W0.isClosed_topologicalClosure
    (fun t => by
      show _ ∈ closure (W0 : Set (HS σ U × HS σ U)); rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨X, X', hX, hd⟩ := near t ε hε; exact ⟨_, ⟨X, X', hX.1, rfl⟩, hd⟩)
    (fun x hx => by
      have cl0 : IsClosed {x : HS σ U × HS σ U | 0 ≤ (inner ℂ x.1 x.2 : ℂ).re} := isClosed_le continuous_const (Complex.continuous_re.comp c12)
      refine closure_minimal (s := (W0 : Set (HS σ U × HS σ U))) (t := {x | 0 ≤ (inner ℂ x.1 x.2 : ℂ).re}) ?_ cl0 (show x ∈ closure (W0 : Set (HS σ U × HS σ U)) from hx)
      rintro _ ⟨X, X', ⟨R, l, hX⟩, rfl⟩
      obtain ⟨M, hM⟩ := X.2
      exact Y3b h l hM ((re (cl_tend X X')).congr fun k => by unfold sX; rw [hX]))
    Wh0.topologicalClosure Wh0.isClosed_topologicalClosure
    (fun t => by
      show _ ∈ closure (Wh0 : Set (HS σ U × HS σ U)); rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨X, X', hX, hd⟩ := near t ε hε; exact ⟨_, ⟨X, X', hX, rfl⟩, hd⟩)
    (cl σ U aB) (C := 1/2) (by norm_num)
    (fun x hx => by
      have cl0 : IsClosed {x : HS σ U × HS σ U | ((inner ℂ (cl σ U aB) x.1 : ℂ).re)^2 ≤ 1/2 * (inner ℂ x.1 x.2 : ℂ).re} :=
        isClosed_le ((Complex.continuous_re.comp (ci _)).pow 2) (continuous_const.mul (Complex.continuous_re.comp c12))
      refine closure_minimal (s := (Wh0 : Set (HS σ U × HS σ U))) (t := {x | ((inner ℂ (cl σ U aB) x.1 : ℂ).re)^2 ≤ 1/2 * (inner ℂ x.1 x.2 : ℂ).re}) ?_ cl0 (show x ∈ closure (Wh0 : Set (HS σ U × HS σ U)) from hx)
      rintro _ ⟨X, X', ⟨⟨R, l, hX⟩, sX⟩, rfl⟩
      obtain ⟨M, hM⟩ := X.2
      exact Y5 h l sX hM e (far R) G hG ((re (cl_tend X X')).congr fun k => by unfold HX.sX; rw [hX]) (re (aO X)))
    (fun t => by
      have cl0 : IsClosed {x : HS σ U × HS σ U | (inner ℂ (cl σ U aB) x.1 : ℂ).im = 0} := isClosed_eq (Complex.continuous_im.comp (ci _)) continuous_const
      have : (b t, d t) ∈ closure (Wh0 : Set (HS σ U × HS σ U)) := by
        rw [Metric.mem_closure_iff]; intro ε hε
        obtain ⟨X, X', hX, hd⟩ := near t ε hε; exact ⟨_, ⟨X, X', hX, rfl⟩, hd⟩
      exact closure_minimal (s := (Wh0 : Set (HS σ U × HS σ U))) (t := {x | (inner ℂ (cl σ U aB) x.1 : ℂ).im = 0}) realh cl0 this)
  have fin := aO (bB 0)
  have z' : (inner ℂ (cl σ U aB) (cl σ U (bB 0)) : ℂ) = 0 := z
  rw [z'] at fin
  refine fin.congr fun k => ?_
  show ex (σ k) (A k * al 0 B k) = _; rw [al_zero]
#print axioms far_zero
end Orbit
end FH.HX
