/-
FH.R8_D2. The portions of the periodic upper bound actually used in the
common-phase argument. For small tilts use the prior P bound, or the bare
bound below the range of prior sides. At the removal of tilt only finiteness
is needed, and the bare bound suffices.
-/
import FH.R8_Tor
import FH.F4_Press
import FH.KQ_D2
import FH.DT_D2
import FH.KQ_J16
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U
variable {P₀ : Params} {c : DConst} {G : State → ℕ → Prop} {Φ : State → ℕ → MPot}
local notation "er" => ENNReal.ofReal

lemma tor_le_exp {Z : ℝ≥0∞} {x : ℝ} (h : ∀ r : ℝ, er (Real.exp r) ≤ Z → r ≤ x) :
    Z ≤ er (Real.exp x) := by
  by_contra! h'
  obtain ⟨R, r0, r1⟩ := exists_between h'
  have rn : R ≠ 0 := (lt_of_le_of_lt (zero_le _) r0).ne'
  have rt : R ≠ ⊤ := ne_top_of_lt r1
  have rr : er (Real.exp (Real.log R.toReal)) = R := by
    rw [Real.exp_log (ENNReal.toReal_pos rn rt), ENNReal.ofReal_toReal rt]
  have hx := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (h _ (rr.le.trans r1.le)))
  rw [rr] at hx
  exact (not_le_of_gt r0) hx

lemma cube_size {m : ℕ} (hd : b₀ ∣ m) (hm : 0 < m) :
    1 ≤ m / b₀ ∧ ((b₀ : ℝ) * (m / b₀ : ℕ)) = m ∧ (cubeBox (m / b₀)).IsCube ∧
    (cubeBox (m / b₀)).s = m ∧ (cubeBox (m / b₀)).vol = (m : ℝ) ^ 3 := by
  have h1 : 1 ≤ m / b₀ := (Nat.one_le_div_iff (by norm_num [b₀])).2 (Nat.le_of_dvd hm hd)
  have h2 : ((b₀ : ℝ) * (m / b₀ : ℕ)) = m := by exact_mod_cast Nat.mul_div_cancel' hd
  refine ⟨h1, h2, ?_, (KQ.cb_len h1).trans h2, by rw [KQ.cb_vol h1, h2]⟩
  refine ⟨⟨by simp [cubeBox], by simp [cubeBox], dvd_mul_right _ _, dvd_mul_right _ _⟩, rfl, ?_, rfl⟩
  simp only [cubeBox]
  push_cast
  rw [sub_self, abs_zero]
  positivity

lemma torus_upper {S : State} {m : ℕ} (hd : b₀ ∣ m) (hm : 0 < m)
    (hs : StateOk P₀ c S) (h0 : 0 ≤ c.str) (hp : ∃ Ψ, KQ.Sup S Ψ)
    (ha : FHGR.U.PotOkM S.P.ε₀ (Φ S m)) {C B : ℝ} (hb : (m : ℝ) ^ 3 * B ≤ C)
    (hi : ∃ β : Finset Cell → ℝ, (∀ X h, |Φ S m X h [] - S.Φ X h| ≤ β X) ∧
      ∀ (z : Cell) (T : Finset (Finset Cell)), (∀ X ∈ T, z ∈ X) → ∑ X ∈ T, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ B)
    {b : V3_D} (hw : n3 b ≤ 1) {x : ℝ}
    (hx : openSup S c.str (cubeBox (m / b₀)) b ≤ (x : EReal)) :
    Zper S.P (DT.tor Φ S) m b ≤ er (Real.exp ((56 + 4224 * P₀.τ) * (m : ℝ) ^ 2 + C + x)) := by
  obtain ⟨Ψ, hΨ⟩ := hp
  obtain ⟨h1, h2, -⟩ := cube_size hd hm
  rw [zper_tor _ _ _ _ hd hm]
  apply tor_le_exp
  intro r hr
  have u := KQ.tor_low hs.pot hΨ ha hi h0 h1 hw hx (G := r) (by rw [Nat.mul_div_cancel' hd]; exact hr)
  rw [hs.same.τ, h2] at u
  linarith

lemma rpow_side {m σ : ℝ} (hm : 1 ≤ m) (hσ : 0 < σ) :
    m ^ 2 ≤ m ^ (2 + σ) := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)

lemma zero_cost {m C : ℝ} {A : PriorPreds} {S : State} {D : ℝ}
    (hs : StateOk P₀ c S) (pri : SPrior_D A c S D) (hm : 1 ≤ m) (h : m ≤ 3 / 2 * S.Df) :
    C * (S.P.ε₀ * m ^ 3 + m ^ 2) ≤ (5 / 2 * |C|) * m ^ (2 + S.P.σ) := by
  have e : S.P.ε₀ * m ≤ 3 / 2 := by
    linarith [mul_le_mul_of_nonneg_left h hs.eps, pri.e1]
  have hε := hs.eps
  have hm0 : 0 ≤ m := by linarith
  calc
    _ ≤ |C| * (S.P.ε₀ * m ^ 3 + m ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C| * (5 / 2 * m ^ 2) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right e (sq_nonneg m)]) (abs_nonneg _)
    _ = 5 / 2 * |C| * m ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_side hm hs.exp.σpos) (by positivity)

lemma carry_cost {m σ τ : ℝ} (C : ℝ) (hm : 1 ≤ m) (hσ : 0 < σ) (hτ : 0 < τ) :
    (56 + 4224 * τ) * m ^ 2 + C ≤ (56 + 4224 * τ + |C|) * m ^ (2 + σ) := by
  have hp := rpow_side hm hσ
  rw [add_mul (56 + _)]
  exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
    ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) ((one_le_pow₀ hm).trans hp)))

lemma small_open {A : PriorPreds} {Ok : State → ℝ → Prop} {S : State}
    {C C₁ C₂ Cb D : ℝ} {m : ℕ} {Q : Box} {b : V3_D} (hs : StateOk P₀ c S) (ho : Ok S D)
    (pri : SPrior_D A c S D) (p4 : KQ.P4 A P₀ c Ok C₁ C₂)
    (hm : 1 ≤ (m : ℝ)) (ml : (m : ℝ) ≤ (1 - c.cgap) * D)
    (hq : Q.IsCube) (hle : Q.s = m) (hv : Q.vol = (m : ℝ) ^ 3)
    (h16 : c.str ≤ 16) (hb : n3 b ≤ DT.rad S.P m)
    (bare : openSup S c.str Q b ≤ ((S.P.p * (m : ℝ) ^ 3 + Cb * n3 b ^ 2 * (m : ℝ) ^ 3 +
      C * (S.P.ε₀ * (m : ℝ) ^ 3 + (m : ℝ) ^ 2) : ℝ) : EReal)) :
    openSup S c.str Q b ≤ ((S.P.p * (m : ℝ) ^ 3 + max C₁ Cb * n3 b ^ 2 * (m : ℝ) ^ 3 +
      (|C₂| + 5 / 2 * |C|) * (m : ℝ) ^ (2 + S.P.σ) : ℝ) : EReal) := by
  have hZ : 0 ≤ (m : ℝ) ^ (2 + S.P.σ) := by positivity
  have hd : ∀ t, t ≤ max C₁ Cb → t * n3 b ^ 2 * (m : ℝ) ^ 3 ≤ max C₁ Cb * n3 b ^ 2 * (m : ℝ) ^ 3 :=
    fun t ht => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (by positivity)
  by_cases h : 3 / 2 * S.Df ≤ (m : ℝ)
  · apply KQ.unr_half h16
    intro lam hl
    have ph := p4 S D hs ho m hm (pri.sides m h ml).2.1 Q lam b hq hle hl hb
    rw [hv] at ph
    refine ph.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (add_le_add (add_le_add le_rfl (hd _ (le_max_left _ _))) ?_)))
    exact mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans (le_add_of_nonneg_right (by positivity))) hZ
  · refine bare.trans (EReal.coe_le_coe_iff.2 (add_le_add (add_le_add le_rfl (hd _ (le_max_right _ _))) ?_))
    exact (zero_cost hs pri hm (le_of_not_ge h)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hZ)

/-- The pressure-correct upper bound throughout the small-tilt window and finiteness at all tilts of norm at most one.
    D.13 needs the zero-tilt case and finiteness, D.10 needs the full window. The prefix is used on the same tori as D.16. -/
theorem d2_use [FHGR.U.Item3] {A : PriorPreds} {Ok : State → ℝ → Prop} {C₁ C₂ : ℝ}
    (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hμ : 0 ≤ c.cμ)
    (p4 : KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (pfx : KQ.Pfx P₀ c Ok Φ)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (hok : ∀ S D, SOk P₀ c S → Tori G c S D → Ok S D) :
    KQ.D2at A G P₀ c (DT.tor Φ) 1 ∧ DT.D2small A G P₀ c (DT.tor Φ) := by
  obtain ⟨cp, hcp, D₁, hsup'⟩ := hsup
  obtain ⟨N, hn⟩ := exists_nat_gt D₁
  obtain ⟨Cpx, m₀, pf⟩ := pfx
  obtain ⟨Cb, -, hF⟩ := FH.F4.f8_of (P₀ := P₀)
  let O := fun S D => SOk P₀ c S ∧ SPrior_D A c S D ∧ Tori G c S D ∧ D₁ ≤ D
  obtain ⟨C, hf⟩ := hF c O cp hμ hcp
    (fun S D _ h => (hsup' S D h.1 h.2.1 h.2.2.1 h.2.2.2).1)
    (fun S D _ h => (hsup' S D h.1 h.2.1 h.2.2.1 h.2.2.2).2) Cb le_rfl
  let Cu := 56 + 4224 * P₀.τ + |Cpx| + (|C₂| + 5 / 2 * |C|)
  suffices H : ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G c S D →
      ∀ m : ℕ, max m₀ N ≤ m → b₀ ∣ m → 0 < m → (m : ℝ) ≤ (1 - c.cgap) * D →
      (∀ b : V3_D, n3 b ≤ DT.rad S.P m → upper (Zper S.P (DT.tor Φ S) m b)
        (S.P.p * (m : ℝ) ^ 3 + max C₁ Cb * V3_D.sq b * (m : ℝ) ^ 3 +
          Cu * (m : ℝ) ^ (2 + S.P.σ))) ∧
      ∀ w : V3_D, n3 w ≤ 1 → Zper S.P (DT.tor Φ S) m w ≠ ⊤ by
    refine ⟨⟨Cu, max m₀ N, fun S D hs pri ht m hm0 hd hm ml => ?_⟩,
      max C₁ Cb, Cu, max m₀ N, fun S D hs pri ht m hm0 hd hm ml => (H S D hs pri ht m hm0 hd hm ml).1⟩
    obtain ⟨hu, hf⟩ := H S D hs pri ht m hm0 hd hm ml
    refine ⟨?_, hf⟩
    have hz : n3 (0 : V3_D) ≤ DT.rad S.P m := by
      simp [n3, DT.rad]
      constructor <;> positivity
    simpa [V3_D.sq] using hu 0 hz
  intro S D hs pri ht m hm0 hd hm ml
  obtain ⟨hm1, hm2⟩ := max_le_iff.1 hm0
  obtain ⟨-, -, hq, hle, hv⟩ := cube_size hd hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have md : (m : ℝ) ≤ D := by
    obtain ⟨hg, hg'⟩ := hs.d1.gap
    have d : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) ml) (by linarith)
    linarith [mul_pos hg d]
  have d1 : D₁ ≤ D := hn.le.trans (le_trans (by exact_mod_cast hm2) md)
  have hsup'' := (hsup' S D hs pri ht d1).1
  obtain ⟨hPot, B, hB, hI⟩ := pf S D hs.toStateOk (hok S D hs ht) m hm1 hd ml
  have hO : O S D := ⟨hs, pri, ht, d1⟩
  have ho : ∀ b : V3_D, n3 b ≤ 1 → openSup S c.str (cubeBox (m / b₀)) b ≤
      ((S.P.p * (m : ℝ) ^ 3 + Cb * n3 b ^ 2 * (m : ℝ) ^ 3 +
        C * (S.P.ε₀ * (m : ℝ) ^ 3 + (m : ℝ) ^ 2) : ℝ) : EReal) := by
    intro b hb
    apply KQ.unr_half h16
    intro lam hl
    have H := hf S D hs.toStateOk hO _ lam b hq (hle.symm ▸ m1) (hle.trans_le md) hl hb
    rwa [hv, hle] at H
  constructor
  · intro b hb
    have h1 : n3 b ≤ 1 := hb.trans ((min_le_left _ _).trans
      (Real.rpow_le_one_of_one_le_of_nonpos m1 (by linarith [hs.exp.θpos, hs.exp.θγ])))
    have hz := small_open hs.toStateOk trivial pri p4 m1 ml hq hle hv h16 hb (ho b h1)
    have hu := torus_upper hd hm hs.toStateOk h0 hsup'' hPot hB hI h1 hz
    apply K.up_iff.2
    refine hu.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have he : n3 b ^ 2 = V3_D.sq b := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [he]
    unfold Cu
    linarith only [carry_cost Cpx m1 hs.exp.σpos P₀.hτ]
  · intro w hw
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (torus_upper hd hm hs.toStateOk h0 hsup'' hPot hB hI hw (ho w hw))

end FH.R8
#print axioms FH.R8.d2_use
