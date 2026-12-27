/-
FH.Z_Fill14: **the named core `Core_fill14` (field `fill` of `FH.Y.Asm14R`) is false as encoded** as soon as one state satisfies the standing conditions of Part D.
Cause: the field of Lemma D.15 may be one exceptional cube of level 0 (the whole box). The core then asks for one near-cube of nominal side `2^J m`, with perturbation at most `k`,
and with the volume of `Q`; but `Q` may have perturbation exactly `k` over the nominal side `s = 2^J m + c_P`. The text has the missing hypothesis: a cube of `n³` mesh cells has `n < M_g`
(Lemma D.13.1, ). Smallest correction: `∀ q ∈ pure ∪ exc, 1 ≤ q.1`.
No axioms, no `sorry`.
-/
import FH.DX_D14a
import FH.DR_Sat2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Z
open FH FH.DR FH.Fin
variable {P₀ : Params} {c : DConst} {Pal : Palette}

/-- the state with density centre 1 -/
def nu1 (S : State) : State := { S with P := { S.P with ν := 1 } }
theorem zfree_nu1 (S : State) (e : Ext) (Q : Box) (lam : Record) : Zfree (nu1 S) 0 e Q lam = Zfree S 0 e Q lam := by
  unfold Zfree Zcirc kernel
  refine tsum_congr fun n => tsum_congr fun ev => lintegral_congr fun ts => ?_
  unfold weight
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rfl
theorem sok_nu1 {S : State} (h : SOk P₀ c S) : SOk P₀ c (nu1 S) := by
  have hs := h.toStateOk
  refine ⟨⟨⟨?_, ?_, ?_, ?_, hs.supp, hs.mu, ?_, hs.pr, hs.eps⟩, h.meas⟩, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hs.same
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := hs.exp
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hs.d1
    exact ⟨a1, a2, a3, a4, a5, a6, by simp [nu1], a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs.pot
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  · have h1 : 0 ≤ c.cμ * S.P.ε₀ := (abs_nonneg _).trans hs.mu
    simpa [nu1] using h1
  · rcases h.pres with hp | hp
    · left
      intro ε hε
      have e : ∀ Q, openSup (nu1 S) c.str Q 0 = openSup S c.str Q 0 := fun Q => by
        unfold openSup; simp only [zfree_nu1]
      simp only [e]
      exact hp ε hε
    · exact Or.inr hp
/-- the standing conditions do not depend on `k₀`, apart from its lower bound -/
theorem sok_kk {S : State} {k k' : ℝ} (hk : KOk P₀ c k') (h : SOk P₀ (c.kk k) S) : SOk P₀ (c.kk k') S := by
  have hs := h.toStateOk
  have eB : S.P.B = P₀.B := hs.same.B
  exact ⟨⟨⟨hs.same, hs.exp, { hs.d1 with k0 := by rw [eB]; exact hk }, hs.pot, hs.supp, hs.mu, hs.nu, hs.pr, hs.eps⟩, h.meas⟩, h.pres⟩

/-- the cube of side `L` with another nominal side -/
def boxS (L : ℕ) (hL : 0 < L) (s : ℝ) : Box := { exBox L hL with s := s }
theorem reg_boxS {P : Params} {L : ℕ} {hL : 0 < L} {s : ℝ} {lam : Record} (hs : lastLevel P.B s = lastLevel P.B L) (h : Regular Pal P (exBox L hL) lam 0) :
    Regular Pal P (boxS L hL s) lam 0 := by
  have hs' : lastLevel P.B (boxS L hL s).s = lastLevel P.B (exBox L hL).s := hs
  refine ⟨h.wf, h.half, fun f => ⟨fun h1 T hT hf => ?_, fun h1 T hT hf => ?_, fun T hT hf => ?_⟩, h.site, h.net, h.par⟩
  · rw [hs'] at hT; exact (h.face f).lat h1 T hT hf
  · rw [hs'] at hT; exact (h.face f).tem h1 T hT hf
  · have hT' : T ∈ allTiles P.B (exBox L hL) := by unfold allTiles at hT ⊢; rwa [hs'] at hT
    have := (h.face f).r1 T hT' hf
    simp only [Pi.zero_apply, zero_mul] at this ⊢
    exact this

theorem flux_rec0 {P : Params} {L : ℕ} {hL : 0 < L} (hP : P.ν = 1) (h256 : 256 ∣ L) (h512 : 512 ≤ P.B) (hBL : P.B ≤ L) (s : ℝ) (f : Face) :
    flux P (boxS L hL s) (rec0 Pal hL P.B) ⟨f, 0, 0, 0⟩ = 0 :=
  rec0_flux Pal hL (T := ⟨f, 0, 0, 0⟩) h256 h512 hBL hP ⟨Nat.zero_le _, by simp, by simp⟩

/-- same last level for `s` slightly below `L = B·3p·2^n` -/
theorem level_eq {B p n : ℕ} (hB : 0 < B) (hp : 0 < p) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ B * 2 ^ n) :
    lastLevel B (((B * (3 * p) * 2 ^ n : ℕ) : ℝ) - x) = lastLevel B ((B * (3 * p) * 2 ^ n : ℕ) : ℝ) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  set e := Nat.log 2 (3 * p) with he
  have h1 : 2 ^ e ≤ 3 * p := Nat.pow_log_le_self 2 (by omega)
  have h2 : 3 * p < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : 2 ^ e ≠ 3 * p := by
    intro h
    have : 3 ∣ 2 ^ e := ⟨p, h⟩
    have := (Nat.prime_three).dvd_of_dvd_pow this
    omega
  have h4 : 2 ^ e + 1 ≤ 3 * p := by omega
  have e1 : ((B * (3 * p) * 2 ^ n : ℕ) : ℝ) / B = ((3 * p * 2 ^ n : ℕ) : ℝ) := by push_cast; field_simp
  have a1 : (2 : ℕ) ^ (e + n) + 2 ^ n ≤ 3 * p * 2 ^ n := by rw [pow_add]; nlinarith [Nat.mul_le_mul_right (2 ^ n) h4]
  have a2 : 3 * p * 2 ^ n < 2 ^ (e + n + 1) := by
    rw [show e + n + 1 = (e + 1) + n by ring, pow_add]; exact Nat.mul_lt_mul_of_pos_right h2 (by positivity)
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 2 ^ n → Nat.log 2 ⌊((3 * p * 2 ^ n : ℕ) : ℝ) - y⌋₊ = e + n := by
    intro y hy0 hy
    have a1' : ((2 : ℝ) ^ (e + n)) + 2 ^ n ≤ ((3 * p * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast a1
    refine Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_floor (by push_cast at a1' ⊢; linarith)) ?_
    refine lt_of_le_of_lt (Nat.floor_le_floor (sub_le_self _ hy0)) ?_
    rwa [Nat.floor_natCast]
  unfold lastLevel
  rw [sub_div, e1, key (x / B) (by positivity) (by rw [div_le_iff₀ hBr]; linarith)]
  have := key 0 le_rfl (by positivity)
  rw [sub_zero] at this; exact this.symm

/-- a phase outside a set of measure `≤ c/2` -/
theorem exists_phase {cP : ℝ} (hc : 0 < cP) {Θ : Set ℝ} (h : volume Θ ≤ ENNReal.ofReal (cP / 2)) : ∃ θ, θ ∈ Set.Ico 0 cP \ Θ := by
  by_contra hne
  have hsub : Set.Ico 0 cP ⊆ Θ := fun x hx => by by_contra h'; exact hne ⟨x, hx, h'⟩
  have h1 := (measure_mono hsub).trans h
  rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

/-- the zero field with one exceptional cube, the whole box -/
theorem field0 {g : Face → ℝ} (hg : ∀ f, g f = 0) : FieldOk g (fun _ : Fin 1 => (0 : V3_D)) 0 0 (fun _ => 0) ∅ {(0, 0, 0, 0)} (fun _ => 0) := by
  refine ⟨⟨measurable_const, by simp [V3_D.sq]⟩, ?_, by simp [V3_D.sq], by simp, ?_, by simp, by simp, by simp⟩
  · intro f _
    have e : pairJ (fun T => g T.f / 4 ^ T.j) f = fun _ => 0 := by funext j; simp [pairJ, hg]
    rw [e]; simp [workOf]
  · intro x hx
    refine ⟨(0, 0, 0, 0), ⟨by simp, ?_⟩, fun q hq => by simpa using hq.1⟩
    intro i _
    have := hx i (Set.mem_univ i)
    fin_cases i <;> simp_all [dyCube] <;> exact le_of_lt this.1

set_option maxHeartbeats 2000000 in
/-- **`Core_fill14` is false** if any state satisfies the standing conditions of Part D for some admitted `k₀`. -/
theorem not_Core_fill14 {qP : ℕ} (hq : CPis c qP) {k₁ : ℝ} {S : State} (hS : SOk P₀ (c.kk k₁) S) : ¬ Core_fill14 P₀ c Pal := by
  rintro ⟨C₇, -, H⟩
  obtain ⟨hq0, hcP⟩ := hq
  set p : ℕ := b₀ * qP with hp
  have hp0 : 0 < p := Nat.mul_pos (by norm_num [b₀]) hq0
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have ecP : c.cP = p := by rw [hcP, hp]; push_cast; ring
  -- `k = 4pA - p`, large enough
  obtain ⟨A, hA⟩ := exists_nat_ge ((2 * c.cP * ((2 : ℝ) ^ 2 + 1) + 4 * P₀.B + 4 * c.cP + p) / (4 * p))
  rw [div_le_iff₀ (by positivity)] at hA
  set k : ℝ := 4 * p * A - p with hk
  have hk1 : 2 * c.cP * ((2 : ℝ) ^ 2 + 1) + 4 * P₀.B + 4 * c.cP ≤ k := by rw [hk]; linarith
  have hB0 : (0 : ℝ) ≤ P₀.B := Nat.cast_nonneg _
  have hkk : KOk P₀ c k := by unfold KOk; rw [ecP] at hk1 ⊢; linarith
  have hk0 : 0 < k := by rw [ecP] at hk1; linarith
  obtain ⟨Cm, Eg, -, -, H⟩ := H 0 0 0 2 le_rfl k hk1
  obtain ⟨s₀, H⟩ := H 1 one_pos
  have hS1 := sok_nu1 (sok_kk hkk hS)
  set S' := nu1 S with hS'
  obtain ⟨h256, h512⟩ := grain512 hS1.toStateOk
  set B := S'.P.B with hB
  have hBr : (512 : ℝ) ≤ B := by exact_mod_cast h512
  -- the side
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn1, hn2⟩ := ((hlim.eventually_ge_atTop (|s₀| + k)).and (hlim.eventually_ge_atTop (17 * k))).exists
  set L : ℕ := B * (3 * p) * 2 ^ n with hL
  have hL0 : 0 < L := by have : 0 < B := by omega
                         positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hLr : (L : ℝ) = B * (3 * p) * 2 ^ n := by rw [hL]; push_cast; ring
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  have hL2 : (2 : ℝ) ^ n ≤ L := by rw [hLr]; nlinarith [mul_le_mul (show (1 : ℝ) ≤ B by linarith) (show (1 : ℝ) ≤ 3 * p by linarith) zero_le_one (by linarith)]
  have h256L : 256 ∣ L := by rw [hL, mul_assoc]; exact h256.mul_right _
  have hBL : B ≤ L := by
    rw [hL, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hlev : lastLevel B ((L : ℝ) - k) = lastLevel B L :=
    level_eq (by omega) hp0 hk0.le (by nlinarith)
  set Q := boxS L hL0 (L - k) with hQ
  have hreg : Regular Pal S'.P Q (rec0 Pal hL0 B) 0 := reg_boxS hlev (rec0_regular Pal hL0 (P := S'.P) h256L h512 hBL rfl)
  have hQs : Q.s = L - k := rfl
  have hKn : Kn (c.kk k) Q.s = k := by
    unfold Kn; rw [hQs]; change min k _ = k
    refine min_eq_left ?_
    have : 0 < c.cP := by rw [ecP]; exact hpr
    change k ≤ ((L : ℝ) - k) / 16 + 2 * c.cP
    linarith
  have hnear : Near (c.kk k) Q := by
    unfold Near Box.IsNearCube
    rw [hKn, hQs]
    refine ⟨ex_lattice hL0 h256L, ?_, ?_, ?_⟩ <;>
    · change |(L : ℝ) - (L - k)| ≤ k
      rw [sub_sub_cancel, abs_of_pos hk0]
  have hmn : ∀ f, meanNorm S'.P (Q.s ^ (-(γp S'.P))) Q (rec0 Pal hL0 B) f = 0 := fun f => by
    unfold meanNorm; rw [hQ, flux_rec0 (P := S'.P) rfl h256L h512 hBL, zero_div]
  -- the mesh
  obtain ⟨B', hB'⟩ : ∃ B', B = 4 * B' := by obtain ⟨y, hy⟩ := h256; exact ⟨64 * y, by rw [hy]; ring⟩
  have hbig : A ≤ B' * 3 * 2 ^ n := by
    have h1 : (4 : ℝ) * p * A ≤ L := by
      have : (p : ℝ) ≤ k := by rw [ecP] at hk1; linarith
      linarith
    rw [hLr, hB'] at h1
    have h2 : (A : ℝ) ≤ B' * 3 * 2 ^ n := by
      push_cast at h1
      have : (4 * p : ℝ) * A ≤ (4 * p) * (B' * 3 * 2 ^ n) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    exact_mod_cast h2
  set m : ℕ := p * (B' * 3 * 2 ^ n - A) with hm
  have hmr : (4 : ℝ) * m = L - 4 * p * A := by
    rw [hm, hLr, hB']; push_cast [Nat.cast_sub hbig]; ring
  obtain ⟨Θ, hΘ, H⟩ := H S' hS1 Q (rec0 Pal hL0 B) 0 .open_ hnear (by rw [hQs]; have := le_abs_self s₀; linarith) trivial hreg
    (fun f => by rw [hmn, abs_zero]) qP ⟨hq0, hcP⟩ m (Dvd.intro _ rfl) (by
      have : (m : ℝ) - Q.s / 2 ^ 2 = -(p / 4) := by rw [hQs, hk]; linarith
      rw [this, abs_neg, abs_of_pos (by positivity), ecP]; linarith)
  obtain ⟨θ, hθ⟩ := exists_phase (by rw [ecP]; exact hpr) hΘ
  obtain ⟨N, Sl, V, rV, -, hvol, hs, -, hexc, -⟩ := H θ hθ 1 (fun _ => 0) (fun _ => 0) ∅ {(0, 0, 0, 0)} (fun _ => 0) (by simp [V3_D.sq]) (field0 hmn)
  have hV := (hexc (0, 0, 0, 0) (by simp)).1
  have hVs := hs (0, 0, 0, 0) (by simp)
  simp only [Finset.empty_union, Finset.sum_singleton] at hvol
  set V0 := V (0, 0, 0, 0)
  have hVs' : V0.s = L - 4 * p * A := by rw [hVs, ← hmr]; norm_num
  obtain ⟨-, b1, b2, b3⟩ := hV
  have hK : Kn (c.kk k) V0.s ≤ k := min_le_left _ _
  have c1 : (V0.L1 : ℝ) ≤ L - p := by linarith [(abs_le.1 b1).2]
  have c2 : (V0.L2 : ℝ) ≤ L - p := by linarith [(abs_le.1 b2).2]
  have c3 : V0.len ≤ L - p := by linarith [(abs_le.1 b3).2]
  have d1 : (0 : ℝ) ≤ V0.L1 := Nat.cast_nonneg _
  have d2 : (0 : ℝ) ≤ V0.L2 := Nat.cast_nonneg _
  have d3 := V0.hlen
  have hx : (0 : ℝ) ≤ L - p := d1.trans c1
  have e1 : V0.vol ≤ (L - p) * (L - p) * (L - p) := by unfold Box.vol; gcongr
  have e2 : Q.vol = (L : ℝ) * L * L := rfl
  have e3 : ((L : ℝ) - p) * (L - p) * (L - p) < L * L * L := by
    have : (L : ℝ) - p < L := by linarith
    have hLp : (0 : ℝ) < L := by exact_mod_cast hL0
    calc _ ≤ ((L : ℝ) * L) * (L - p) := by gcongr <;> linarith
      _ < _ := by gcongr
  rw [hvol, e2] at e1
  linarith

#print axioms not_Core_fill14
end FH.Z
