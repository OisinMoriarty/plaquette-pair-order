/-
FH.HX_UC: conjugation `e^{-S} A e^{S}` of a local operator `A` by a sum `S` of local letters that need not be skew: the series of nested commutators converges in norm when the letters
are small, with a bound that depends on the size of the support of `A` only (`dr_type`), and it is Lipschitz in the letters. Used for the tilted rotation in Lemma G.12.
-/
import FH.HX_TZP

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH.HI FH.HR FH.HX FH.HX.Pm FH.P

section ser
variable {n : Type} [Fintype n] [DecidableEq n]
/-- `A ↦ [S,A]` iterated -/
def adn (S : Matrix n n ℂ) : ℕ → Matrix n n ℂ → Matrix n n ℂ
  | 0, A => A
  | k+1, A => adn S k (brk S A)
/-- `e^{-S} A e^{S}` -/
def dr (S A : Matrix n n ℂ) : Matrix n n ℂ := E (-S) * A * E S
def psum (S A : Matrix n n ℂ) (N : ℕ) : Matrix n n ℂ := ∑ k ∈ Finset.range N, (((-1)^k * (k ! : ℝ)⁻¹ : ℝ) : ℂ) • adn S k A
lemma adn_lin (S : Matrix n n ℂ) (k : ℕ) (A : Matrix n n ℂ) : ((LinearMap.mulLeft ℂ (-S) + LinearMap.mulRight ℂ S)^k) A = ((-1:ℂ)^k) • adn S k A := by
  induction k generalizing A with
  | zero => simp [adn]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have : (LinearMap.mulLeft ℂ (-S) + LinearMap.mulRight ℂ S) A = (-1:ℂ) • brk S A := by
      rw [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]; unfold brk; rw [neg_one_smul]; noncomm_ring
    rw [this, map_smul, ih, smul_smul, pow_succ, mul_comm]; rfl
lemma cauchy (S A : Matrix n n ℂ) (k : ℕ) : ∑ p ∈ Finset.antidiagonal k, (((p.1)! : ℝ)⁻¹ • (-S)^p.1 * A) * (((p.2)! : ℝ)⁻¹ • S^p.2) = (((-1)^k * (k ! : ℝ)⁻¹ : ℝ) : ℂ) • adn S k A := by
  have h := (LinearMap.commute_mulLeft_right (R := ℂ) (A := Matrix n n ℂ) (-S) S).add_pow' k
  have h2 := congrArg (fun f => f A) h
  dsimp only at h2; rw [adn_lin] at h2
  have e : (((-1)^k * (k ! : ℝ)⁻¹ : ℝ) : ℂ) • adn S k A = ((k ! : ℂ)⁻¹) • ((-1:ℂ)^k • adn S k A) := by rw [smul_smul]; congr 1; push_cast; ring
  rw [e, h2, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [LinearMap.smul_apply, Module.End.mul_apply, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  have hk := Finset.mem_antidiagonal.mp hp
  have ch : (k.choose p.1 : ℂ) * ((p.1)! * (p.2)!) = k ! := by
    rw [← hk]; have := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2; rw [show (p.1+p.2).choose p.2 = (p.1+p.2).choose p.1 from (Nat.choose_symm_add).symm] at this
    rw [← mul_assoc]; exact_mod_cast this
  have f1 : ((p.1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f2 : ((p.2)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f3 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have rc : ∀ (r : ℝ) (B : Matrix n n ℂ), r • B = (r:ℂ) • B := fun r B => by ext i j; simp
  rw [rc, rc, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_assoc]; congr 1
  push_cast; field_simp; rw [← ch]; ring
section N
open FH.AR
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] nrg nal nalR cpl
lemma ser0 (S A : Matrix n n ℂ) (i j : n) : Tendsto (fun N => psum S A N i j) atTop (𝓝 (dr S A i j)) := by
  have s1 := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (-S)
  have s2 := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) S
  have s1' : Summable fun k : ℕ => ‖((k ! : ℝ)⁻¹ • (-S)^k) * A‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_mul_le _ _) (s1.mul_right ‖A‖)
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s1' s2
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm s1' s2).of_norm
  have e : dr S A = (∑' k : ℕ, ((k ! : ℝ)⁻¹ • (-S)^k) * A) * ∑' k : ℕ, (k ! : ℝ)⁻¹ • S^k := by
    unfold dr E; rw [s1.of_norm.tsum_mul_right, NormedSpace.exp_eq_tsum]
  have t := hs.hasSum.tendsto_sum_nat
  rw [← h, ← e] at t
  have c := ((ent i j).continuous.tendsto (dr S A)).comp t
  refine c.congr fun N => ?_
  show (∑ k ∈ Finset.range N, _ : Matrix n n ℂ) i j = _
  unfold psum; rw [Finset.sum_congr rfl fun k _ => cauchy S A k]
end N
/-- the partial sums tend to the conjugate -/
lemma ser (S A : Matrix n n ℂ) : Tendsto (psum S A) atTop (𝓝 (dr S A)) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ser0 S A i j
/-- bounds pass to the limit -/
lemma opN_lim {F : ℕ → Matrix n n ℂ} {G : Matrix n n ℂ} (h : Tendsto F atTop (𝓝 G)) {c : ℝ} (hc : 0 ≤ c) (hF : ∀ N, opN (F N) ≤ c) : opN G ≤ c := by
  refine opN_le hc fun v => ?_
  have t : Tendsto (fun N => ‖act (F N) v‖) atTop (𝓝 ‖act G v‖) := by
    refine Tendsto.norm ?_
    have : Tendsto (fun N => (WithLp.ofLp (act (F N) v))) atTop (𝓝 (WithLp.ofLp (act G v))) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      show Tendsto (fun N => act (F N) v i) atTop (𝓝 (act G v i)); simp only [act_apply]
      exact tendsto_finset_sum _ fun j _ => ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i)) j).mul_const _
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp this
  exact le_of_tendsto t (Eventually.of_forall fun N => (norm_act_le _ _).trans (mul_le_mul_of_nonneg_right (hF N) (norm_nonneg _)))
end ser

/-- tail of the series from order `m` on -/
def tl (m : ℕ) {n : Type} [Fintype n] [DecidableEq n] (S A : Matrix n n ℂ) : Matrix n n ℂ := dr S A - psum S A m

section T3
variable {n : Type} [Fintype n] [DecidableEq n]
/-- three matrices (at fields `b`, `-b`, `0`) with bounds of the first differences and of the second difference -/
structure T3 (a δ : ℝ) (A B Z : Matrix n n ℂ) : Prop where
  p : opN A ≤ a
  m : opN B ≤ a
  z : opN Z ≤ a
  dp : opN (A - Z) ≤ δ * a
  dm : opN (B - Z) ≤ δ * a
  d2 : opN (A + B - Z - Z) ≤ δ^2 * a
variable {a a' b δ δ' κ K : ℝ} {A B Z A' B' Z' : Matrix n n ℂ}
lemma T3.nn (h : T3 a δ A B Z) : 0 ≤ a := (opN_nonneg _).trans h.p
lemma T3.mono (h : T3 a δ A B Z) (h0 : 0 ≤ δ) (h1 : a ≤ a') (h2 : δ ≤ δ') : T3 a' δ' A B Z := by
  have := h.nn; have d' := h0.trans h2
  exact ⟨h.p.trans h1, h.m.trans h1, h.z.trans h1, h.dp.trans (by gcongr), h.dm.trans (by gcongr), h.d2.trans (by gcongr)⟩
lemma T3.absorb {K : ℝ} (h : T3 a (K * δ) A B Z) (hK : 1 ≤ K) (h0 : 0 ≤ δ) : T3 (K^2 * a) δ A B Z := by
  have a0 := h.nn
  have k1 : a ≤ K^2 * a := le_mul_of_one_le_left a0 (one_le_pow₀ hK)
  have k2 : K * δ * a ≤ δ * (K^2 * a) := by nlinarith [mul_nonneg (mul_nonneg h0 a0) (mul_nonneg (by linarith : 0 ≤ K) (by linarith : 0 ≤ K - 1))]
  exact ⟨h.p.trans k1, h.m.trans k1, h.z.trans k1, h.dp.trans k2, h.dm.trans k2, h.d2.trans (le_of_eq (by ring))⟩
lemma T3.const (A : Matrix n n ℂ) (h : opN A ≤ a) (h0 : 0 ≤ δ) : T3 a δ A A A := by
  have := (opN_nonneg _).trans h
  refine ⟨h, h, h, ?_, ?_, ?_⟩ <;> simp only [sub_self, add_sub_cancel_right] <;> rw [opN_zero'] <;> positivity
lemma T3.add (h : T3 a δ A B Z) (h' : T3 a' δ A' B' Z') : T3 (a + a') δ (A + A') (B + B') (Z + Z') := by
  refine ⟨(opN_add _ _).trans (add_le_add h.p h'.p), (opN_add _ _).trans (add_le_add h.m h'.m), (opN_add _ _).trans (add_le_add h.z h'.z), ?_, ?_, ?_⟩
  · rw [show A + A' - (Z + Z') = (A - Z) + (A' - Z') by abel, mul_add]; exact (opN_add _ _).trans (add_le_add h.dp h'.dp)
  · rw [show B + B' - (Z + Z') = (B - Z) + (B' - Z') by abel, mul_add]; exact (opN_add _ _).trans (add_le_add h.dm h'.dm)
  · rw [show A + A' + (B + B') - (Z + Z') - (Z + Z') = (A + B - Z - Z) + (A' + B' - Z' - Z') by abel, mul_add]; exact (opN_add _ _).trans (add_le_add h.d2 h'.d2)
lemma T3.smul (h : T3 a δ A B Z) (z : ℂ) : T3 (‖z‖ * a) δ (z • A) (z • B) (z • Z) := by
  have k : ∀ {M : Matrix n n ℂ} {c : ℝ}, opN M ≤ c → opN (z • M) ≤ ‖z‖ * c := fun hM => (opN_smul' _ _).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
  refine ⟨k h.p, k h.m, k h.z, ?_, ?_, ?_⟩
  · rw [← smul_sub]; exact (k h.dp).trans_eq (by ring)
  · rw [← smul_sub]; exact (k h.dm).trans_eq (by ring)
  · rw [← smul_add, ← smul_sub, ← smul_sub]; exact (k h.d2).trans_eq (by ring)
lemma T3.neg (h : T3 a δ A B Z) : T3 a δ (-A) (-B) (-Z) := by have := h.smul (-1); simpa using this
lemma T3.sum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {F G H : ι → Matrix n n ℂ} (h : ∀ i ∈ s, T3 (c i) δ (F i) (G i) (H i)) : T3 (∑ i ∈ s, c i) δ (∑ i ∈ s, F i) (∑ i ∈ s, G i) (∑ i ∈ s, H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [opN_zero']
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma T3.lim {F G H : ℕ → Matrix n n ℂ} (hA : Tendsto F atTop (𝓝 A)) (hB : Tendsto G atTop (𝓝 B)) (hZ : Tendsto H atTop (𝓝 Z)) (h0 : 0 ≤ δ) (h : ∀ N, T3 a δ (F N) (G N) (H N)) : T3 a δ A B Z := by
  have a0 := (h 0).nn
  exact ⟨opN_lim hA a0 fun N => (h N).p, opN_lim hB a0 fun N => (h N).m, opN_lim hZ a0 fun N => (h N).z, opN_lim (hA.sub hZ) (by positivity) fun N => (h N).dp,
    opN_lim (hB.sub hZ) (by positivity) fun N => (h N).dm, opN_lim (((hA.add hB).sub hZ).sub hZ) (by positivity) fun N => (h N).d2⟩
/-- maps applied to arguments -/
lemma T3.app {F1 F2 F0 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (V : Matrix n n ℂ → Prop) (hF : ∀ X, V X → T3 (K * opN X) κ (F1 X) (F2 X) (F0 X)) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (h : T3 b δ A B Z)
    (vA : V A) (vB : V B) (vZ : V Z) (vd : ∀ X Y, V X → V Y → V (X - Y)) (va : ∀ X Y, V X → V Y → V (X + Y)) : T3 (K * b) (κ + δ) (F1 A) (F2 B) (F0 Z) := by
  have hp := vd _ _ vA vZ; have hm := vd _ _ vB vZ; have h2 := vd _ _ (vd _ _ (va _ _ vA vB) vZ) vZ
  have t : ∀ {X : Matrix n n ℂ} {c : ℝ}, opN X ≤ c → K * opN X ≤ K * c := fun h => mul_le_mul_of_nonneg_left h hK
  have t2 : ∀ {X : Matrix n n ℂ} {c : ℝ}, opN X ≤ c → κ * (K * opN X) ≤ κ * (K * c) := fun h => mul_le_mul_of_nonneg_left (t h) hκ
  refine ⟨(hF _ vA).p.trans (t h.p), (hF _ vB).m.trans (t h.m), (hF _ vZ).z.trans (t h.z), ?_, ?_, ?_⟩
  · rw [show F1 A - F0 Z = (F1 Z - F0 Z) + F1 (A - Z) by rw [map_sub]; abel]
    refine (opN_add _ _).trans ((add_le_add ((hF _ vZ).dp.trans (t2 h.z)) ((hF _ hp).p.trans (t h.dp))).trans_eq (by ring))
  · rw [show F2 B - F0 Z = (F2 Z - F0 Z) + F2 (B - Z) by rw [map_sub]; abel]
    refine (opN_add _ _).trans ((add_le_add ((hF _ vZ).dm.trans (t2 h.z)) ((hF _ hm).m.trans (t h.dm))).trans_eq (by ring))
  · rw [show F1 A + F2 B - F0 Z - F0 Z = (F1 Z + F2 Z - F0 Z - F0 Z) + F0 (A + B - Z - Z) + (F1 (A - Z) - F0 (A - Z)) + (F2 (B - Z) - F0 (B - Z)) by simp only [map_sub, map_add]; abel]
    have e1 := (hF _ vZ).d2.trans (mul_le_mul_of_nonneg_left (t h.z) (sq_nonneg κ))
    have e2 := (hF _ h2).z.trans (t h.d2)
    have e3 := (hF _ hp).dp.trans (t2 h.dp)
    have e4 := (hF _ hm).dm.trans (t2 h.dm)
    refine (opN_add _ _).trans ((add_le_add ((opN_add _ _).trans (add_le_add ((opN_add _ _).trans (add_le_add e1 e2)) e3)) e4).trans_eq (by ring))
lemma T3.map (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hF : ∀ X, opN (F X) ≤ K * opN X) (hK : 0 ≤ K) (h : T3 b δ A B Z) : T3 (K * b) δ (F A) (F B) (F Z) := by
  have := T3.app (F1 := F) (F2 := F) (F0 := F) (κ := 0) (fun _ => True) (fun X _ => T3.const _ (hF X) le_rfl) hK le_rfl h trivial trivial trivial (fun _ _ _ _ => trivial) fun _ _ _ _ => trivial
  rwa [zero_add] at this
lemma T3.mul (h : T3 a κ A B Z) (h' : T3 b δ A' B' Z') (hκ : 0 ≤ κ) : T3 (a * b) (κ + δ) (A * A') (B * B') (Z * Z') := by
  have k : ∀ {M X : Matrix n n ℂ} {c : ℝ}, opN M ≤ c → opN (M * X) ≤ c * opN X := fun hM => (opN_mul _ _).trans (mul_le_mul_of_nonneg_right hM (opN_nonneg _))
  refine T3.app (F1 := LinearMap.mulLeft ℂ A) (F2 := LinearMap.mulLeft ℂ B) (F0 := LinearMap.mulLeft ℂ Z) (fun _ => True) (fun X _ => ?_) h.nn hκ h' trivial trivial trivial (fun _ _ _ _ => trivial) fun _ _ _ _ => trivial
  simp only [LinearMap.mulLeft_apply]
  refine ⟨k h.p, k h.m, k h.z, ?_, ?_, ?_⟩
  · rw [← sub_mul, ← mul_assoc]; exact k h.dp
  · rw [← sub_mul, ← mul_assoc]; exact k h.dm
  · rw [← add_mul, ← sub_mul, ← sub_mul, ← mul_assoc]; exact k h.d2
end T3

section typ
variable {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} (ho : Function.Injective o)
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
/-- three linear maps with bounds on local operators -/
def Ty (o : S → ℕ) (T1 T2 T0 : MM →ₗ[ℂ] MM) (C ρ δ : ℝ) : Prop :=
  ∀ (Y : Finset S) (k : Bool) (A : MM), Al o Y k A → T3 (C * ρ^Y.card * opN A) δ (T1 A) (T2 A) (T0 A)
/-- three families of local letters with the same supports -/
structure Lt (o : S → ℕ) {J : Type} [Fintype J] (s1 s2 s0 : J → MM) (X : J → Finset S) (k c : ℕ) (σ δ : ℝ) : Prop where
  a1 : ∀ i, Al o (X i) false (s1 i)
  a2 : ∀ i, Al o (X i) false (s2 i)
  a0 : ∀ i, Al o (X i) false (s0 i)
  k1 : 1 ≤ k
  card : ∀ i, (X i).card ≤ k
  cnt : ∀ Y : Finset S, ∃ N : Finset J, N.card ≤ c * Y.card ∧ ∀ i ∉ N, (s1 i = 0 ∧ s2 i = 0 ∧ s0 i = 0) ∨ Disjoint (X i) Y
  t : ∀ i, T3 σ δ (s1 i) (s2 i) (s0 i)
variable {J : Type} [Fintype J] {s1 s2 s0 : J → Matrix (S → Loc) (S → Loc) ℂ} {X : J → Finset S} {k c : ℕ} {σ δ C ρ η : ℝ} {T1 T2 T0 : Matrix (S → Loc) (S → Loc) ℂ →ₗ[ℂ] Matrix (S → Loc) (S → Loc) ℂ}
lemma Lt.scale (h : Lt o s1 s2 s0 X k c σ δ) (z : ℂ) : Lt o (fun i => z • s1 i) (fun i => z • s2 i) (fun i => z • s0 i) X k c (‖z‖ * σ) δ :=
  ⟨fun i => (h.a1 i).smul z, fun i => (h.a2 i).smul z, fun i => (h.a0 i).smul z, h.k1, h.card, fun Y => by
    obtain ⟨N, h1, h2⟩ := h.cnt Y
    refine ⟨N, h1, fun i hi => (h2 i hi).imp_left fun ⟨a, b, c⟩ => ⟨by rw [a, smul_zero], by rw [b, smul_zero], by rw [c, smul_zero]⟩⟩, fun i => (h.t i).smul z⟩
def pdT (k c : ℕ) (σ ρ : ℝ) (y n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (2 * σ * c * ρ^k * (y + k * j : ℕ))
lemma pdT_nn (hσ : 0 ≤ σ) (hρ : 1 ≤ ρ) (y n : ℕ) : 0 ≤ pdT k c σ ρ y n := Finset.prod_nonneg fun j _ => by positivity
lemma pdT_succ (y n : ℕ) : pdT k c σ ρ y (n+1) = (2 * σ * c * ρ^k * y) * pdT k c σ ρ (y + k) n := by
  unfold pdT; rw [Finset.prod_range_succ', mul_comm]; congr 1
  refine Finset.prod_congr rfl fun j _ => ?_; push_cast; ring
lemma pdT_mono (hσ : 0 ≤ σ) (hρ : 1 ≤ ρ) {y y' : ℕ} (h : y ≤ y') (n : ℕ) : pdT k c σ ρ y n ≤ pdT k c σ ρ y' n :=
  Finset.prod_le_prod (fun j _ => by positivity) fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right h _) (by positivity)
lemma pdT_le (hσ : 0 ≤ σ) (hρ : 1 ≤ ρ) (hk : 1 ≤ k) (y n : ℕ) : (n ! : ℝ)⁻¹ * pdT k c σ ρ y n ≤ 2^y * (4 * σ * c * k * ρ^k)^n := by
  have a : pdT k c σ ρ y n ≤ ∏ j ∈ Finset.range n, ((2 * σ * c * k * ρ^k) * (y + j : ℕ)) := by
    refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
    have : ((y + k * j : ℕ) : ℝ) ≤ k * (y + j : ℕ) := by exact_mod_cast (by nlinarith : y + k * j ≤ k * (y + j))
    calc _ ≤ 2 * σ * c * ρ^k * (k * (y + j : ℕ)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have b : ∏ j ∈ Finset.range n, ((2 * σ * c * k * ρ^k) * ((y + j : ℕ):ℝ)) = (2 * σ * c * k * ρ^k)^n * (y.ascFactorial n : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Nat.ascFactorial_eq_prod_range]; push_cast; rfl
  have d : (y.ascFactorial n : ℝ) ≤ n ! * 2^(y+n) := by
    rcases Nat.eq_zero_or_pos y with h | h
    · subst h; cases n with
      | zero => simp
      | succ n => rw [Nat.zero_ascFactorial]; push_cast; positivity
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have : (m+1).ascFactorial n = n ! * (m + n).choose n := Nat.ascFactorial_eq_factorial_mul_choose m n
      rw [show m.succ = m + 1 from rfl, this]
      have q : (m+n).choose n ≤ 2^(m+1+n) := (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast Nat.mul_le_mul_left _ q
  have f0 : (0:ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [b] at a
  calc _ ≤ (n ! : ℝ)⁻¹ * ((2 * σ * c * k * ρ^k)^n * (n ! * 2^(y+n))) := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left d (by positivity))) (by positivity)
    _ = 2^y * ((2 * σ * c * k * ρ^k)^n * 2^n) := by rw [pow_add]; field_simp
    _ = _ := by rw [← mul_pow]; congr 2; ring
lemma brk_Al {Y Z : Finset S} {l : Bool} {A B : Matrix (S → Loc) (S → Loc) ℂ} (hB : Al o Z false B) (hA : Al o Y l A) : Al o (Y ∪ Z) l (brk B A) := by
  have a := (hB.mono (Finset.subset_union_right (s₁ := Y))).mul (hA.mono (Finset.subset_union_left (s₂ := Z)))
  have b := (hA.mono (Finset.subset_union_left (s₂ := Z))).mul (hB.mono (Finset.subset_union_right (s₁ := Y)))
  rw [Bool.false_xor] at a; rw [Bool.xor_false] at b; exact a.sub b
/-- `adn` as a linear map -/
def adL (S0 : Matrix (S → Loc) (S → Loc) ℂ) (n : ℕ) : Matrix (S → Loc) (S → Loc) ℂ →ₗ[ℂ] Matrix (S → Loc) (S → Loc) ℂ := (LinearMap.mulLeft ℂ S0 - LinearMap.mulRight ℂ S0)^n
lemma adL_ap (S0 : Matrix (S → Loc) (S → Loc) ℂ) (n : ℕ) (A : Matrix (S → Loc) (S → Loc) ℂ) : adL S0 n A = adn S0 n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => unfold adL at *; rw [pow_succ, Module.End.mul_apply, ih]; rfl
include ho in
lemma brk_dec {s : J → Matrix (S → Loc) (S → Loc) ℂ} (al : ∀ i, Al o (X i) false (s i)) {Y : Finset S} {l : Bool} {A : Matrix (S → Loc) (S → Loc) ℂ} (hA : Al o Y l A) {N : Finset J} (h2 : ∀ i ∉ N, s i = 0 ∨ Disjoint (X i) Y) :
    brk (∑ i, s i) A = ∑ i ∈ N, brk (s i) A := by
  rw [brk_sm]; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  rcases h2 i hi with h3 | h3
  · rw [h3]; unfold brk; simp
  · exact brk_z ((al i).comm ho h3 hA)
include ho in
/-- **nested brackets** -/
theorem adn_bd (h : Lt o s1 s2 s0 X k c σ δ) (t : Ty o T1 T2 T0 C ρ δ) (hC : 0 ≤ C) (hρ : 1 ≤ ρ) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (n : ℕ) : ∀ (Y : Finset S) (l : Bool) (A : Matrix (S → Loc) (S → Loc) ℂ), Al o Y l A →
    T3 (C * ρ^Y.card * opN A * pdT k c σ ρ Y.card n) ((n + 1) * δ) (T1 (adn (∑ i, s1 i) n A)) (T2 (adn (∑ i, s2 i) n A)) (T0 (adn (∑ i, s0 i) n A)) := by
  induction n with
  | zero => intro Y l A hA; have := t Y l A hA; simpa [pdT, adn] using this
  | succ n ih =>
    intro Y l A hA
    obtain ⟨N, hN, h2⟩ := h.cnt Y
    have r0 : 0 ≤ ρ := by linarith
    have a0 := opN_nonneg A
    have pn := pdT_nn (k := k) (c := c) hσ hρ (Y.card + k) n
    show T3 _ _ (T1 (adn _ n (brk _ A))) (T2 (adn _ n (brk _ A))) (T0 (adn _ n (brk _ A)))
    rw [brk_dec ho h.a1 hA fun i hi => (h2 i hi).imp_left fun e => e.1, brk_dec ho h.a2 hA fun i hi => (h2 i hi).imp_left fun e => e.2.1, brk_dec ho h.a0 hA fun i hi => (h2 i hi).imp_left fun e => e.2.2]
    simp only [← adL_ap, map_sum]
    have one : ∀ i ∈ N, T3 ((C * ρ^(Y.card + k) * pdT k c σ ρ (Y.card + k) n) * (2 * (σ * opN A))) (((n + 1) * δ) + δ) (T1 (adL (∑ i, s1 i) n (brk (s1 i) A))) (T2 (adL (∑ i, s2 i) n (brk (s2 i) A))) (T0 (adL (∑ i, s0 i) n (brk (s0 i) A))) := fun i _ => by
      have cd : (Y ∪ X i).card ≤ Y.card + k := (Finset.card_union_le _ _).trans (Nat.add_le_add_left (h.card i) _)
      have bt : T3 (2 * (σ * opN A)) δ (brk (s1 i) A) (brk (s2 i) A) (brk (s0 i) A) := by
        have := (h.t i).map (F := LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A) (K := 2 * opN A) (fun X => (brk_le' X A).trans_eq (by ring)) (by positivity)
        exact this.mono hδ (by ring_nf; rfl) le_rfl
      refine T3.app (F1 := T1.comp (adL _ n)) (F2 := T2.comp (adL _ n)) (F0 := T0.comp (adL _ n)) (fun B => Al o (Y ∪ X i) l B) (fun B hB => ?_) (by positivity) (by positivity) bt
        (brk_Al (h.a1 i) hA) (brk_Al (h.a2 i) hA) (brk_Al (h.a0 i) hA) (fun _ _ => Al.sub) fun _ _ => Al.add
      simp only [LinearMap.comp_apply, adL_ap]
      refine (ih _ _ _ hB).mono (by positivity) ?_ le_rfl
      have b2 := pow_le_pow_right₀ hρ cd
      have b3 := pdT_mono (k := k) (c := c) hσ hρ cd n
      have := opN_nonneg B
      have := pdT_nn (k := k) (c := c) hσ hρ (Y ∪ X i).card n
      calc _ = C * ρ^(Y ∪ X i).card * pdT k c σ ρ (Y ∪ X i).card n * opN B := by ring
        _ ≤ _ := by gcongr
    refine (T3.sum N one).mono (by positivity) ?_ (by push_cast; linarith)
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (N.card : ℝ) ≤ c * Y.card := by exact_mod_cast hN
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
    rw [pdT_succ, pow_add]; ring
/-- the tail as a linear map -/
def tlL (m : ℕ) (S0 : Matrix (S → Loc) (S → Loc) ℂ) : Matrix (S → Loc) (S → Loc) ℂ →ₗ[ℂ] Matrix (S → Loc) (S → Loc) ℂ :=
  (LinearMap.mulRight ℂ (E S0)).comp (LinearMap.mulLeft ℂ (E (-S0))) - ∑ j ∈ Finset.range m, (((-1)^j * (j ! : ℝ)⁻¹ : ℝ) : ℂ) • adL S0 j
lemma tlL_ap (m : ℕ) (S0 A : Matrix (S → Loc) (S → Loc) ℂ) : tlL m S0 A = tl m S0 A := by
  unfold tlL tl psum; rw [LinearMap.sub_apply, LinearMap.sum_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, adL_ap]
include ho in
/-- **conjugation of local operators**: the terms of order at least `m` -/
theorem dr_type (h : Lt o s1 s2 s0 X k c σ δ) (t : Ty o T1 T2 T0 C ρ δ) (hC : 0 ≤ C) (hρ : 1 ≤ ρ) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (sm : 16 * σ * c * k * ρ^k ≤ η) (hη : η ≤ 1/2) (m : ℕ) :
    Ty o (T1.comp (tlL m (∑ i, s1 i))) (T2.comp (tlL m (∑ i, s2 i))) (T0.comp (tlL m (∑ i, s0 i))) (2 * η^m * C) (2 * ρ) δ := by
  intro Y l A hA
  have r0 : 0 ≤ ρ := by linarith
  have a0 := opN_nonneg A
  have q0 : 0 ≤ 4 * σ * c * k * ρ^k := by positivity
  have e0 : 0 ≤ η := le_trans (by linarith) sm
  let w : ℕ → ℂ := fun i => (((-1)^i * (i ! : ℝ)⁻¹ : ℝ) : ℂ)
  have lim : ∀ (T : Matrix (S → Loc) (S → Loc) ℂ →ₗ[ℂ] Matrix (S → Loc) (S → Loc) ℂ) (S0 : Matrix (S → Loc) (S → Loc) ℂ),
      Tendsto (fun N => ∑ i ∈ Finset.range N, w (m+i) • T (adn S0 (m+i) A)) atTop (𝓝 ((T.comp (tlL m S0)) A)) := fun T S0 => by
    have a : Tendsto (fun N => psum S0 A (m + N) - psum S0 A m) atTop (𝓝 (dr S0 A - psum S0 A m)) :=
      ((ser S0 A).comp (tendsto_add_atTop_nat m |>.congr fun N => add_comm N m)).sub_const _
    rw [LinearMap.comp_apply, tlL_ap]
    refine (((LinearMap.continuous_of_finiteDimensional T).tendsto _).comp a).congr fun N => ?_
    show T (psum S0 A (m + N) - psum S0 A m) = _
    rw [show psum S0 A (m + N) = psum S0 A m + ∑ i ∈ Finset.range N, w (m+i) • adn S0 (m+i) A from Finset.sum_range_add _ m N, add_sub_cancel_left, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have cn : ∀ i : ℕ, ‖w i‖ = (i ! : ℝ)⁻¹ := fun i => by
    show ‖(((-1)^i * (i ! : ℝ)⁻¹ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (by positivity)]
  have w2 : ∀ i : ℕ, ((i:ℝ) + 1)^2 ≤ 4^i := fun i => by
    have := Nat.lt_two_pow_self (n := i); have : i + 1 ≤ 2^i := this
    have : (i:ℝ) + 1 ≤ 2^i := by exact_mod_cast this
    calc _ ≤ ((2:ℝ)^i)^2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have term : ∀ i : ℕ, T3 ((C * (2*ρ)^Y.card * opN A) * η^i) δ (w i • T1 (adn (∑ i, s1 i) i A)) (w i • T2 (adn (∑ i, s2 i) i A)) (w i • T0 (adn (∑ i, s0 i) i A)) := fun i => by
    have b := (((adn_bd ho h t hC hρ hσ hδ i Y l A hA).absorb (by linarith [Nat.cast_nonneg (α := ℝ) i]) hδ).smul (w i))
    refine b.mono hδ ?_ le_rfl
    rw [cn]
    have p := pdT_le (c := c) hσ hρ h.k1 Y.card i
    have p2 : ((i:ℝ)+1)^2 * (4 * σ * c * k * ρ^k)^i ≤ η^i := (mul_le_mul_of_nonneg_right (w2 i) (by positivity)).trans (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) i)
    calc _ = (C * ρ^Y.card * opN A) * ((i:ℝ)+1)^2 * ((i ! : ℝ)⁻¹ * pdT k c σ ρ Y.card i) := by ring
      _ ≤ (C * ρ^Y.card * opN A) * ((i:ℝ)+1)^2 * (2^Y.card * (4 * σ * c * k * ρ^k)^i) := mul_le_mul_of_nonneg_left p (by positivity)
      _ = (C * (2*ρ)^Y.card * opN A) * (((i:ℝ)+1)^2 * (4 * σ * c * k * ρ^k)^i) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p2 (by positivity)
  refine T3.lim (lim T1 _) (lim T2 _) (lim T0 _) hδ fun N => (T3.sum (Finset.range N) fun i _ => term (m+i)).mono hδ ?_ le_rfl
  have geo : ∑ i ∈ Finset.range N, η^i ≤ 2 := by
    calc _ ≤ ∑ i ∈ Finset.range N, (1/2:ℝ)^i := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ e0 hη i
      _ ≤ 2 := by have := (summable_geometric_two).sum_le_tsum (Finset.range N) (fun _ _ => by positivity); rwa [tsum_geometric_two] at this
  rw [show ∑ i ∈ Finset.range N, C * (2*ρ)^Y.card * opN A * η^(m+i) = (C * (2*ρ)^Y.card * opN A * η^m) * ∑ i ∈ Finset.range N, η^i by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring]
  exact (mul_le_mul_of_nonneg_left geo (by positivity)).trans_eq (by ring)
omit [Fintype S] in
lemma T3.id' {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hδ : 0 ≤ δ) : T3 (opN A) δ A A A := T3.const A le_rfl hδ
lemma Ty_id (hδ : 0 ≤ δ) : Ty o LinearMap.id LinearMap.id LinearMap.id 1 1 δ := fun Y l A _ => T3.const _ (by simp) hδ
end typ
end FH.HX.U
#print axioms FH.HX.U.dr_type
