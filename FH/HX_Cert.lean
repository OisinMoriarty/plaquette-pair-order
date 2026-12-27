/-
FH.HX_Cert: a kernel-checkable certificate that an integer polynomial in two variables is nonnegative on `(-1,1] × [-1,1]`.
On each box of a binary tree the polynomial is written in Bernstein form (`g = (a+bx)/(1024(1+x))`, `x ≥ 0`); all coefficients are
packed into one integer and their signs are read off from its digits.  No `native_decide`.
-/
import FH.HX_I7

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX

inductive Tr | o | x (l r : Tr) | y (l r : Tr)
/-- `∑ c_k x1^k x0^(n-k)` -/
def hm (x0 : ℕ) (x1 : ℤ) (l : List ℤ) : ℤ := List.rec 0 (fun c l r => c * ((x0 ^ l.length : ℕ) : ℤ) + x1 * r) l
def hm2 (y0 : ℕ) (y1 : ℤ) (x0 : ℕ) (x1 : ℤ) (P : List (List ℤ)) : ℤ :=
  List.rec 0 (fun c l r => hm y0 y1 c * ((x0 ^ l.length : ℕ) : ℤ) + x1 * r) P
def dg (B h k : ℕ) : ℕ → Bool := Nat.rec (fun _ => true) (fun _ ih v => Nat.ble (v % B) h && ih (v / B)) k
def BB : ℕ := 2^400
def CC : ℕ := BB^12
/-- test on one box -/
def lf (P : List (List ℤ)) (m i wu j wv : ℕ) : Bool :=
  match hm2 (1024 * (1 + CC)) ((1024 - 2 * j : ℤ) + (1024 - 2 * j - 2 * wv : ℤ) * CC) (1024 * (1 + BB)) ((1024 - 2 * i : ℤ) + (1024 - 2 * i - 2 * wu : ℤ) * BB) P with
  | Int.ofNat v => dg BB (2^399) (12 * m) v
  | Int.negSucc _ => false
def ck (P : List (List ℤ)) (m : ℕ) (t : Tr) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Tr.rec (fun i wu j wv => lf P m i wu j wv) (fun _ _ a b i wu j wv => a i (wu/2) j wv && b (i + wu/2) (wu - wu/2) j wv)
    (fun _ _ a b i wu j wv => a i wu j (wv/2) && b i wu (j + wv/2) (wv - wv/2)) t
/-- the polynomial -/
def ph (l : List ℤ) (z : ℝ) : ℝ := List.rec 0 (fun c _ r => (c:ℝ) + z * r) l
def pe (P : List (List ℤ)) (g z : ℝ) : ℝ := List.rec 0 (fun c _ r => ph c z + g * r) P
/-- norm bounds -/
def tl (l : List ℤ) : ℕ := List.rec 0 (fun c l r => c.natAbs * 2048 ^ l.length + 2048 * r) l
def tl2 (P : List (List ℤ)) : ℕ := List.rec 0 (fun c l r => tl c * 2048 ^ l.length + 2048 * r) P

def SQ {R : Type*} [CommRing R] (M : ℕ) (q : ℕ → ℕ → ℤ) (x y : R) : R := ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range M, (q i j : R) * x^i * y^j
def Rp (M n m : ℕ) (F : ℝ → ℝ → ℝ) (v : ℤ) (T : ℕ) : Prop := ∃ q : ℕ → ℕ → ℤ, (∀ i j, n ≤ i ∨ m ≤ j → q i j = 0) ∧ (∀ x y, F x y = SQ M q x y) ∧
  v = SQ M q (BB:ℤ) (CC:ℤ) ∧ ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range M, (q i j).natAbs ≤ T
variable {M : ℕ}
lemma SQ_mx {R : Type*} [CommRing R] (q : ℕ → ℕ → ℤ) (h : ∀ j, q 11 j = 0) (a b : ℤ) (x y : R) :
    SQ M (fun i j => a * q i j + b * (if i = 0 then 0 else q (i-1) j)) x y = SQ M q x y * (a + b * x) := by
  have e : SQ M (fun i j => a * q i j + b * (if i = 0 then 0 else q (i-1) j)) x y = a * SQ M q x y + b * ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range M, ((if i = 0 then 0 else q (i-1) j : ℤ) : R) * x^i * y^j := by
    unfold SQ; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  have e2 : ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range M, ((if i = 0 then 0 else q (i-1) j : ℤ) : R) * x^i * y^j = x * SQ M q x y := by
    unfold SQ; rw [Finset.sum_range_succ' _ 11, Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range M, (q i j : R) * x^i * y^j) 11]
    simp only [h]; simp only [Nat.succ_ne_zero, if_false, if_true, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]; ring
  rw [e, e2]; ring
lemma SQ_my {R : Type*} [CommRing R] (q : ℕ → ℕ → ℤ) (N : ℕ) (hN : M = N + 1) (h : ∀ i, q i N = 0) (a b : ℤ) (x y : R) :
    SQ M (fun i j => a * q i j + b * (if j = 0 then 0 else q i (j-1))) x y = SQ M q x y * (a + b * y) := by
  subst hN
  have e : SQ (N+1) (fun i j => a * q i j + b * (if j = 0 then 0 else q i (j-1))) x y = a * SQ (N+1) q x y + b * ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range (N+1), ((if j = 0 then 0 else q i (j-1) : ℤ) : R) * x^i * y^j := by
    unfold SQ; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  have e2 : ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range (N+1), ((if j = 0 then 0 else q i (j-1) : ℤ) : R) * x^i * y^j = y * SQ (N+1) q x y := by
    unfold SQ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ' _ N, Finset.sum_range_succ (fun j => (q i j : R) * x^i * y^j) N]
    simp only [h]; simp only [Nat.succ_ne_zero, if_false, if_true, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]; ring
  rw [e, e2]; ring
lemma Rp.mx {n m F v T} (h : Rp M n m F v T) (hn : n ≤ 11) (a b : ℤ) (hab : a.natAbs + b.natAbs ≤ 2048) : Rp M (n+1) m (fun x y => F x y * (a + b * x)) (v * (a + b * BB)) (T * 2048) := by
  obtain ⟨q, h0, hF, hv, hT⟩ := h
  refine ⟨fun i j => a * q i j + b * (if i = 0 then 0 else q (i-1) j), fun i j hij => ?_, fun x y => ?_, ?_, ?_⟩
  · have a1 : q i j = 0 := h0 i j (by omega)
    have a2 : (if i = 0 then 0 else q (i-1) j) = 0 := by split_ifs; · rfl
                                                         · exact h0 _ _ (by omega)
    show a * q i j + b * (if i = 0 then 0 else q (i-1) j) = 0
    rw [a1, a2]; ring
  · rw [SQ_mx q (fun j => h0 _ _ (by omega)), ← hF]
  · rw [SQ_mx q (fun j => h0 _ _ (by omega)), hv]; push_cast; rfl
  · have e : ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range M, (if i = 0 then 0 else q (i-1) j).natAbs ≤ T := by
      rw [Finset.sum_range_succ' _ 11]; simp only [Nat.succ_ne_zero, if_false, if_true, Int.natAbs_zero, Finset.sum_const_zero, add_zero, Nat.add_sub_cancel]
      refine le_trans ?_ hT; rw [Finset.sum_range_succ _ 11]; exact Nat.le_add_right _ _
    calc _ ≤ ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range M, (a.natAbs * (q i j).natAbs + b.natAbs * (if i = 0 then 0 else q (i-1) j).natAbs) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul, Int.natAbs_mul])
      _ = a.natAbs * ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range M, (q i j).natAbs + b.natAbs * ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range M, (if i = 0 then 0 else q (i-1) j).natAbs := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ a.natAbs * T + b.natAbs * T := add_le_add (Nat.mul_le_mul_left _ hT) (Nat.mul_le_mul_left _ e)
      _ ≤ _ := by rw [← add_mul, mul_comm T]; exact Nat.mul_le_mul_right _ hab
lemma Rp.my {n m F v T} (h : Rp M n m F v T) (hn : m + 1 ≤ M) (a b : ℤ) (hab : a.natAbs + b.natAbs ≤ 2048) : Rp M n (m+1) (fun x y => F x y * (a + b * y)) (v * (a + b * CC)) (T * 2048) := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  obtain ⟨q, h0, hF, hv, hT⟩ := h
  refine ⟨fun i j => a * q i j + b * (if j = 0 then 0 else q i (j-1)), fun i j hij => ?_, fun x y => ?_, ?_, ?_⟩
  · have a1 : q i j = 0 := h0 i j (by omega)
    have a2 : (if j = 0 then 0 else q i (j-1)) = 0 := by split_ifs; · rfl
                                                         · exact h0 _ _ (by omega)
    show a * q i j + b * (if j = 0 then 0 else q i (j-1)) = 0
    rw [a1, a2]; ring
  · rw [SQ_my q N rfl (fun j => h0 _ _ (by omega)), ← hF]
  · rw [SQ_my q N rfl (fun j => h0 _ _ (by omega)), hv]; push_cast; rfl
  · have e : ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range (N+1), (if j = 0 then 0 else q i (j-1)).natAbs ≤ T := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hT
      rw [Finset.sum_range_succ' _ N]; simp only [Nat.succ_ne_zero, if_false, if_true, Int.natAbs_zero, add_zero, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ _ N]; exact Nat.le_add_right _ _
    calc _ ≤ ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range (N+1), (a.natAbs * (q i j).natAbs + b.natAbs * (if j = 0 then 0 else q i (j-1)).natAbs) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul, Int.natAbs_mul])
      _ = a.natAbs * ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range (N+1), (q i j).natAbs + b.natAbs * ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range (N+1), (if j = 0 then 0 else q i (j-1)).natAbs := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ a.natAbs * T + b.natAbs * T := add_le_add (Nat.mul_le_mul_left _ hT) (Nat.mul_le_mul_left _ e)
      _ ≤ _ := by rw [← add_mul, mul_comm T]; exact Nat.mul_le_mul_right _ hab
lemma Rp.add {n m F v T F' v' T'} (h : Rp M n m F v T) (h' : Rp M n m F' v' T') : Rp M n m (fun x y => F x y + F' x y) (v + v') (T + T') := by
  obtain ⟨q, h0, hF, hv, hT⟩ := h; obtain ⟨q', h0', hF', hv', hT'⟩ := h'
  have s : ∀ {R : Type} [CommRing R] (x y : R), SQ M (fun i j => q i j + q' i j) x y = SQ M q x y + SQ M q' x y := fun x y => by
    unfold SQ; simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
  refine ⟨fun i j => q i j + q' i j, fun i j hij => by show q i j + q' i j = 0; rw [h0 i j hij, h0' i j hij]; rfl, fun x y => by rw [s, ← hF, ← hF'], by rw [s, hv, hv'], ?_⟩
  refine le_trans ?_ (add_le_add hT hT'); simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Int.natAbs_add_le _ _
lemma Rp.mono {n m F v T n' m'} (h : Rp M n m F v T) (h1 : n ≤ n') (h2 : m ≤ m') : Rp M n' m' F v T := by
  obtain ⟨q, h0, r⟩ := h; exact ⟨q, fun i j hij => h0 i j (by omega), r⟩
lemma Rp.zero {n m} : Rp M n m (fun _ _ => 0) 0 0 := ⟨fun _ _ => 0, fun _ _ _ => rfl, fun x y => by simp [SQ], by simp [SQ], by simp⟩
lemma Rp.const (hM : 1 ≤ M) (c : ℤ) : Rp M 1 1 (fun _ _ => (c:ℝ)) c c.natAbs := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have s : ∀ {R : Type} [CommRing R] (x y : R), SQ (N+1) (fun i j => if i = 0 ∧ j = 0 then c else 0) x y = c := fun x y => by
    unfold SQ; rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp
  refine ⟨fun i j => if i = 0 ∧ j = 0 then c else 0, fun i j hij => if_neg (by omega), fun x y => (s x y).symm, by rw [s]; simp, ?_⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp
  rw [Finset.sum_range_succ']; simp

/-! ## packed value of the Bernstein form -/
def hr (x0 x1 : ℝ) (l : List ℤ) : ℝ := List.rec 0 (fun c l r => (c:ℝ) * x0 ^ l.length + x1 * r) l
def hr2 (y0 y1 x0 x1 : ℝ) (P : List (List ℤ)) : ℝ := List.rec 0 (fun c l r => hr y0 y1 c * x0 ^ l.length + x1 * r) P
lemma Rp.cg {n m F v T F' v' T'} (h : Rp M n m F v T) (h1 : ∀ x y, F' x y = F x y) (h2 : v' = v) (h3 : T' = T) : Rp M n m F' v' T' := by
  have : F' = F := by funext x y; exact h1 x y
  rw [this, h2, h3]; exact h
lemma Rp.py {n m F v T} (h : Rp M n m F v T) (k : ℕ) (hk : m + k ≤ M) : Rp M n (m+k) (fun x y => F x y * (1024 * (1 + y))^k) (v * (((1024 * (1 + CC))^k : ℕ) : ℤ)) (T * 2048^k) := by
  induction k with
  | zero => exact h.cg (fun x y => by simp) (by simp) (by simp)
  | succ k ih => exact ((ih (by omega)).my (by omega) 1024 1024 (by norm_num)).cg (fun x y => by push_cast; ring) (by push_cast; ring) (by ring)
lemma Rp.px {n m F v T} (h : Rp M n m F v T) (k : ℕ) (hk : n + k ≤ 12) : Rp M (n+k) m (fun x y => F x y * (1024 * (1 + x))^k) (v * (((1024 * (1 + BB))^k : ℕ) : ℤ)) (T * 2048^k) := by
  induction k with
  | zero => exact h.cg (fun x y => by simp) (by simp) (by simp)
  | succ k ih => exact ((ih (by omega)).mx (by omega) 1024 1024 (by norm_num)).cg (fun x y => by push_cast; ring) (by push_cast; ring) (by ring)
lemma hm_rp (hM : 1 ≤ M) (a b : ℤ) (hab : a.natAbs + b.natAbs ≤ 2048) (l : List ℤ) : l.length ≤ M →
    Rp M 1 l.length (fun x y => hr (1024 * (1 + y)) (a + b * y) l) (hm (1024 * (1 + CC)) (a + b * CC) l) (tl l) := by
  induction l with
  | nil => intro _; exact Rp.zero
  | cons c l ih =>
    intro hl; rw [List.length_cons] at hl
    have h1 := ((Rp.const hM c).py l.length (by omega)).mono (le_refl 1) (show 1 + l.length ≤ l.length + 1 by omega)
    have h2 := (ih (by omega)).my hl a b hab
    exact (h1.add h2).cg (fun x y => by show (c:ℝ) * _ + _ * hr _ _ l = _; ring) (by show c * _ + _ * hm _ _ l = _; ring) (by show _ + _ * tl l = _; ring)
lemma hm2_rp {m : ℕ} (hM : 1 ≤ M) (hm' : m ≤ M) (a b a' b' : ℤ) (hab : a.natAbs + b.natAbs ≤ 2048) (hab' : a'.natAbs + b'.natAbs ≤ 2048) (P : List (List ℤ)) :
    (∀ r ∈ P, r.length = m) → P.length ≤ 12 →
    Rp M P.length m (fun x y => hr2 (1024 * (1 + y)) (a + b * y) (1024 * (1 + x)) (a' + b' * x) P) (hm2 (1024 * (1 + CC)) (a + b * CC) (1024 * (1 + BB)) (a' + b' * BB) P) (tl2 P) := by
  induction P with
  | nil => intro _ _; exact Rp.zero
  | cons c l ih =>
    intro hr hl; rw [List.length_cons] at hl
    have hc := hr c (List.mem_cons_self ..)
    have h0 := hm_rp hM a b hab c (by omega); rw [hc] at h0
    have h1 := (h0.px l.length (by omega)).mono (show 1 + l.length ≤ l.length + 1 by omega) (le_refl m)
    have h2 := (ih (fun r h => hr r (List.mem_cons_of_mem _ h)) (by omega)).mx (by omega) a' b' hab'
    exact (h1.add h2).cg (fun x y => by show FH.HX.hr _ _ c * _ + _ * hr2 _ _ _ _ l = _; ring) (by show hm _ _ c * _ + _ * hm2 _ _ _ _ l = _; ring) (by show _ + _ * tl2 l = _; ring)

/-! ## digits -/
lemma dg_sound (h : ℕ) (hh : 0 < h) (k : ℕ) : ∀ (v : ℕ) (q : ℕ → ℤ), (v:ℤ) = ∑ r ∈ Finset.range k, q r * ((2*h : ℕ):ℤ)^r → (∀ r < k, (q r).natAbs < h) → dg (2*h) h k v = true → ∀ r < k, 0 ≤ q r := by
  induction k with
  | zero => intro v q _ _ _ r hr; omega
  | succ k ih =>
    intro v q hv hq ht
    have ht' : (Nat.ble (v % (2*h)) h && dg (2*h) h k (v / (2*h))) = true := ht
    rw [Bool.and_eq_true] at ht'
    have t1 := Nat.le_of_ble_eq_true ht'.1
    rw [Finset.sum_range_succ', pow_zero, mul_one] at hv
    have e : ∑ r ∈ Finset.range k, q (r+1) * ((2*h : ℕ):ℤ)^(r+1) = ((2*h : ℕ):ℤ) * ∑ r ∈ Finset.range k, q (r+1) * ((2*h : ℕ):ℤ)^r := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [pow_succ]; ring
    rw [e] at hv
    set W := ∑ r ∈ Finset.range k, q (r+1) * ((2*h : ℕ):ℤ)^r with hW
    have dm : (v:ℤ) = ((2*h:ℕ):ℤ) * ((v / (2*h) : ℕ):ℤ) + ((v % (2*h) : ℕ) : ℤ) := by exact_mod_cast (Nat.div_add_mod v (2*h)).symm
    have q0 := hq 0 (by omega)
    set A := ((v / (2*h) : ℕ):ℤ); set C := v % (2*h)
    have hd : ((2*h:ℕ):ℤ) * (W - A) = (C:ℤ) - q 0 := by linarith
    have hz : W - A = 0 := by
      have b1 : -(h:ℤ) < q 0 ∧ q 0 < h := by omega
      have b2 : (C:ℤ) ≤ h := by exact_mod_cast t1
      have b3 : (0:ℤ) ≤ C := by positivity
      have h0 : (0:ℤ) < h := by exact_mod_cast hh
      push_cast at hd
      have u1 : W - A < 1 := by by_contra hc; have : 1 ≤ W - A := by omega
                                nlinarith
      have u2 : -1 < W - A := by by_contra hc; have : W - A ≤ -1 := by omega
                                 nlinarith
      omega
    have q00 : q 0 = C := by rw [hz, mul_zero] at hd; linarith
    intro r hr
    cases r with
    | zero => rw [q00]; positivity
    | succ r => exact ih (v / (2*h)) (fun r => q (r+1)) (by show A = W; linarith) (fun r hr => hq (r+1) (by omega)) ht'.2 r (by omega)
lemma flat (q : ℕ → ℕ → ℤ) (m : ℕ) : SQ m q (BB:ℤ) (CC:ℤ) = ∑ r ∈ Finset.range (12 * m), q (r % 12) (r / 12) * (BB:ℤ)^r := by
  induction m with
  | zero => simp [SQ]
  | succ m ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ← ih]; unfold SQ
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_range_succ]; congr 1
    have := Finset.mem_range.mp hi
    rw [show (12 * m + i) % 12 = i by omega, show (12 * m + i) / 12 = m by omega]
    unfold CC; push_cast; rw [pow_add, pow_mul]; ring
theorem lf_sound {P : List (List ℤ)} {m : ℕ} (hm : 1 ≤ m) (hP : ∀ r ∈ P, r.length = m) (hl : P.length ≤ 12) (hT : tl2 P < 2^399) {i wu j wv : ℕ} (hi : i + wu ≤ 1024) (hj : j + wv ≤ 1024)
    (h : lf P m i wu j wv = true) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ hr2 (1024 * (1 + y)) ((1024 - 2 * j : ℤ) + (1024 - 2 * j - 2 * wv : ℤ) * y) (1024 * (1 + x)) ((1024 - 2 * i : ℤ) + (1024 - 2 * i - 2 * wu : ℤ) * x) P := by
  obtain ⟨q, h0, hF, hv, hB⟩ := hm2_rp hm le_rfl (1024 - 2 * j : ℤ) (1024 - 2 * j - 2 * wv : ℤ) (1024 - 2 * i : ℤ) (1024 - 2 * i - 2 * wu : ℤ) (by omega) (by omega) P hP hl
  have hF' := hF x y
  refine le_of_le_of_eq ?_ hF'.symm
  have bd : ∀ i ∈ Finset.range 12, ∀ j ∈ Finset.range m, (q i j).natAbs < 2^399 := fun i hi j hj => by
    refine lt_of_le_of_lt (le_trans ?_ hB) hT
    exact (Finset.single_le_sum (f := fun j => (q i j).natAbs) (fun _ _ => Nat.zero_le _) hj).trans (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range m, (q i j).natAbs) (fun _ _ => Nat.zero_le _) hi)
  unfold lf at h
  split at h
  · rename_i v hvv
    rw [hvv, flat] at hv
    have B2 : BB = 2 * 2^399 := by unfold BB; rw [← pow_succ']
    rw [B2] at h hv
    have := dg_sound (2^399) (by positivity) (12*m) v (fun r => q (r % 12) (r / 12)) hv (fun r hr => bd _ (Finset.mem_range.mpr (by omega)) _ (Finset.mem_range.mpr (by omega))) h
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have hi := Finset.mem_range.mp hi; have hj := Finset.mem_range.mp hj
    have := this (12 * j + i) (by omega)
    simp only [show (12 * j + i) % 12 = i by omega, show (12 * j + i) / 12 = j by omega] at this
    have : (0:ℝ) ≤ q i j := by exact_mod_cast this
    positivity
  · exact absurd h (by simp)
lemma hr_ph (y0 y1 z : ℝ) (h : y1 = y0 * z) (l : List ℤ) : y0 * hr y0 y1 l = y0^l.length * ph l z := by
  induction l with
  | nil => show y0 * 0 = _ * 0; simp
  | cons c l ih =>
    show y0 * ((c:ℝ) * y0^l.length + y1 * hr y0 y1 l) = y0^(l.length+1) * ((c:ℝ) + z * ph l z)
    rw [pow_succ]; linear_combination (y0 * hr y0 y1 l) * h + (y0 * z) * ih
lemma hr2_pe (y0 y1 x0 x1 g z : ℝ) (h : y1 = y0 * z) (h' : x1 = x0 * g) {m : ℕ} (P : List (List ℤ)) (hP : ∀ r ∈ P, r.length = m) :
    x0 * y0 * hr2 y0 y1 x0 x1 P = x0^P.length * y0^m * pe P g z := by
  induction P with
  | nil => show x0 * y0 * 0 = _ * 0; simp
  | cons c l ih =>
    show x0 * y0 * (hr y0 y1 c * x0^l.length + x1 * hr2 y0 y1 x0 x1 l) = x0^(l.length+1) * y0^m * (ph c z + g * pe l g z)
    have i1 := ih fun r hr => hP r (List.mem_cons_of_mem _ hr)
    have i2 := hr_ph y0 y1 z h c; rw [hP c (List.mem_cons_self ..)] at i2
    rw [pow_succ]; linear_combination (x0 * x0^l.length) * i2 + x1 * i1 + (x0^l.length * y0^m * pe l g z) * h'
/-- coordinate of a point of a box -/
lemma cor1 {g : ℝ} {i w : ℕ} (hw : 0 < w) (h1 : g ≤ (1024 - 2 * i) / 1024) (h2 : (1024 - 2 * i - 2 * w) / 1024 < g) :
    ∃ x : ℝ, 0 ≤ x ∧ (((1024 - 2 * i : ℤ) : ℝ) + ((1024 - 2 * i - 2 * w : ℤ) : ℝ) * x) = 1024 * (1 + x) * g := by
  rw [le_div_iff₀ (by norm_num)] at h1; rw [div_lt_iff₀ (by norm_num)] at h2
  have p : 0 < g * 1024 - (1024 - 2 * i - 2 * w) := by linarith
  refine ⟨((1024 - 2 * i) - g * 1024) / (g * 1024 - (1024 - 2 * i - 2 * w)), div_nonneg (by linarith) p.le, ?_⟩
  set d := g * 1024 - (1024 - 2 * i - 2 * w) with hd
  have e : ((1024 - 2 * i) - g * 1024) / d * d = (1024 - 2 * i) - g * 1024 := div_mul_cancel₀ _ p.ne'
  push_cast; linear_combination (-1:ℝ) * e + ((1024 - 2 * i) - g * 1024) / d * hd
theorem ck_box {P : List (List ℤ)} {m : ℕ} (hm : 1 ≤ m) (hP : ∀ r ∈ P, r.length = m) (hl : P.length ≤ 12) (hT : tl2 P < 2^399) (t : Tr) :
    ∀ {i wu j wv : ℕ}, i + wu ≤ 1024 → j + wv ≤ 1024 → ck P m t i wu j wv = true → ∀ g z : ℝ, g ≤ (1024 - 2 * i) / 1024 → (1024 - 2 * i - 2 * wu) / 1024 < g →
      z ≤ (1024 - 2 * j) / 1024 → (1024 - 2 * j - 2 * wv) / 1024 < z → 0 ≤ pe P g z := by
  induction t with
  | o =>
    intro i wu j wv hi hj h g z g1 g2 z1 z2
    have w1 : 0 < wu := by by_contra hc; have : wu = 0 := by omega
                           subst this; simp at g2; linarith
    have w2 : 0 < wv := by by_contra hc; have : wv = 0 := by omega
                           subst this; simp at z2; linarith
    obtain ⟨x, x0, ex⟩ := cor1 w1 g1 g2; obtain ⟨y, y0, ey⟩ := cor1 w2 z1 z2
    have := lf_sound hm hP hl hT hi hj h x y x0 y0
    have k := hr2_pe _ _ _ _ g z ey ex P hP
    have p1 : 0 < 1024 * (1 + x) := by positivity
    have p2 : 0 < 1024 * (1 + y) := by positivity
    have : 0 ≤ (1024 * (1 + x))^P.length * (1024 * (1 + y))^m * pe P g z := by rw [← k]; positivity
    exact nonneg_of_mul_nonneg_right this (by positivity)
  | x l r il ir =>
    intro i wu j wv hi hj h g z g1 g2 z1 z2
    have h' : (ck P m l i (wu/2) j wv && ck P m r (i + wu/2) (wu - wu/2) j wv) = true := h
    rw [Bool.and_eq_true] at h'
    have w1 : i + wu/2 + (wu - wu/2) = i + wu := by omega
    have w2 : (i:ℝ) + (wu/2 : ℕ) + (wu - wu/2 : ℕ) = i + wu := by exact_mod_cast w1
    rcases le_or_gt g ((1024 - 2 * (i + wu/2 : ℕ)) / 1024) with hg | hg
    · refine ir (by omega) hj h'.2 g z hg ?_ z1 z2
      refine lt_of_eq_of_lt ?_ g2; push_cast; congr 1; linarith
    · refine il (by omega) hj h'.1 g z g1 ?_ z1 z2
      refine lt_of_eq_of_lt ?_ hg; push_cast; congr 1; ring
  | y l r il ir =>
    intro i wu j wv hi hj h g z g1 g2 z1 z2
    have h' : (ck P m l i wu j (wv/2) && ck P m r i wu (j + wv/2) (wv - wv/2)) = true := h
    rw [Bool.and_eq_true] at h'
    have w1 : j + wv/2 + (wv - wv/2) = j + wv := by omega
    have w2 : (j:ℝ) + (wv/2 : ℕ) + (wv - wv/2 : ℕ) = j + wv := by exact_mod_cast w1
    rcases le_or_gt z ((1024 - 2 * (j + wv/2 : ℕ)) / 1024) with hg | hg
    · refine ir hi (by omega) h'.2 g z g1 g2 hg ?_
      refine lt_of_eq_of_lt ?_ z2; push_cast; congr 1; linarith
    · refine il hi (by omega) h'.1 g z g1 g2 z1 ?_
      refine lt_of_eq_of_lt ?_ hg; push_cast; congr 1; ring
lemma ph_cont (l : List ℤ) : Continuous (ph l) := by
  induction l with
  | nil => exact continuous_const
  | cons c l ih => exact continuous_const.add (continuous_id.mul ih)
lemma pe_cont (P : List (List ℤ)) (g : ℝ) : Continuous (pe P g) := by
  induction P with
  | nil => exact continuous_const
  | cons c l ih => exact (ph_cont c).add (continuous_const.mul ih)
theorem ck_sound {P : List (List ℤ)} {m : ℕ} (hm : 1 ≤ m) (hP : ∀ r ∈ P, r.length = m) (hl : P.length ≤ 12) (hT : tl2 P < 2^399) (t : Tr)
    (h : ck P m t 0 1024 0 1024 = true) {g z : ℝ} (g1 : g ≤ 1) (g2 : -1 < g) (z1 : z ≤ 1) (z2 : -1 ≤ z) : 0 ≤ pe P g z := by
  have key : ∀ z : ℝ, z ≤ 1 → -1 < z → 0 ≤ pe P g z := fun z z1 z2 =>
    ck_box hm hP hl hT t (by norm_num) (by norm_num) h g z (by norm_num; exact g1) (by norm_num; exact g2) (by norm_num; exact z1) (by norm_num; exact z2)
  rcases eq_or_lt_of_le z2 with h2 | h2
  · have : Set.Ioc (-1:ℝ) 1 ⊆ {z | 0 ≤ pe P g z} := fun z hz => key z hz.2 hz.1
    have c : IsClosed {z | 0 ≤ pe P g z} := isClosed_le continuous_const (pe_cont P g)
    have := closure_minimal this c
    rw [closure_Ioc (by norm_num)] at this
    exact this ⟨z2, z1⟩
  · exact key z z1 h2
#print axioms ck_sound
end FH.HX
