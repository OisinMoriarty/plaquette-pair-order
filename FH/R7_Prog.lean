/-
FH.R7_Prog: from the word lemmas to the event lists of Lemma D.3 (l. 3125): before each prescribed action its letter is brought to its site, after it the canonical state is restored. Two versions: without pins (the count
must stay away from `0` and `2M`) and with pins (no condition: the mechanism of Lemma B.12). The cost of the lists in terms of the gaps. No axioms, no `sorry`.
-/
import FH.R7_Std
import FH.R7_Ker
noncomputable section
namespace FH.R7
open FH FH.Fin
variable {R : Finset Site} {D : ℕ}

/-- a prescribed action as a timed unit -/
def tm (q : ℝ × Unit1) : Timed := ⟨q.1, [q.2], false⟩
/-- sizes: `p`, `f` for the first list (`f` if it is also the last), `K` in the interior, `F` for the last -/
def Szt (K F : ℕ) : List FreeEvent → List (Timed × List FreeEvent) → Prop
  | L, [] => L.length ≤ F
  | L, (_, L') :: r => L.length ≤ K ∧ Szt K F L' r
def Sz (p f K F : ℕ) : List FreeEvent → List (Timed × List FreeEvent) → Prop
  | L, [] => L.length ≤ f
  | L, (_, L') :: r => L.length ≤ p ∧ Szt K F L' r
theorem Sz.add {p f K F c : ℕ} {L M : List FreeEvent} (hM : M.length ≤ c) : ∀ {r}, Sz p f K F L r → Sz (c + p) (c + f) K F (M ++ L) r
  | [], h => by simp only [Sz, List.length_append] at *; omega
  | _ :: _, h => by simp only [Sz, List.length_append] at *; exact ⟨by omega, h.2⟩
theorem Sz.toT {p f K F : ℕ} (h1 : p ≤ K) (h2 : f ≤ F) {L : List FreeEvent} : ∀ {r}, Sz p f K F L r → Szt K F L r
  | [], h => by simp only [Sz, Szt] at *; omega
  | _ :: _, h => ⟨h.1.trans h1, h.2⟩
theorem evs_cons (L : List FreeEvent) (b L' r) : evs L ((b, L') :: r) = L ++ evs L' r := by simp [evs]
theorem evs_app (M L : List FreeEvent) (r) : evs (M ++ L) r = M ++ evs L r := by simp [evs]
theorem pins_append (L M : List FreeEvent) : pins (L ++ M) = pins L + pins M := by simp [pins]

/-- the induction over the actions. `C w l`: what is known when the word is `w` and the actions `l` are to come -/
theorem prog (C : Word → List (ℝ × Unit1) → Prop) (B : Word) {Kp Kc f0 pp pf : ℕ}
    (hprep : ∀ w q l, C w (q :: l) → Red R w → ∃ w', Reach R Kp pp w w' ∧ w' q.2.x = q.2.a ∧ ∃ w2, Reach R Kc 0 (Function.update w' q.2.x q.2.a') w2 ∧ Red R w2 ∧ C w2 l)
    (hfin : ∀ w, C w [] → Red R w → Reach R f0 pf w B) : ∀ (as : List (ℝ × Unit1)) (w : Word), C w as → Red R w →
    ∃ L r, r.map Prod.fst = as.map tm ∧ (go L w).bind (goA r) = some B ∧ (∀ e ∈ evs L r, e.ok R) ∧ pins (evs L r) ≤ pp * as.length + pf ∧ Sz Kp f0 (Kc + Kp) (Kc + f0) L r
  | [], w, c, h => by
    obtain ⟨L, a, b, p, g⟩ := hfin w c h
    exact ⟨L, [], rfl, by rw [g]; rfl, by simpa [evs] using a, by simpa [evs] using p, b⟩
  | q :: as, w, c, h => by
    obtain ⟨w1, ⟨L, a1, b1, p1, g1⟩, e, w2, ⟨M, a2, b2, p2, g2⟩, h2, c2⟩ := hprep w q as c h
    obtain ⟨L', r, i1, i2, i3, i4, i5⟩ := prog C B hprep hfin as w2 c2 h2
    refine ⟨L, (tm q, M ++ L') :: r, by simp [i1], ?_, ?_, ?_, b1, (i5.add b2).toT le_rfl le_rfl⟩
    · rw [g1]
      simp only [Option.bind_some, goA, tm, runUnits, Unit1.app, e, if_true, go_append, g2]
      exact i2
    · rw [evs_cons, evs_app]; intro e' he
      rcases List.mem_append.1 he with he | he
      · exact a1 e' he
      · rcases List.mem_append.1 he with he | he
        exacts [a2 e' he, i3 e' he]
    · rw [evs_cons, evs_app, pins_append, pins_append, List.length_cons, Nat.mul_succ]; omega

/-- cleaning after an action -/
theorem after (h : Rect R D) (hM : 6 ≤ R.card) {w : Word} (hn : ns R w ≤ 4) {z : Site} (hz : z ∈ R) (a : Letter) : ∃ w2, Reach R (5 * (12 * D + 3)) 0 (Function.update w z a) w2 ∧ Red R w2 := by
  have := ns_upd (w := w) hz a
  exact clean h 5 _ (by omega) (blank_of (by omega))
theorem count_upd {w : Word} {z : Site} (hz : z ∈ R) (a : Letter) : count R (Function.update w z a) = count R w + (a.n - (w z).n) ∧ parity R (Function.update w z a) = parity R w + (a.par - (w z).par) := by
  have := app_count (u := ⟨z, w z, a⟩) (w := w) (v := Function.update w z a) (R := R) (by simp [Unit1.app]) hz
  simpa [Unit1.dn, Unit1.dpar] using this

/-- sums of the actions -/
def sn (as : List (ℝ × Unit1)) : ℤ := (as.map fun q => q.2.dn).sum
def sp (as : List (ℝ × Unit1)) : ZMod 2 := (as.map fun q => q.2.dpar).sum
/-- **without pins** -/
theorem progN (h : Rect R D) (hM : 6 ≤ R.card) {B : Word} (hB : Red R B) (as : List (ℝ × Unit1)) (w : Word) (hw : Red R w) (hx : ∀ q ∈ as, q.2.x ∈ R)
    (hc : ∀ i < as.length, 2 < count R w + sn (as.take i) ∧ count R w + sn (as.take i) + 2 < 2 * R.card) (hn : count R w + sn as = count R B) (hp : parity R w + sp as = parity R B) (ho : ∀ x ∉ R, w x = B x) :
    ∃ L r, r.map Prod.fst = as.map tm ∧ (go L w).bind (goA r) = some B ∧ (∀ e ∈ evs L r, e.ok R) ∧ pins (evs L r) ≤ 0 ∧
      Sz (40 * D + 1) (R.card * (20 * D)) (5 * (12 * D + 3) + (40 * D + 1)) (5 * (12 * D + 3) + R.card * (20 * D)) L r := by
  have := prog (R := R) (fun w l => (∀ q ∈ l, q.2.x ∈ R) ∧ (∀ i < l.length, 2 < count R w + sn (l.take i) ∧ count R w + sn (l.take i) + 2 < 2 * R.card) ∧ count R w + sn l = count R B ∧
      parity R w + sp l = parity R B ∧ ∀ x ∉ R, w x = B x) B (Kp := 40 * D + 1) (Kc := 5 * (12 * D + 3)) (f0 := R.card * (20 * D)) (pp := 0) (pf := 0) ?_ ?_ as w ⟨hx, hc, hn, hp, ho⟩ hw
  · simpa using this
  · rintro w q l ⟨c1, c2, c3, c4, c5⟩ r
    have hz := c1 q List.mem_cons_self
    have c0 := c2 0 (by simp)
    simp only [List.take_zero, sn, List.map_nil, List.sum_nil, add_zero] at c0
    obtain ⟨w', a, e, n⟩ := prep h r c0.1 c0.2 hz q.2.a
    obtain ⟨w2, b, r2⟩ := after h hM n hz q.2.a'
    have i1 := a.inv; have i2 := b.inv; have i3 := count_upd (w := w') hz q.2.a'
    rw [e] at i3
    have k1 : count R w2 = count R w + q.2.dn := by rw [i2.1, i3.1, i1.1]; rfl
    have k2 : parity R w2 = parity R w + q.2.dpar := by rw [i2.2, i3.2, i1.2]; rfl
    refine ⟨w', a, e, w2, b, r2, fun q' h' => c1 q' (List.mem_cons_of_mem _ h'), fun i hi => ?_, ?_, ?_, fun x hx' => ?_⟩
    · have := c2 (i + 1) (by simp only [List.length_cons]; omega)
      rw [List.take_succ_cons] at this
      simp only [sn, List.map_cons, List.sum_cons] at this ⊢
      rw [k1]; constructor <;> linarith [this.1, this.2]
    · rw [k1, ← c3]; simp only [sn, List.map_cons, List.sum_cons]; ring
    · rw [k2, ← c4]; simp only [sp, List.map_cons, List.sum_cons]; ring
    · rw [b.out hx', Function.update_of_ne (by rintro rfl; exact hx' hz), a.out hx']; exact c5 x hx'
  · rintro w ⟨-, -, c3, c4, c5⟩ r
    exact fin h r hB (by simpa [sn] using c3) (by simpa [sp] using c4) c5
/-- **with pins** -/
theorem progP (h : Rect R D) (hM : 6 ≤ R.card) {B : Word} (hB : Red R B) (as : List (ℝ × Unit1)) (w : Word) (hw : Red R w) (hx : ∀ q ∈ as, q.2.x ∈ R)
    (hp : parity R w + sp as = parity R B) (ho : ∀ x ∉ R, w x = B x) :
    ∃ L r, r.map Prod.fst = as.map tm ∧ (go L w).bind (goA r) = some B ∧ (∀ e ∈ evs L r, e.ok R) ∧ pins (evs L r) ≤ 4 * as.length + 4 * R.card ∧
      Sz (40 * D + 5) (R.card * (20 * D) + 4 * R.card) (5 * (12 * D + 3) + (40 * D + 5)) (5 * (12 * D + 3) + (R.card * (20 * D) + 4 * R.card)) L r := by
  refine prog (R := R) (fun w l => (∀ q ∈ l, q.2.x ∈ R) ∧ parity R w + sp l = parity R B ∧ ∀ x ∉ R, w x = B x) B ?_ ?_ as w ⟨hx, hp, ho⟩ hw
  · rintro w q l ⟨c1, c4, c5⟩ r
    have hz := c1 q List.mem_cons_self
    obtain ⟨w', a, e, n⟩ := prepP h r hM hz q.2.a
    obtain ⟨w2, b, r2⟩ := after h hM n hz q.2.a'
    have i2 := b.inv; have i3 := count_upd (w := w') hz q.2.a'
    rw [e] at i3
    have k2 : parity R w2 = parity R w + q.2.dpar := by rw [i2.2, i3.2, a.par]; rfl
    refine ⟨w', a, e, w2, b, r2, fun q' h' => c1 q' (List.mem_cons_of_mem _ h'), ?_, fun x hx' => ?_⟩
    · rw [k2, ← c4]; simp only [sp, List.map_cons, List.sum_cons]; ring
    · rw [b.out hx', Function.update_of_ne (by rintro rfl; exact hx' hz), a.out hx']; exact c5 x hx'
  · rintro w ⟨-, c4, c5⟩ r
    exact finP h r hB (by simpa [sp] using c4) c5

/-- `m` pins that raise (or lower) the count by one each -/
theorem addP (h : Rect R D) (hM : 6 ≤ R.card) (up : Bool) : ∀ (m : ℕ) (w : Word), Red R w → (∀ i ≤ m, 2 < count R w + (if up then (i : ℤ) else -i) ∧ count R w + (if up then (i : ℤ) else -i) + 2 < 2 * R.card) →
    ∃ w', Reach R (m * (5 * (12 * D + 3) + (40 * D + 2))) m w w' ∧ Red R w' ∧ count R w' = count R w + (if up then (m : ℤ) else -m) ∧ parity R w' = parity R w
  | 0, w, r, _ => ⟨w, (Reach.refl w).mono (by omega) le_rfl, r, by simp, rfl⟩
  | m + 1, w, r, hc => by
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < R.card)
    have c0 := hc 0 (by omega)
    simp only [Nat.cast_zero, neg_zero, ite_self, add_zero] at c0
    obtain ⟨w1, a, e, n⟩ := prep h r c0.1 c0.2 hz (if up then .e else .c)
    set a' : Letter := if up then .c else .e
    have pm : pinMove (w1 z) a' = true := by rw [e]; cases up <;> rfl
    have p1 := pn hz pm
    obtain ⟨w2, b, r2⟩ := after h hM n hz a'
    have i1 := a.inv; have i2 := b.inv; have i3 := count_upd (w := w1) hz a'
    have k1 : count R w2 = count R w + (if up then 1 else -1) := by rw [i2.1, i3.1, i1.1, e]; cases up <;> simp [a', Letter.n]
    have k2 : parity R w2 = parity R w := by rw [i2.2, i3.2, i1.2, e]; cases up <;> simp [a', Letter.par]
    obtain ⟨w', c, r', d1, d2⟩ := addP h hM up m w2 r2 fun i hi => by
      have := hc (i + 1) (by omega)
      rw [k1]; cases up <;> simp only [if_true, Bool.false_eq_true, if_false] at this ⊢ <;> push_cast at this <;> constructor <;> linarith [this.1, this.2]
    refine ⟨w', (((a.trans p1).trans b).trans c).mono ?_ (by omega), r', ?_, by rw [d2, k2]⟩
    · have := Nat.succ_mul m (5 * (12 * D + 3) + (40 * D + 2)); simp only [Nat.succ_eq_add_one] at this; omega
    · rw [d1, k1]; cases up <;> simp <;> ring

/-! ## Cost -/
/-- sum over the successive differences of `a, l` -/
def gsum (f : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, t :: l => f (t - a) + gsum f t l
def lst : ℝ → List ℝ → ℝ
  | a, [] => a
  | _, t :: l => lst t l
theorem lam1_nn (x : ℝ) : 0 ≤ lam1 x := le_max_left _ _
theorem cst_t {T U : ℝ} (hU : 0 ≤ U) {K F : ℕ} : ∀ (r : List (Timed × List FreeEvent)) (a : ℝ) (L : List FreeEvent), Szt K F L r →
    cst T U a L r ≤ K * gsum (fun g => U + lam1 g) a (r.map fun q => q.1.t) + F * (U + lam1 (T - lst a (r.map fun q => q.1.t)))
  | [], a, L, h => by
    simp only [cst, List.map_nil, gsum, lst, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (add_nonneg hU (lam1_nn _))
  | (b, L') :: r, a, L, h => by
    have i := cst_t (T := T) hU r b.t L' h.2
    simp only [cst, List.map_cons, gsum, lst]
    have : (L.length : ℝ) * (U + lam1 (b.t - a)) ≤ K * (U + lam1 (b.t - a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) (add_nonneg hU (lam1_nn _))
    rw [mul_add]; linarith
def gsm (f : ℝ → ℝ) : List ℝ → ℝ | [] => 0 | t :: l => gsum f t l
def fst' (T : ℝ) : List ℝ → ℝ | [] => T | t :: _ => t
/-- first and last list at most `F`, the others at most `K` -/
theorem cst_le {T U : ℝ} (hU : 0 ≤ U) {p f K F : ℕ} (hp : p ≤ F) (hf : f ≤ F) (a : ℝ) (L : List FreeEvent) : ∀ (r : List (Timed × List FreeEvent)), Sz p f K F L r →
    cst T U a L r ≤ F * (U + lam1 (fst' T (r.map fun q => q.1.t) - a)) + K * gsm (fun g => U + lam1 g) (r.map fun q => q.1.t) +
      F * (U + lam1 (T - lst a (r.map fun q => q.1.t)))
  | [], h => by
    simp only [cst, List.map_nil, lst, fst', gsm, mul_zero, add_zero]
    have x0 := add_nonneg hU (lam1_nn (T - a))
    have := mul_le_mul_of_nonneg_right (show (L.length : ℝ) ≤ F by exact_mod_cast h.trans hf) x0
    have := mul_nonneg (Nat.cast_nonneg F : (0 : ℝ) ≤ F) x0
    linarith
  | (b, L') :: r, h => by
    have i := cst_t hU (T := T) r b.t L' h.2
    simp only [cst, List.map_cons, lst, fst', gsm]
    have := mul_le_mul_of_nonneg_right (show (L.length : ℝ) ≤ F by exact_mod_cast h.1.trans hp) (add_nonneg hU (lam1_nn (b.t - a)))
    linarith
theorem Szt.all {K F N : ℕ} (h1 : K ≤ N) (h2 : F ≤ N) : ∀ {r : List (Timed × List FreeEvent)} {L : List FreeEvent}, Szt K F L r → ∀ M ∈ L :: r.map Prod.snd, M.length ≤ N
  | [], L, h, M, hM => by simp at hM; subst hM; exact le_trans h h2
  | (b, L') :: r, L, h, M, hM => by
    rcases List.mem_cons.1 hM with rfl | hM
    · exact h.1.trans h1
    · exact Szt.all h1 h2 h.2 M (by simpa using hM)
theorem Szt.len {K F : ℕ} : ∀ {r : List (Timed × List FreeEvent)} {L : List FreeEvent}, Szt K F L r → (evs L r).length ≤ K * r.length + F
  | [], L, h => by simpa [evs] using h
  | (b, L') :: r, L, h => by
    have := Szt.len h.2
    rw [evs_cons, List.length_append, List.length_cons, Nat.mul_succ]; have := h.1; omega
end FH.R7
