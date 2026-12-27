/-
FH.SH_G1: **means of a cube field over dyadic faces** (Theorem D.17, *Grid*). A field `g` on the faces of the `8^e` cubes of level `e`; `me g m κ f j k`: for a box `κ` with `m` more levels, the mean of `g` over the part of face `f`
in the tile `(f, j, k)` (constant below level `e`). Additive, compatible with the halving (`me_emb`), opposite on the two sides of an internal face (`me_nb`), balanced in every box (`me_bal`). No axioms, no `sorry`.
-/
import FH.SH_Child
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
abbrev K3 := ℕ × ℕ × ℕ
/-- the sub-box at the quarter `b` of face `f` -/
def cc (κ : K3) (f : Face) (b : ℕ × ℕ) : K3 := match f with
  | .x1lo => (2 * κ.1, 2 * κ.2.1 + b.1, 2 * κ.2.2 + b.2) | .x1hi => (2 * κ.1 + 1, 2 * κ.2.1 + b.1, 2 * κ.2.2 + b.2)
  | .x2lo => (2 * κ.1 + b.1, 2 * κ.2.1, 2 * κ.2.2 + b.2) | .x2hi => (2 * κ.1 + b.1, 2 * κ.2.1 + 1, 2 * κ.2.2 + b.2)
  | .tlo => (2 * κ.1 + b.1, 2 * κ.2.1 + b.2, 2 * κ.2.2) | .thi => (2 * κ.1 + b.1, 2 * κ.2.1 + b.2, 2 * κ.2.2 + 1)
/-- the child `v` -/
def ck (κ : K3) (v : V8) : K3 := (2 * κ.1 + v.1, 2 * κ.2.1 + v.2.1, 2 * κ.2.2 + v.2.2)
def me (g : K3 → Face → ℝ) : ℕ → K3 → Face → ℕ → ℕ × ℕ → ℝ
  | 0, κ, f, _, _ => g κ f
  | m + 1, κ, f, 0, k => (∑ c, me g m (cc κ f (kid k c)) f 0 (0, 0)) / 4
  | m + 1, κ, f, j + 1, k => me g m (cc κ f (k.1 / 2 ^ j, k.2 / 2 ^ j)) f j (k.1 % 2 ^ j, k.2 % 2 ^ j)
variable {g : K3 → Face → ℝ}
theorem kid_dm (k : ℕ × ℕ) (c : Fin 4) (j : ℕ) : ((kid k c).1 / 2 ^ (j + 1) = k.1 / 2 ^ j ∧ (kid k c).2 / 2 ^ (j + 1) = k.2 / 2 ^ j) ∧ ((kid k c).1 % 2 ^ (j + 1), (kid k c).2 % 2 ^ (j + 1)) = kid (k.1 % 2 ^ j, k.2 % 2 ^ j) c := by
  have key : ∀ a r : ℕ, r < 2 → (2 * a + r) / 2 ^ (j + 1) = a / 2 ^ j ∧ (2 * a + r) % 2 ^ (j + 1) = 2 * (a % 2 ^ j) + r := fun a r hr => by
    have h2 : (2 * a + r) / 2 = a := by omega
    have h3 : (2 * a + r) % 2 = r := by omega
    constructor
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, h2]
    · rw [pow_succ', Nat.mod_mul, h2, h3]; ring
  have := c.2
  obtain ⟨a1, a2⟩ := key k.1 (c.val / 2) (by omega); obtain ⟨b1, b2⟩ := key k.2 (c.val % 2) (by omega)
  exact ⟨⟨a1, b1⟩, by unfold kid; rw [a2, b2]⟩
theorem me_add : ∀ m κ f j (k : ℕ × ℕ), me g m κ f j k = (∑ c, me g m κ f (j + 1) (kid k c)) / 4
  | 0, κ, f, j, k => by simp [me]
  | m + 1, κ, f, 0, k => by simp [me, Nat.mod_one]
  | m + 1, κ, f, j + 1, k => by
    simp only [me]
    rw [me_add m]
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := kid_dm k c j
    rw [h1, h2, ← h3]
theorem me_bd {B : ℝ} (h : ∀ κ f, |g κ f| ≤ B) : ∀ m κ f j k, |me g m κ f j k| ≤ B
  | 0, κ, f, _, _ => h κ f
  | m + 1, κ, f, 0, k => by
    simp only [me]; rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), div_le_iff₀ (by norm_num)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => me_bd h m _ f 0 (0, 0)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith
  | m + 1, κ, f, j + 1, k => me_bd h m _ f j _
theorem dm {a b j : ℕ} (h : b < 2 ^ j) : (2 ^ j * a + b) / 2 ^ j = a ∧ (2 ^ j * a + b) % 2 ^ j = b := by
  constructor
  · rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]
/-- compatible with the halving -/
theorem me_emb (m : ℕ) (κ : K3) {v : V8} {T : Tile} (hf : tch v T.f) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    me g (m + 1) κ T.f (emb v T).j ((emb v T).k1, (emb v T).k2) = me g m (ck κ v) T.f T.j (T.k1, T.k2) := by
  obtain ⟨tf, j, a, b⟩ := T
  simp only at hf h1 h2
  cases tf <;> simp only [tch] at hf <;> simp only [emb, me, (dm h1).1, (dm h1).2, (dm h2).1, (dm h2).2, cc, ck, hf, Fin.val_zero, Fin.val_one, add_zero]
/-- the two sides of an internal face -/
structure NbF (g : K3 → Face → ℝ) (e : ℕ) : Prop where
  n1 : ∀ k : K3, k.1 + 1 < 2 ^ e → g k .x1hi = -g (k.1 + 1, k.2.1, k.2.2) .x1lo
  n2 : ∀ k : K3, k.2.1 + 1 < 2 ^ e → g k .x2hi = -g (k.1, k.2.1 + 1, k.2.2) .x2lo
  n3 : ∀ k : K3, k.2.2 + 1 < 2 ^ e → g k .thi = -g (k.1, k.2.1, k.2.2 + 1) .tlo
theorem me_n1 {e : ℕ} (h : NbF g e) : ∀ m i (k : K3) j q, i + m = e → k.1 + 1 < 2 ^ i → me g m k .x1hi j q = -me g m (k.1 + 1, k.2.1, k.2.2) .x1lo j q
  | 0, i, k, j, q, hi, hk => h.n1 k (by rw [← hi]; exact hk)
  | m + 1, i, k, 0, q, hi, hk => by
    simp only [me]; rw [← neg_div, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    exact me_n1 h m (i + 1) (cc k .x1hi (kid q c)) 0 (0, 0) (by omega) (by simp only [cc]; rw [pow_succ]; omega)
  | m + 1, i, k, j + 1, q, hi, hk => by
    simp only [me]
    exact me_n1 h m (i + 1) (cc k .x1hi _) j _ (by omega) (by simp only [cc]; rw [pow_succ]; omega)
theorem me_n2 {e : ℕ} (h : NbF g e) : ∀ m i (k : K3) j q, i + m = e → k.2.1 + 1 < 2 ^ i → me g m k .x2hi j q = -me g m (k.1, k.2.1 + 1, k.2.2) .x2lo j q
  | 0, i, k, j, q, hi, hk => h.n2 k (by rw [← hi]; exact hk)
  | m + 1, i, k, 0, q, hi, hk => by
    simp only [me]; rw [← neg_div, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    exact me_n2 h m (i + 1) (cc k .x2hi (kid q c)) 0 (0, 0) (by omega) (by simp only [cc]; rw [pow_succ]; omega)
  | m + 1, i, k, j + 1, q, hi, hk => by
    simp only [me]
    exact me_n2 h m (i + 1) (cc k .x2hi _) j _ (by omega) (by simp only [cc]; rw [pow_succ]; omega)
theorem me_n3 {e : ℕ} (h : NbF g e) : ∀ m i (k : K3) j q, i + m = e → k.2.2 + 1 < 2 ^ i → me g m k .thi j q = -me g m (k.1, k.2.1, k.2.2 + 1) .tlo j q
  | 0, i, k, j, q, hi, hk => h.n3 k (by rw [← hi]; exact hk)
  | m + 1, i, k, 0, q, hi, hk => by
    simp only [me]; rw [← neg_div, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    exact me_n3 h m (i + 1) (cc k .thi (kid q c)) 0 (0, 0) (by omega) (by simp only [cc]; rw [pow_succ]; omega)
  | m + 1, i, k, j + 1, q, hi, hk => by
    simp only [me]
    exact me_n3 h m (i + 1) (cc k .thi _) j _ (by omega) (by simp only [cc]; rw [pow_succ]; omega)
def In (i : ℕ) (k : K3) : Prop := k.1 < 2 ^ i ∧ k.2.1 < 2 ^ i ∧ k.2.2 < 2 ^ i
theorem In.ck {i : ℕ} {k : K3} (h : In i k) (v : V8) : In (i + 1) (ck k v) := by
  obtain ⟨h1, h2, h3⟩ := h; have := v.1.2; have := v.2.1.2; have := v.2.2.2
  refine ⟨?_, ?_, ?_⟩ <;> simp only [SH.ck] <;> rw [pow_succ] <;> omega
def hiF (d : Fin 3) : Face := if d = 0 then .x1hi else if d = 1 then .x2hi else .thi
/-- **the flux density of an internal face, on both sides** -/
theorem uF_me {e m i : ℕ} (h : NbF g e) (hi : i + 1 + m = e) {κ : K3} (hκ : In i κ) (v : V8) {f : Face} (hf : ¬ tch v f) (j : ℕ) (q : ℕ × ℕ) :
    uF (fun x => me g m (ck κ (es 0 x)) (hiF x.1) j q) v f = me g m (ck κ v) f j q := by
  obtain ⟨h1, h2, h3⟩ := hκ
  obtain ⟨a, b, c⟩ := v
  cases f <;> simp only [tch] at hf
  · obtain rfl := (f2 a).resolve_left hf
    simp only [uF, es, hiF, if_true]
    rw [me_n1 h m (i + 1) _ j q hi (by simp only [ck, Fin.val_zero]; rw [pow_succ]; omega)]; simp [ck]
  · obtain rfl := (f2 a).resolve_right hf; simp [uF, es, hiF]
  · obtain rfl := (f2 b).resolve_left hf
    simp only [uF, es, hiF, if_true, if_neg (show ¬ (1 : Fin 3) = 0 by decide)]
    rw [me_n2 h m (i + 1) _ j q hi (by simp only [ck, Fin.val_zero]; rw [pow_succ]; omega)]; simp [ck]
  · obtain rfl := (f2 b).resolve_right hf; simp [uF, es, hiF]
  · obtain rfl := (f2 c).resolve_left hf
    simp only [uF, es, hiF, if_neg (show ¬ (2 : Fin 3) = 0 by decide), if_neg (show ¬ (2 : Fin 3) = 1 by decide)]
    rw [me_n3 h m (i + 1) _ j q hi (by simp only [ck, Fin.val_zero]; rw [pow_succ]; omega)]; simp [ck]
  · obtain rfl := (f2 c).resolve_right hf; simp [uF, es, hiF]
theorem sF {A : Type*} [AddCommMonoid A] (h : Face → A) : ∑ f, h f = h .x1lo + h .x1hi + h .x2lo + h .x2hi + h .tlo + h .thi := by
  rw [show (Finset.univ : Finset Face) = {.x1lo, .x1hi, .x2lo, .x2hi, .tlo, .thi} from by decide]
  simp [add_assoc]
/-- **balance in every box** -/
theorem me_bal {e : ℕ} (h : NbF g e) (hb : ∀ k, In e k → ∑ f, g k f = 0) : ∀ m i (k : K3), i + m = e → In i k → ∑ f, me g m k f 0 (0, 0) = 0
  | 0, i, k, hi, hk => hb k (by rw [← hi]; exact hk)
  | m + 1, i, k, hi, hk => by
    have ih := fun v : V8 => me_bal h hb m (i + 1) (ck k v) (by omega) (hk.ck v)
    obtain ⟨h1, h2, h3⟩ := hk
    have p : 2 ^ (i + 1) = 2 ^ i * 2 := pow_succ _ _
    have a1 : ∀ b c : ℕ, me g m (2 * k.1, b, c) .x1hi 0 (0, 0) = -me g m (2 * k.1 + 1, b, c) .x1lo 0 (0, 0) := fun b c => me_n1 h m (i + 1) (2 * k.1, b, c) 0 (0, 0) (by omega) (by simp only; omega)
    have a2 : ∀ b c : ℕ, me g m (b, 2 * k.2.1, c) .x2hi 0 (0, 0) = -me g m (b, 2 * k.2.1 + 1, c) .x2lo 0 (0, 0) := fun b c => me_n2 h m (i + 1) (b, 2 * k.2.1, c) 0 (0, 0) (by omega) (by simp only; omega)
    have a3 : ∀ b c : ℕ, me g m (b, c, 2 * k.2.2) .thi 0 (0, 0) = -me g m (b, c, 2 * k.2.2 + 1) .tlo 0 (0, 0) := fun b c => me_n3 h m (i + 1) (b, c, 2 * k.2.2) 0 (0, 0) (by omega) (by simp only; omega)
    have s0 := ih (0, 0, 0); have s1 := ih (0, 0, 1); have s2 := ih (0, 1, 0); have s3 := ih (0, 1, 1)
    have s4 := ih (1, 0, 0); have s5 := ih (1, 0, 1); have s6 := ih (1, 1, 0); have s7 := ih (1, 1, 1)
    rw [sF] at s0 s1 s2 s3 s4 s5 s6 s7 ⊢
    simp only [ck, Fin.val_zero, Fin.val_one, add_zero] at s0 s1 s2 s3 s4 s5 s6 s7
    simp only [me, Fin.sum_univ_four, cc, kid, a1, a2, a3, add_zero, mul_zero, zero_add] at s0 s1 s2 s3 s4 s5 s6 s7 ⊢
    norm_num at s0 s1 s2 s3 s4 s5 s6 s7 ⊢
    linarith
end FH.QG.SH
