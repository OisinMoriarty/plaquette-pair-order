/-
FH.HX_RotI: conjugation of an interaction by `e^{ηS}`; all terms of order `≥ m` form an interaction of size `C q^m`.
-/
import FH.HX_Int

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
variable {L : ℕ} [NeZero L] {Φ Φ' Ψ : IA L} {k : Bool} {f : ℕ → ℝ} {c c' s : ℝ}
def brn (Ψ : IA L) : ℕ → IA L → IA L
  | 0, Φ => Φ
  | k+1, Φ => brn Ψ k (br Ψ Φ)
lemma ok_brn (h : Ok true Ψ) (k : ℕ) : ∀ {Φ : IA L}, Ok false Φ → Ok false (brn Ψ k Φ) := by
  induction k with
  | zero => intro Φ h'; exact h'
  | succ k ih => intro Φ h'; exact ih (h.br h')
lemma tot_brn (h : Ok true Ψ) (k : ℕ) : ∀ {Φ : IA L}, Ok false Φ → tot (brn Ψ k Φ) = adn (tot Ψ) k (tot Φ) := by
  induction k with
  | zero => intro Φ h'; rfl
  | succ k ih => intro Φ h'; show tot (brn Ψ k (br Ψ Φ)) = adn _ k _; rw [ih (h.br h'), tot_br h h']
def wt (θ : ℝ) (k m : ℕ) : ℝ := (∏ j ∈ Finset.range k, ((m:ℝ) + 4 + 3 * j)) * θ^(m + 3*k)
lemma wt_succ (θ : ℝ) (k m : ℕ) : wt θ (k+1) m = (m + 4) * wt θ k (m + 3) := by
  unfold wt; rw [Finset.prod_range_succ']
  have : ∀ j ∈ Finset.range k, ((m:ℝ) + 4 + 3 * ((j+1 : ℕ):ℝ)) = (((m+3 : ℕ):ℝ) + 4 + 3 * j) := fun j _ => by push_cast; ring
  rw [Finset.prod_congr rfl this, show m + 3 * (k+1) = m + 3 + 3 * k by ring]; push_cast; ring
lemma wt_nn {θ : ℝ} (hθ : 1 ≤ θ) (k m : ℕ) : 0 ≤ wt θ k m := mul_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)
lemma wt_mono {θ : ℝ} (hθ : 1 ≤ θ) (k : ℕ) : Monotone (wt θ k) := fun a b h => by
  have h' : (a:ℝ) ≤ b := by exact_mod_cast h
  unfold wt; refine mul_le_mul (Finset.prod_le_prod (fun j _ => by positivity) fun j _ => by linarith) (pow_le_pow_right₀ hθ (by omega)) (by positivity) (Finset.prod_nonneg fun j _ => by positivity)
lemma wt_le {θ : ℝ} (hθ : 1 ≤ θ) (k m : ℕ) : wt θ k m ≤ (k.factorial * (6 * θ^3)^k * 2) * (2 * θ)^m := by
  have h1 : ∏ j ∈ Finset.range k, ((m:ℝ) + 4 + 3 * j) ≤ 3^k * ((m+1+1).ascFactorial k : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range]; push_cast; rw [← Finset.card_range k, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun j _ => by positivity) fun j _ => by have : (0:ℝ) ≤ m := Nat.cast_nonneg _; linarith
  have h2 : ((m+1+1).ascFactorial k : ℝ) ≤ k.factorial * 2^(m+1+k) := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]; push_cast; gcongr; exact_mod_cast Nat.choose_le_two_pow _ _
  unfold wt
  calc _ ≤ (3^k * (k.factorial * 2^(m+1+k))) * θ^(m+3*k) := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_add, pow_add, pow_mul, show (6:ℝ) = 3 * 2 by norm_num, mul_pow]; ring
lemma Nm.scale {g : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ m, f m ≤ K * g m) (h : Nm g Φ c) : Nm f Φ (K * c) := fun x => by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x) hK); rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  split_ifs
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hf _) (opN_nonneg _)
  · simp
/-- the generator: anti-Hermitian, at most four plaquettes per letter, incident norm `s` -/
structure Gn (Ψ : IA L) (s : ℝ) : Prop where
  ok : Ok true Ψ
  c4 : ∀ Y, Ψ Y ≠ 0 → Y.card ≤ 4
  nn : 0 ≤ s
  nm : Nm (fun _ => 1) Ψ s
variable (hG : Gn Ψ s) {θ : ℝ} (hθ : 1 ≤ θ)
include hG hθ in
lemma Nm_brn (k : ℕ) : ∀ {Φ : IA L} {c : ℝ}, 0 ≤ c → Nm (wt θ k) Φ c → Nm (fun m => θ^m) (brn Ψ k Φ) ((4 * s)^k * c) := by
  induction k with
  | zero =>
    intro Φ c hc h
    have e : wt θ 0 = fun m => θ^m := by funext m; simp [wt]
    rw [e] at h; rw [pow_zero, one_mul]; exact h
  | succ k ih =>
    intro Φ c hc h
    have hs := hG.nn
    have h' : Nm (fun m : ℕ => ((m:ℝ) + 4) * wt θ k (m + 3)) Φ c := by
      have e : wt θ (k+1) = fun m : ℕ => ((m:ℝ) + 4) * wt θ k (m + 3) := funext fun m => wt_succ θ k m
      rwa [e] at h
    have := ih (Φ := br Ψ Φ) (c := 4 * s * c) (by positivity) (Nm_br hG.nm hG.c4 (wt_nn hθ k) (wt_mono hθ k) hG.nn hc h')
    have e : (4 * s)^(k+1) * c = (4 * s)^k * (4 * s * c) := by ring
    rw [e]; exact this
include hG hθ in
lemma Nm_brn' (k : ℕ) (hc : 0 ≤ c) (h : Nm (fun m => (2 * θ)^m) Φ c) : Nm (fun m => θ^m) (brn Ψ k Φ) (k.factorial * (24 * s * θ^3)^k * (2 * c)) := by
  have := Nm_brn hG hθ k (c := (k.factorial * (6 * θ^3)^k * 2) * c) (by positivity) (h.scale (by positivity) (wt_le hθ k))
  have e : (k.factorial * (24 * s * θ^3)^k * (2 * c) : ℝ) = (4 * s)^k * ((k.factorial * (6 * θ^3)^k * 2) * c) := by
    rw [show 24 * s * θ^3 = (4 * s) * (6 * θ^3) by ring, mul_pow]; ring
  rw [e]; exact this
def Sm (Ψ Φ : IA L) (a : ℕ → ℝ) (m N : ℕ) : IA L := fun X => ∑ k ∈ Finset.Ico m N, (a k : ℂ) • brn Ψ k Φ X
include hG hθ in
lemma Nm_Sm {a : ℕ → ℝ} {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) (ha : ∀ k, 0 ≤ a k ∧ a k ≤ A * (η^k / k.factorial)) (hq : 24 * s * θ^3 * η ≤ 1/2)
    (hc : 0 ≤ c) (h : Nm (fun m => (2 * θ)^m) Φ c) (m N : ℕ) : Nm (fun m => θ^m) (Sm Ψ Φ a m N) (4 * A * (24 * s * θ^3 * η)^m * c) := by
  have hs := hG.nn
  set q := 24 * s * θ^3 * η with hq'
  have q0 : 0 ≤ q := by positivity
  have p0 : ∀ m : ℕ, 0 ≤ θ^m := fun m => by positivity
  have h1 := Nm.sum (f := fun m => θ^m) (Finset.Ico m N) (F := fun k X => (a k : ℂ) • brn Ψ k Φ X) (c := fun k => A * q^k * (2 * c)) (fun k _ => by
    have := (Nm_brn' hG hθ k hc h).smul p0 (a k) (ha k).1
    refine this.mono (fun _ => le_rfl) ?_
    calc _ ≤ A * (η^k / k.factorial) * (k.factorial * (24 * s * θ^3)^k * (2 * c)) := mul_le_mul_of_nonneg_right (ha k).2 (by positivity)
      _ = _ := by show _ = A * (24 * s * θ^3 * η)^k * (2 * c); rw [mul_pow _ η]; have : (k.factorial : ℝ) ≠ 0 := by positivity
                  generalize (24 * s * θ^3)^k = z; field_simp) p0
  refine h1.mono (fun _ => le_rfl) ?_
  have geo : ∀ N, m ≤ N → ∑ k ∈ Finset.Ico m N, q^k ≤ 2 * q^m - 2 * q^N := by
    intro N hN; induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih => rw [Finset.sum_Ico_succ_top hN, pow_succ]; have := pow_nonneg q0 N; nlinarith
  have : ∑ k ∈ Finset.Ico m N, q^k ≤ 2 * q^m := by
    rcases le_total m N with h | h
    · have := geo N h; have := pow_nonneg q0 N; linarith
    · rw [Finset.Ico_eq_empty (by omega)]; simp; positivity
  have e : ∑ k ∈ Finset.Ico m N, A * q^k * (2 * c) = (∑ k ∈ Finset.Ico m N, q^k) * (2 * A * c) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]; calc _ ≤ 2 * q^m * (2 * A * c) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring
include hG in
lemma ok_Sm (h : Ok false Φ) (a : ℕ → ℝ) (m N : ℕ) : Ok false (Sm Ψ Φ a m N) := Ok.sum _ fun k _ => (ok_brn hG.ok k h).smul _
include hG in
lemma tot_Sm (h : Ok false Φ) (a : ℕ → ℝ) (m N : ℕ) : tot (Sm Ψ Φ a m N) = ∑ k ∈ Finset.Ico m N, (a k : ℂ) • adn (tot Ψ) k (tot Φ) := by
  unfold Sm; rw [tot_sum]; exact Finset.sum_congr rfl fun k _ => by rw [tot_smul, tot_brn hG.ok k h]

lemma tot_al (h : Ok k Φ) : Al (oT L) Finset.univ false (tot Φ) := .sum _ fun X _ => (h.al X).mono (Finset.subset_univ _)
lemma tot_cs (h : Ok k Φ) : Cons (tot Φ) := .sum _ fun X => h.cs X
lemma tot_hm (h : Ok false Φ) : Herm (tot Φ) := .sum _ fun X => by have := h.sy X; simpa using this
lemma tot_sk (h : Ok true Φ) : Skew (tot Φ) := .sum _ fun X => by have := h.sy X; simpa using this
def one1 (R : FOp L) : IA L := fun X => if X = Finset.univ then R else 0
lemma ok_one1 {R : FOp L} (r1 : Al (oT L) Finset.univ false R) (r2 : Cons R) (r3 : Herm R) : Ok false (one1 R) := by
  have ne : (∅ : Finset (Site L)) ≠ Finset.univ := (Finset.univ_nonempty (α := Site L)).ne_empty.symm
  unfold one1
  refine ⟨fun X => ?_, if_neg ne, fun X => ?_, fun X => ?_⟩
  · by_cases e : X = Finset.univ
    · rw [if_pos e, e]; exact r1
    · rw [if_neg e]; exact .zero
  · by_cases e : X = Finset.univ
    · rw [if_pos e]; exact r2
    · rw [if_neg e]; exact .zero
  · by_cases e : X = Finset.univ
    · rw [if_pos e]; exact r3
    · rw [if_neg e]; exact conjTranspose_zero
lemma tot_one1 (R : FOp L) : tot (one1 R) = R := by unfold tot one1; rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
lemma nm_one1 {R : FOp L} {δ : ℝ} (h : f (Finset.univ : Finset (Site L)).card * opN R ≤ δ) : Nm f (one1 R) δ := by
  intro x
  rw [Finset.sum_eq_single Finset.univ, if_pos (Finset.mem_univ _)]
  · unfold one1; rw [if_pos rfl]; exact h
  · intro X _ hX; unfold one1; rw [if_neg hX, opN_zero']; simp
  · intro e; exact absurd (Finset.mem_univ _) e
lemma adn_le (S : FOp L) : ∀ N (B : FOp L), opN (adn S N B) ≤ (2 * opN S)^N * opN B := by
  intro N; induction N with
  | zero => intro B; simp [adn]
  | succ N ih => intro B; refine (ih _).trans ?_
                 have := mul_le_mul_of_nonneg_left (brk_opN S B) (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (opN_nonneg S)) N)
                 refine this.trans (le_of_eq (by ring))
include hG in
lemma tail_ok (h : Ok false Φ) (η : ℝ) (N : ℕ) : Ok false (one1 (cj (Et (tot Ψ) η) (tot Φ) - tay (tot Ψ) (tot Φ) N η)) := by
  have e1 : Al (oT L) Finset.univ false (Et (tot Ψ) η) := by
    unfold Et uexp; exact Al.fcal (Al.smul _ (Al.smul _ (tot_al hG.ok))) _
  have e2 : Cons (Et (tot Ψ) η) := by
    unfold Et uexp; exact Cons.fcal (Cons.smul _ (Cons.smul _ (tot_cs hG.ok))) _
  have t : tay (tot Ψ) (tot Φ) N η = tot (Sm Ψ Φ (fun k => η^k / k.factorial) 0 N) := by rw [tot_Sm hG h]; unfold tay; rw [Finset.range_eq_Ico]
  have ot := ok_Sm hG h (fun k => η^k / k.factorial) 0 N
  rw [t]
  exact ok_one1 (Al.sub (Al.mul' (Al.mul' e1 (tot_al h)) (Al.star e1)) (tot_al ot)) (Cons.sub (Cons.mul (Cons.mul e2 (tot_cs h)) (Cons.star e2)) (tot_cs ot))
    (Herm.sub ((tot_hm h).conj _) (tot_hm ot))
include hG in
/-- the tail after `N` commutators as one letter -/
lemma tail_ex (h : Ok false Φ) (η : ℝ) (hη : 0 ≤ η) (h0 : ∀ m, 0 ≤ f m) {δ : ℝ} (hδ : 0 < δ) : ∃ N0, ∀ N, N0 ≤ N → ∃ T : IA L, Ok false T ∧ Nm f T δ ∧
    cj (Et (tot Ψ) η) (tot Φ) = tay (tot Ψ) (tot Φ) N η + tot T := by
  have g0 := h0 (Finset.univ : Finset (Site L)).card
  have lim := (((Real.summable_pow_div_factorial (η * (2 * opN (tot Ψ)))).tendsto_atTop_zero).mul_const (f (Finset.univ : Finset (Site L)).card * opN (tot Φ)))
  rw [zero_mul] at lim
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds hδ))
  refine ⟨N0, fun N hN => ⟨_, tail_ok hG h η N, nm_one1 ?_, by rw [tot_one1]; abel⟩⟩
  have b := hN0 N hN
  have a := (taylor (tot_sk hG.ok) N (tot Φ) η hη).trans (mul_le_mul_of_nonneg_left (adn_le (tot Ψ) N (tot Φ)) (by positivity))
  refine (mul_le_mul_of_nonneg_left a g0).trans (le_trans (le_of_eq ?_) b.le)
  rw [mul_pow]; ring
include hG hθ in
/-- conjugation of `tot Φ` up to order `m` -/
theorem rotA (h : Ok false Φ) {η : ℝ} (hη : 0 ≤ η) (hq : 24 * s * θ^3 * η ≤ 1/2) (hc : 0 ≤ c) (hn : Nm (fun m => (2 * θ)^m) Φ c) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : IA L, Ok false V ∧ Nm (fun m => θ^m) V (4 * (24 * s * θ^3 * η)^m * c + δ) ∧ cj (Et (tot Ψ) η) (tot Φ) = tay (tot Ψ) (tot Φ) m η + tot V := by
  obtain ⟨N0, h0⟩ := tail_ex hG h η hη (f := fun m => θ^m) (fun m => by positivity) hδ
  obtain ⟨T, t1, t2, t3⟩ := h0 (max N0 m) (le_max_left _ _)
  have a := Nm_Sm hG hθ (a := fun k => η^k / k.factorial) (A := 1) zero_le_one hη (fun k => ⟨by positivity, by rw [one_mul]⟩) hq hc hn m (max N0 m)
  rw [mul_one] at a
  refine ⟨_, (ok_Sm hG h (fun k => η^k / k.factorial) m (max N0 m)).add t1, a.add t2 fun m => by positivity, ?_⟩
  rw [t3, tot_add, tot_Sm hG h, ← add_assoc]; congr 1; unfold tay
  rw [Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _) (le_max_right _ _)]
include hG hθ in
/-- the same when `[S, B]` is a small interaction, `B = tot Φ₀` not -/
theorem rotB {Φ₀ : IA L} (h₀ : Ok false Φ₀) (h : Ok false Φ) (hb : brk (tot Ψ) (tot Φ₀) = tot Φ) {η : ℝ} (hη : 0 ≤ η) (hq : 24 * s * θ^3 * η ≤ 1/2) (hc : 0 ≤ c)
    (hn : Nm (fun m => (2 * θ)^m) Φ c) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : IA L, Ok false V ∧ Nm (fun m => θ^m) V (4 * η * (24 * s * θ^3 * η)^m * c + δ) ∧ cj (Et (tot Ψ) η) (tot Φ₀) = tay (tot Ψ) (tot Φ₀) (m+1) η + tot V := by
  obtain ⟨N0, h0⟩ := tail_ex hG h₀ η hη (f := fun m => θ^m) (fun m => by positivity) hδ
  obtain ⟨T, t1, t2, t3⟩ := h0 (max N0 m + 1) ((le_max_left _ _).trans (Nat.le_succ _))
  have a := Nm_Sm hG hθ (a := fun k => η^(k+1) / (k+1).factorial) (A := η) hη hη (fun k => ⟨by positivity, by
    show η^(k+1) / ((k+1).factorial : ℝ) ≤ _
    rw [Nat.factorial_succ, pow_succ, mul_comm (η^k), mul_div_assoc]; push_cast
    gcongr
    have : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    have : (0:ℝ) ≤ k := Nat.cast_nonneg _; nlinarith⟩) hq hc hn m (max N0 m)
  refine ⟨_, (ok_Sm hG h (fun k => η^(k+1) / (k+1).factorial) m (max N0 m)).add t1, a.add t2 fun m => by positivity, ?_⟩
  rw [t3, tot_add, tot_Sm hG h, ← add_assoc]; congr 1; unfold tay
  rw [Finset.range_eq_Ico, ← hb, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (m+1)) (Nat.succ_le_succ (le_max_right N0 m))]; congr 1
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Nat.succ_sub_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show m + 1 + k = m + k + 1 by ring]; rfl
#print axioms rotB
end FH.HX
