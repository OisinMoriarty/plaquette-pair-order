/-
FH.QF_Bal: **rounding and balancing on the fine mesh** (Theorem D.14, Construction: "replace the totals on `∂W` by the actual ones, round (D.6) and solve parity"). A table of numbers on the faces of the `M³` cells: `F d c` belongs to
the plane `c_d` normal to `d`. Integers given on the boundary with total 0 extend to integers balanced in every cell, near given balanced real numbers. The same for parities. No axioms, no `sorry`.
-/
import FH.Fin_Balance
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.QF
open FH FH.Fin Finset
abbrev N3 := Fin 3 → ℕ
def cel (M : ℕ) : Finset N3 := Fintype.piFinset fun _ => range M
theorem mem_cel {M : ℕ} {c : N3} : c ∈ cel M ↔ ∀ i, c i < M := by simp [cel]
def nx (d : Fin 3) (c : N3) : N3 := Function.update c d (c d + 1)
def pv (d : Fin 3) (c : N3) : N3 := Function.update c d (c d - 1)
def eT (M : ℕ) : Finset (Fin 3 × N3) := (univ ×ˢ cel M).filter fun e => e.2 e.1 + 1 < M
def eS (e : Fin 3 × N3) : N3 := e.2
def eG (e : Fin 3 × N3) : N3 := nx e.1 e.2
variable {M : ℕ}
theorem nx_s (d : Fin 3) (c : N3) : nx d c d = c d + 1 := by simp [nx]
theorem nx_n {d i : Fin 3} (h : i ≠ d) (c : N3) : nx d c i = c i := by simp [nx, h]
theorem pv_s (d : Fin 3) (c : N3) : pv d c d = c d - 1 := by simp [pv]
theorem pv_n {d i : Fin 3} (h : i ≠ d) (c : N3) : pv d c i = c i := by simp [pv, h]
theorem nx_pv {d : Fin 3} {c : N3} (h : 0 < c d) : nx d (pv d c) = c := by
  funext i; by_cases hi : i = d
  · subst hi; rw [nx_s, pv_s]; omega
  · rw [nx_n hi, pv_n hi]
theorem pv_nx (d : Fin 3) (c : N3) : pv d (nx d c) = c := by
  funext i; by_cases hi : i = d
  · subst hi; rw [pv_s, nx_s]; omega
  · rw [pv_n hi, nx_n hi]
theorem mem_eT {e : Fin 3 × N3} : e ∈ eT M ↔ (∀ i, e.2 i < M) ∧ e.2 e.1 + 1 < M := by simp [eT, mem_cel]
theorem conn3 (h : 0 < M) : Conn (cel M) (eT M) eS eG := by
  have key : ∀ n : ℕ, ∀ c : N3, ∑ i, c i = n → c ∈ cel M → Relation.ReflTransGen (Step (eT M) eS eG) c 0 := by
    intro n; induction n with
    | zero => intro c hc _; rw [show c = 0 from funext fun i => by simpa using (sum_eq_zero_iff.1 hc) i (mem_univ i)]
    | succ n ih =>
      intro c hc hm
      obtain ⟨d, hd⟩ : ∃ d, 0 < c d := by by_contra hh; push_neg at hh; rw [sum_eq_zero fun i _ => Nat.le_zero.1 (hh i)] at hc; omega
      have hm := mem_cel.1 hm
      have hp : pv d c ∈ cel M := mem_cel.2 fun i => by
        by_cases hi : i = d
        · subst hi; rw [pv_s]; have := hm i; omega
        · rw [pv_n hi]; exact hm i
      refine (Relation.ReflTransGen.single ⟨(d, pv d c), mem_eT.2 ⟨mem_cel.1 hp, by simp only [pv_s]; have := hm d; omega⟩, Or.inr ⟨rfl, nx_pv hd⟩⟩).trans (ih _ ?_ hp)
      have := Finset.add_sum_erase univ (pv d c) (mem_univ d); have h2 := Finset.add_sum_erase univ c (mem_univ d)
      have h3 : ∑ i ∈ univ.erase d, pv d c i = ∑ i ∈ univ.erase d, c i := sum_congr rfl fun i hi => pv_n (ne_of_mem_erase hi) c
      rw [pv_s] at this; omega
  have sy : ∀ {u v}, Relation.ReflTransGen (Step (eT M) eS eG) u v → Relation.ReflTransGen (Step (eT M) eS eG) v u := fun {u v} h => by
    refine Relation.ReflTransGen.symmetric ?_ h
    rintro x y ⟨e, he, h⟩; exact ⟨e, he, h.symm⟩
  refine ⟨⟨0, mem_cel.2 fun _ => h⟩, fun e he => mem_cel.2 (mem_eT.1 he).1, fun e he => mem_cel.2 fun i => ?_, fun u hu v hv => (key _ u rfl hu).trans (sy (key _ v rfl hv))⟩
  have := mem_eT.1 he
  by_cases hi : i = e.1
  · subst hi; unfold eG; rw [nx_s]; exact this.2
  · unfold eG; rw [nx_n hi]; exact this.1 i
section grp
variable {G : Type*} [AddCommGroup G]
/-- outflow of a table at a cell -/
def ofl (F : Fin 3 → N3 → G) (c : N3) : G := ∑ d, (F d (nx d c) - F d c)
/-- outflow through the outer faces only -/
def obd (M : ℕ) (B : Fin 3 → N3 → G) (c : N3) : G := ∑ d, ((if c d + 1 = M then B d (nx d c) else 0) - (if c d = 0 then B d c else 0))
def ext3 (M : ℕ) (B : Fin 3 → N3 → G) (f : Fin 3 × N3 → G) (d : Fin 3) (c : N3) : G := if c d = 0 ∨ c d = M then B d c else f (d, pv d c)
theorem dv3 (f : Fin 3 × N3 → G) {c : N3} (hc : c ∈ cel M) :
    dv (eT M) eS eG f c = ∑ d, ((if c d + 1 = M then 0 else f (d, c)) - (if c d = 0 then 0 else f (d, pv d c))) := by
  have hc := mem_cel.1 hc
  rw [dv, sum_sub_distrib]
  congr 1
  · have : ({e ∈ eT M | eS e = c} : Finset (Fin 3 × N3)) = (univ.filter fun d : Fin 3 => ¬ c d + 1 = M).image fun d => (d, c) := by
      ext ⟨d, x⟩; simp only [mem_filter, mem_eT, eS, mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨d, by omega, rfl, rfl⟩
      · rintro ⟨e, h, rfl, rfl⟩; exact ⟨⟨hc, by have := hc e; omega⟩, rfl⟩
    rw [this, sum_image (fun a _ b _ h => (Prod.mk.inj h).1), sum_filter]
    exact sum_congr rfl fun d _ => by split_ifs <;> rfl
  · have : ({e ∈ eT M | eG e = c} : Finset (Fin 3 × N3)) = (univ.filter fun d : Fin 3 => ¬ c d = 0).image fun d => (d, pv d c) := by
      ext ⟨d, x⟩; simp only [mem_filter, mem_eT, eG, mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨d, by rw [nx_s]; omega, rfl, pv_nx d x⟩
      · rintro ⟨e, h, rfl, rfl⟩
        refine ⟨⟨fun i => ?_, by rw [pv_s]; have := hc e; omega⟩, nx_pv (by omega)⟩
        by_cases hi : i = e
        · subst hi; rw [pv_s]; have := hc i; omega
        · rw [pv_n hi]; exact hc i
    rw [this, sum_image (fun a _ b _ h => (Prod.mk.inj h).1), sum_filter]
    exact sum_congr rfl fun d _ => by split_ifs <;> rfl
theorem ofl_ext (B : Fin 3 → N3 → G) (f : Fin 3 × N3 → G) {c : N3} (hc : c ∈ cel M) : ofl (ext3 M B f) c = obd M B c + dv (eT M) eS eG f c := by
  have hc' := mem_cel.1 hc
  rw [dv3 f hc]; unfold ofl obd; rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  have := hc' d
  unfold ext3; rw [nx_s, pv_nx]
  have e1 : (c d + 1 = 0 ∨ c d + 1 = M) ↔ c d + 1 = M := by omega
  have e2 : (c d = 0 ∨ c d = M) ↔ c d = 0 := by omega
  simp only [e1, e2]; split_ifs <;> abel
end grp
/-- **integer fluxes on the mesh** -/
theorem gridZ (h : 0 < M) (A : Fin 3 → N3 → ℝ) (hA : ∀ c ∈ cel M, ofl A c = 0) (B : Fin 3 → N3 → ℤ) (hB : ∑ c ∈ cel M, obd M B c = 0) {δ : ℝ}
    (hδ : ∀ d c, (∀ i ≠ d, c i < M) → c d = 0 ∨ c d = M → |(B d c : ℝ) - A d c| ≤ δ) :
    ∃ F : Fin 3 → N3 → ℤ, (∀ d c, c d = 0 ∨ c d = M → F d c = B d c) ∧ (∀ c ∈ cel M, ofl F c = 0) ∧ ∀ d c, (∀ i ≠ d, c i < M) → c d ≤ M → |(F d c : ℝ) - A d c| ≤ 1 + 6 * M ^ 3 * δ := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0 0 (fun _ _ => h) (Or.inl rfl))
  let a : Fin 3 × N3 → ℝ := fun e => A e.1 (nx e.1 e.2)
  obtain ⟨f, hf1, hf2⟩ := balance (conn3 h) (fun c => -obd M B c) (by rw [sum_neg_distrib, hB, neg_zero]) a
  have eA : ∀ d c, 0 < c d → a (d, pv d c) = A d c := fun d c h => by show A d (nx d (pv d c)) = _; rw [nx_pv h]
  have res : ∀ c ∈ cel M, |((-obd M B c : ℤ) : ℝ) - dv (eT M) eS eG a c| ≤ 6 * δ := fun c hc => by
    have hc' := mem_cel.1 hc
    have e1 : ofl (ext3 M A a) c = 0 := by
      rw [← hA c hc]; unfold ofl; refine sum_congr rfl fun d _ => ?_
      have k : ∀ x : N3, ext3 M A a d x = A d x := fun x => by
        unfold ext3; split_ifs with h
        · rfl
        · exact eA d x (by omega)
      rw [k, k]
    rw [ofl_ext A a hc] at e1
    have e2 : ((-obd M B c : ℤ) : ℝ) - dv (eT M) eS eG a c = -∑ d, ((if c d + 1 = M then ((B d (nx d c) : ℝ) - A d (nx d c)) else 0) - (if c d = 0 then ((B d c : ℝ) - A d c) else 0)) := by
      rw [show dv (eT M) eS eG a c = -obd M A c by linarith]
      unfold obd; push_cast; rw [neg_sub_neg, ← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    rw [e2, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2 * δ) fun d _ => ?_).trans (le_of_eq (by simp; ring)))
    have b1 : |(if c d + 1 = M then ((B d (nx d c) : ℝ) - A d (nx d c)) else 0)| ≤ δ := by
      split_ifs with h
      · exact hδ d _ (fun i hi => by rw [nx_n hi]; exact hc' i) (Or.inr (by rw [nx_s, h]))
      · rwa [abs_zero]
    have b2 : |(if c d = 0 then ((B d c : ℝ) - A d c) else 0)| ≤ δ := by
      split_ifs with h
      · exact hδ d _ (fun i _ => hc' i) (Or.inl h)
      · rwa [abs_zero]
    exact (abs_sub _ _).trans (by linarith)
  have tot : ∑ c ∈ cel M, |((-obd M B c : ℤ) : ℝ) - dv (eT M) eS eG a c| ≤ 6 * M ^ 3 * δ := by
    refine (sum_le_sum res).trans (le_of_eq ?_)
    rw [sum_const, cel, Fintype.card_piFinset]; simp; ring
  refine ⟨ext3 M B f, fun d c h => by unfold ext3; rw [if_pos h], fun c hc => ?_, fun d c hc h1 => ?_⟩
  · rw [ofl_ext B f hc, hf1 c hc]; ring
  · unfold ext3; split_ifs with h2
    · have := hδ d c hc h2; have : 0 ≤ 6 * (M:ℝ) ^ 3 * δ := by positivity
      by_cases hM : 1 ≤ 6 * (M:ℝ) ^ 3
      · nlinarith
      · exfalso; have : (1:ℝ) ≤ M := by exact_mod_cast h
        exact hM (by have := one_le_pow₀ (n := 3) this; linarith)
    · have := hf2 (d, pv d c) (mem_eT.2 ⟨fun i => ?_, by simp only [pv_s]; omega⟩)
      · rw [eA d c (by omega)] at this; linarith
      · by_cases hi : i = d
        · subst hi; simp only [pv_s]; omega
        · simp only; rw [pv_n hi]; exact hc i hi
/-- **parities on the mesh** -/
theorem grid2 (h : 0 < M) (B : Fin 3 → N3 → ZMod 2) (hB : ∑ c ∈ cel M, obd M B c = 0) :
    ∃ F : Fin 3 → N3 → ZMod 2, (∀ d c, c d = 0 ∨ c d = M → F d c = B d c) ∧ ∀ c ∈ cel M, ofl F c = 0 := by
  obtain ⟨f, hf⟩ := parity_balance (conn3 h) (fun c => -obd M B c) (by rw [sum_neg_distrib, hB, neg_zero])
  exact ⟨ext3 M B f, fun d c h => by unfold ext3; rw [if_pos h], fun c hc => by rw [ofl_ext B f hc, hf c hc]; ring⟩
end FH.QF
#print axioms FH.QF.gridZ
#print axioms FH.QF.grid2
