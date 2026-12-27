/-
  Operation B. An integral table with the given outer and inner counts,
  and a parity table, both balanced exactly in every shell cell. The
  discrepancy is controlled in terms of the number of shell cells.
-/
import FH.SH_Graph
noncomputable section
namespace FH.QG.SH.B
open FH FH.Fin FH.QF Finset
variable {n : ℕ} {u : N3} {G : Type*} [AddCommGroup G]
/-- The face at coordinate `u d` is a free shell face precisely when the
cell on its negative side is joined to the cell on its positive side. -/
def free (n : ℕ) (d : Fin 3) (u : N3) : Prop := 0 < u d ∧ (d, pv d u) ∈ seams n
instance (n : ℕ) (d : Fin 3) (u : N3) : Decidable (free n d u) := by unfold free; infer_instance
theorem free_nx (n : ℕ) (d : Fin 3) (u : N3) : free n d (nx d u) ↔ (d, u) ∈ seams n := by
  simp [free, nx_s, pv_nx]
theorem free_iff (n : ℕ) (d : Fin 3) (u : N3) : free n d u ↔ 0 < u d ∧ pv d u ∈ skin n ∧ u ∈ skin n := by
  unfold free
  rw [mem_seams]
  constructor <;> rintro ⟨h, h', h''⟩ <;> exact ⟨h, h', by simpa only [nx_pv h] using h''⟩
/-- Add an arbitrary correction on the free faces. -/
def assign (n : ℕ) (B : Fin 3 → N3 → G) (f : Fin 3 × N3 → G) (d : Fin 3) (u : N3) : G :=
  B d u + if free n d u then f (d, pv d u) else 0

theorem dv_shell (f : Fin 3 × N3 → G) (hu : u ∈ skin n) :
    dv (seams n) eS eG f u = ∑ d, ((if free n d (nx d u) then f (d, u) else 0) -
      (if free n d u then f (d, pv d u) else 0)) := by
  let g : Fin 3 × N3 → G := fun e => if e ∈ seams n then f e else 0
  have eq : dv (seams n) eS eG f u = dv (eT n) eS eG g u := by
    have key (s : Fin 3 × N3 → N3) : ∑ e ∈ (seams n).filter (fun e => s e = u), f e =
        ∑ e ∈ (eT n).filter (fun e => s e = u), g e := by
      unfold g; rw [← sum_filter]; congr 1
      ext e
      simp only [mem_filter, seams]
      tauto
    exact congrArg₂ (· - ·) (key eS) (key eG)
  rw [eq, dv3 g (mem_cel.2 (mem_skin.1 hu).1)]
  refine sum_congr rfl fun d _ => ?_
  have hd := (mem_skin.1 hu).1 d
  have f1 : (d, u) ∈ seams n → u d + 1 < n := fun he => (mem_eT.1 (mem_filter.1 he).1).2
  congr 1
  · by_cases h : u d + 1 = n
    · have hh : (d, u) ∉ seams n := fun he => (f1 he).ne h
      simp [free_nx, h, hh]
    · simp [free_nx, g, h]
  · by_cases h : u d = 0
    · simp [free, h]
    · simp [free, g, h, Nat.pos_of_ne_zero h]

theorem ofl_assign (B : Fin 3 → N3 → G) (f : Fin 3 × N3 → G) (hu : u ∈ skin n) :
    ofl (assign n B f) u = ofl B u + dv (seams n) eS eG f u := by
  rw [dv_shell f hu]
  unfold ofl
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold assign
  rw [pv_nx]
  abel

/-- The total charge is the outer flux less the block flux. -/
theorem skin_sum (B : Fin 3 → N3 → G) (hOuter : ∑ u ∈ cel n, ofl B u = 0)
    (hInner : ∑ u ∈ inner n, ofl B u = 0) : ∑ u ∈ skin n, ofl B u = 0 := by
  have h := sum_sdiff (f := ofl B) (inner_sub n)
  simpa [hOuter, hInner, skin] using h

theorem skin_par (hn : 0 < n) (B : Fin 3 → N3 → ZMod 2)
    (hb : ∑ u ∈ skin n, ofl B u = 0) :
    ∃ F : Fin 3 → N3 → ZMod 2, (∀ d u, ¬ free n d u → F d u = B d u) ∧
      ∀ u ∈ skin n, ofl F u = 0 := by
  obtain ⟨f, hf⟩ := parity_balance (conn hn) (fun u => -ofl B u) (by rw [sum_neg_distrib, hb, neg_zero])
  exact ⟨assign n B f, fun d u h => by simp [assign, h], fun u hu => by rw [ofl_assign B f hu, hf u hu, add_neg_cancel]⟩

/-- A face of a cell of the shell. -/
def incident (n : ℕ) (d : Fin 3) (u : N3) : Prop :=
  u ∈ skin n ∨ ∃ v ∈ skin n, u = nx d v

theorem skin_int (hn : 2 ≤ n) (A : Fin 3 → N3 → ℝ) (hA : ∀ u ∈ skin n, ofl A u = 0)
    (B : Fin 3 → N3 → ℤ) (hb : ∑ u ∈ skin n, ofl B u = 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hfixed : ∀ d u, incident n d u → ¬ free n d u → |(B d u : ℝ) - A d u| ≤ δ) :
    ∃ F : Fin 3 → N3 → ℤ, (∀ d u, ¬ free n d u → F d u = B d u) ∧
      (∀ u ∈ skin n, ofl F u = 0) ∧
      ∀ d u, incident n d u → |(F d u : ℝ) - A d u| ≤ 1 + 36 * n ^ 2 * δ := by
  let a : Fin 3 × N3 → ℝ := fun e => A e.1 (eG e) - (B e.1 (eG e) : ℝ)
  let b : Fin 3 → N3 → ℝ := fun d u => B d u
  let C := assign n b a
  have eqA (d : Fin 3) (u : N3) (h : free n d u) : C d u = A d u := by
    change b d u + (if free n d u then a (d, pv d u) else 0) = _
    rw [if_pos h]
    simp only [a, b, eG, nx_pv h.1]
    ring
  have dev (d : Fin 3) (u : N3) (h : incident n d u) : |C d u - A d u| ≤ δ := by
    by_cases hf : free n d u
    · rw [eqA d u hf, sub_self, abs_zero]; exact hδ
    · simpa [C, assign, hf, b] using hfixed d u h hf
  have res : ∀ u ∈ skin n, |((-ofl B u : ℤ) : ℝ) - dv (seams n) eS eG a u| ≤ 6 * δ := by
    intro u hu
    have he : ((-ofl B u : ℤ) : ℝ) - dv (seams n) eS eG a u = -(ofl C u - ofl A u) := by
      rw [hA u hu, ofl_assign b a hu]
      have hc : ((ofl B u : ℤ) : ℝ) = ofl b u := by unfold ofl b; push_cast; rfl
      rw [Int.cast_neg, hc]; ring
    rw [he, abs_neg]
    unfold ofl; rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2 * δ) fun d _ => ?_).trans (le_of_eq (by simp; ring)))
    rw [show C d (nx d u) - C d u - (A d (nx d u) - A d u) = (C d (nx d u) - A d (nx d u)) - (C d u - A d u) by ring]
    exact (abs_sub _ _).trans (by linarith only [dev d (nx d u) (Or.inr ⟨u, hu, rfl⟩), dev d u (Or.inl hu)])
  have tot : ∑ u ∈ skin n, |((-ofl B u : ℤ) : ℝ) - dv (seams n) eS eG a u| ≤ 36 * n ^ 2 * δ := by
    refine (sum_le_sum res).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : ((skin n).card : ℝ) ≤ 6 * n ^ 2 := by exact_mod_cast card_le hn
    calc _ ≤ 6 * (n : ℝ)^2 * (6 * δ) := by gcongr
      _ = _ := by ring
  obtain ⟨f, hf, he⟩ := balance (conn (by omega : 0 < n)) (fun u => -ofl B u) (by rw [sum_neg_distrib, hb, neg_zero]) a
  refine ⟨assign n B f, fun d u h => by simp [assign, h],
    fun u hu => by rw [ofl_assign B f hu, hf u hu, add_neg_cancel], fun d u hu => ?_⟩
  by_cases h : free n d u
  · have hh := (he (d, pv d u) h.2).trans (add_le_add_left tot 1)
    simp only [a, eG, nx_pv h.1] at hh
    rw [assign, if_pos h, Int.cast_add, show (B d u : ℝ) + f (d, pv d u) - A d u = (f (d, pv d u) : ℝ) - (A d u - B d u) by ring]
    exact hh
  · rw [assign, if_neg h, add_zero]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact (hfixed d u hu h).trans (by nlinarith [mul_nonneg (show 0 ≤ 36 * (n : ℝ)^2 - 1 by nlinarith) hδ])

#print axioms skin_par
#print axioms skin_int
end FH.QG.SH.B
