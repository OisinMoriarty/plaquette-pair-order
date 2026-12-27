/-
  Operation B. A face of a shell cell is on the outer rim, against the
  central block, or a free face. The second case occurs on at most one
  face per cell. The only inherited face in that case is its opposite.
-/
import FH.SH_BPlay
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset
variable {Q : Box} {m b : ℕ} {hm : 0 < m} {u : N3} {f g : Face}
    {z : Site × ℝ} {lam : Record} {a : Action} {P : Params} {Pal : Palette}

def axis : Face → Fin 3
  | .x1lo | .x1hi => 0
  | .x2lo | .x2hi => 1
  | .tlo | .thi => 2
def pos : Face → Bool
  | .x1hi | .x2hi | .thi => true
  | _ => false
def fac (d : Fin 3) (h : Bool) := if h then fh d else fl d
@[simp] theorem axis_fh (d : Fin 3) : axis (fh d) = d := by fin_cases d <;> rfl
@[simp] theorem axis_fl (d : Fin 3) : axis (fl d) = d := by fin_cases d <;> rfl
@[simp] theorem pos_fh (d : Fin 3) : pos (fh d) = true := by fin_cases d <;> rfl
@[simp] theorem pos_fl (d : Fin 3) : pos (fl d) = false := by fin_cases d <;> rfl
@[simp] theorem opp_fh (d : Fin 3) : (fh d).opp = fl d := by fin_cases d <;> rfl
@[simp] theorem opp_fl (d : Fin 3) : (fl d).opp = fh d := by fin_cases d <;> rfl
@[simp] theorem axis_opp (f : Face) : axis f.opp = axis f := by cases f <;> rfl
@[simp] theorem pos_opp (f : Face) : pos f.opp = !pos f := by cases f <;> rfl
@[simp] theorem fac_of (f : Face) : fac (axis f) (pos f) = f := by cases f <;> rfl
theorem repr (f : Face) : ∃ d, f = fh d ∨ f = fl d := by
  have e := (fac_of f).symm
  unfold fac at e
  exact ⟨_, by split at e <;> tauto⟩

def Rim (b : ℕ) (u : N3) (f : Face) : Prop :=
  u (axis f) = if pos f then b + 1 else 0
def Front (b : ℕ) (u : N3) (f : Face) : Prop :=
  Rim b u f.opp ∧ ∀ i ≠ axis f, 1 ≤ u i ∧ u i ≤ b
def plane (u : N3) (f : Face) := if pos f then QF.nx (axis f) u else u
def Free (b : ℕ) (u : N3) (f : Face) := free (b + 2) (axis f) (plane u f)
@[simp] theorem rim_fh (d : Fin 3) : Rim b u (fh d) ↔ u d = b + 1 := by simp [Rim]
@[simp] theorem rim_fl (d : Fin 3) : Rim b u (fl d) ↔ u d = 0 := by simp [Rim]
@[simp] theorem front_fh (d : Fin 3) :
    Front b u (fh d) ↔ u d = 0 ∧ ∀ i ≠ d, 1 ≤ u i ∧ u i ≤ b := by simp [Front]
@[simp] theorem front_fl (d : Fin 3) :
    Front b u (fl d) ↔ u d = b + 1 ∧ ∀ i ≠ d, 1 ≤ u i ∧ u i ≤ b := by simp [Front]
@[simp] theorem plane_fh (d : Fin 3) : plane u (fh d) = QF.nx d u := by simp [plane]
@[simp] theorem plane_fl (d : Fin 3) : plane u (fl d) = u := by simp [plane]
@[simp] theorem free_fh (d : Fin 3) : Free b u (fh d) ↔ (d, u) ∈ seams (b + 2) := by simp [Free, free_nx]
@[simp] theorem free_fl (d : Fin 3) : Free b u (fl d) ↔ free (b + 2) d u := by simp [Free]

theorem Front.only (h : Front b u f) (hg : Rim b u g) : g = f.opp := by
  have eq : axis g = axis f := by
    by_contra hne
    have := h.2 _ hne
    unfold Rim at hg
    split at hg <;> omega
  have hv := h.1
  unfold Rim at hg hv
  rw [axis_opp] at hv
  rw [eq] at hg
  have ep : pos g = pos f.opp := by split_ifs at hg hv with h1 h2 <;> first | omega | simp_all
  exact (fac_of g).symm.trans (by rw [eq, ep, ← axis_opp f, fac_of])

theorem Front.unique (h : Front b u f) (h' : Front b u g) : g = f := by
  have := h.only h'.1
  cases g <;> cases f <;> first | rfl | contradiction

theorem Front.no_rim (h : Front b u f) : ¬ Rim b u f := fun h' => by
  have := h.only h'
  cases f <;> contradiction

theorem Front.adj_hi {d : Fin 3} (hb : 0 < b) (h : Front b u (fh d)) :
    QF.nx d u ∈ inner (b + 2) := by
  rw [front_fh] at h
  apply mem_inner.2
  intro i
  by_cases hi : i = d
  · subst i; rw [nx_s]; omega
  · rw [nx_n hi]; have := h.2 i hi; omega

theorem Front.adj_lo {d : Fin 3} (hb : 0 < b) (h : Front b u (fl d)) :
    0 < u d ∧ QF.pv d u ∈ inner (b + 2) := by
  rw [front_fl] at h
  refine ⟨by omega, mem_inner.2 fun i => ?_⟩
  by_cases hi : i = d
  · subst i; rw [pv_s]; omega
  · rw [pv_n hi]; have := h.2 i hi; omega

theorem Front.not_free (h : Front b u f) (hb : 0 < b) : ¬ Free b u f := by
  obtain ⟨d, rfl | rfl⟩ := repr f
  · rw [free_fh, ← free_nx]; exact (interior_not_free (h.adj_hi hb)).1
  · obtain ⟨h1, h2⟩ := h.adj_lo hb
    rw [free_fl, ← nx_pv h1]
    exact (interior_not_free h2).2

theorem Rim.not_free (h : Rim b u f) : ¬ Free b u f := by
  obtain ⟨d, rfl | rfl⟩ := repr f
  · rw [free_fh, ← free_nx]
    exact outer_fixed (Or.inr (by rw [nx_s, (rim_fh d).1 h]))
  · rw [free_fl]; exact outer_fixed (Or.inl ((rim_fl d).1 h))

theorem which_face (hu : u ∈ skin (b + 2)) (f : Face) :
    Rim b u f ∨ Front b u f ∨ Free b u f := by
  by_cases hr : Rim b u f
  · exact Or.inl hr
  by_cases hs : Free b u f
  · exact Or.inr (Or.inr hs)
  refine Or.inr (Or.inl ?_)
  obtain ⟨h1, j, hj⟩ := mem_skin.1 hu
  obtain ⟨d, rfl | rfl⟩ := repr f
  · rw [free_fh, mem_seams] at hs
    dsimp only at hs
    rw [rim_fh] at hr
    have hi : QF.nx d u ∈ inner (b + 2) := by
      by_contra hh
      refine hs ⟨hu, mem_sdiff.2 ⟨mem_cel.2 fun i => ?_, hh⟩⟩
      by_cases h : i = d
      · subst i; rw [nx_s]; have := h1 d; omega
      · rw [nx_n h]; exact h1 i
    have h2 (i) (he : i ≠ d) : 1 ≤ u i ∧ u i ≤ b := by
      have := mem_inner.1 hi i; rw [nx_n he] at this; omega
    refine (front_fh _).2 ⟨?_, h2⟩
    by_cases h : j = d
    · subst j; omega
    · have := h2 j h; omega
  · rw [free_fl, free_iff] at hs
    rw [rim_fl] at hr
    have hi : QF.pv d u ∈ inner (b + 2) := by
      by_contra hh
      refine hs ⟨by omega, mem_sdiff.2 ⟨mem_cel.2 fun i => ?_, hh⟩, hu⟩
      by_cases h : i = d
      · subst i; rw [pv_s]; have := h1 d; omega
      · rw [pv_n h]; exact h1 i
    have h2 (i) (he : i ≠ d) : 1 ≤ u i ∧ u i ≤ b := by
      have := mem_inner.1 hi i; rw [pv_n he] at this; omega
    refine (front_fl _).2 ⟨?_, h2⟩
    by_cases h : j = d
    · subst j; omega
    · have := h2 j h; omega

theorem within (_hm : 0 < m) {l n : ℕ} (hl : l < n) :
    (l : ℤ) * m + m ≤ ((n * m : ℕ) : ℤ) := by
  have := Nat.mul_le_mul_right m hl
  rw [Nat.succ_mul] at this
  exact_mod_cast this

theorem good_old (hu : u ∈ skin (b + 2)) (h1 : Q.L1 = (b + 2) * m) (h2 : Q.L2 = (b + 2) * m)
    (hl : StdPorts Pal P Q lam) (ha : a ∈ old (cell Q m hm z u) lam) :
    Good (cell Q m hm z u) a ∧ Rim b u a.f := by
  obtain ⟨ha, hi⟩ := mem_old.1 ha
  have hg := good_half hl.wf ha (hl.half a ha)
  have hu0 := (mem_skin.1 hu).1 0
  have hu1 := (mem_skin.1 hu).1 1
  have m0 : (0 : ℤ) < m := by exact_mod_cast hm
  have hz (i : Fin 3) : (0 : ℤ) ≤ (u i : ℤ) * m := by positivity
  have h := hg.sub (show Q.x1 ≤ (cell Q m hm z u).x1 by simp [cell, hz])
    (show Q.x2 ≤ (cell Q m hm z u).x2 by simp [cell, hz])
    (by simp only [cell, h1]; linarith [within hm hu0])
    (by simp only [cell, h2]; linarith [within hm hu1]) hi
  refine ⟨h, ?_⟩
  have eq1 (i : Fin 3) (e : (u i : ℤ) * m = 0) : u i = 0 := by
    exact_mod_cast (mul_eq_zero.1 e).resolve_right m0.ne'
  have eq2 (i : Fin 3) (e : (u i : ℤ) * m + m = (((b + 2) * m : ℕ) : ℤ)) : u i = b + 1 := by
    have e' : ((u i : ℤ) + 1) * m = ((b : ℤ) + 2) * m := by push_cast at e; linarith
    have := mul_right_cancel₀ m0.ne' e'
    omega
  have hf := hg.2.2.2.2.2
  have hf' := h.2.2.2.2.2
  generalize a.f = f at hf hf' ⊢
  cases f <;> simp only [cell, h1, h2] at hf hf'
  · exact eq1 0 (by linarith)
  · exact eq2 0 (by linarith)
  · exact eq1 1 (by linarith)
  · exact eq2 1 (by linarith)

#print axioms good_old
#print axioms Front.unique
#print axioms which_face
end FH.QG.SH.B
