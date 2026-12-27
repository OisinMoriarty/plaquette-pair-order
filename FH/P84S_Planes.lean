/-
Pointwise resolution of the half-open time grid in C.11(c).
A tie really does break reversal on unrestricted intervals. Test 3
prevents it in either admitted record, at every dyadic level used there.
-/
import FH.Core
open scoped ENNReal
noncomputable section
namespace FH.P84S

variable {P : Params} {Q Q' : Box} {lam : Record} {H : ℝ≥0∞}
    {j k n : ℕ} {s t : ℝ}

/-- At the first subdivision a point on the cut goes into the upper
half on both sides. This obstructs an unrestricted interval identity. -/
theorem raw_plane (hq : Q'.t0 = s - Q.t0 - Q.len) (hl : Q'.len = Q.len) :
    tplane Q 1 1 ∈ ivlt Q 1 1 ∧ s - tplane Q 1 1 ∉ ivlt Q' 1 0 := by
  norm_num [ivlt, tplane, hq, hl]
  constructor
  · linarith [Q.hlen]
  · intro; linarith

lemma plane_refine (Q : Box) (hj : j ≤ n) (k : ℕ) :
    tplane Q n (2 ^ (n - j) * k) = tplane Q j k := by
  have h : (2 : ℝ) ^ (n - j) * 2 ^ j = 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  unfold tplane
  push_cast
  rw [← h]
  field_simp

theorem separated (ht : test3 P Q lam) (h : t ∈ lam.clock)
    (hj : j ≤ lastLevel P.B Q.s) (hk : k ≤ 2 ^ j) :
    qAp P Q.s ≤ |t - tplane Q j k| := by
  rw [← plane_refine Q hj k]
  exact ht.2 t h _ ((Nat.mul_le_mul_left _ hk).trans_eq (Nat.pow_sub_mul_pow _ hj))

lemma clock_of_admitted (ha : Admitted P H Q lam) {a : Action} (h : a ∈ lam.acts) :
    a.t ∈ lam.clock := by
  have hn : a.kind ≠ .added := fun e => by
    have he : a ∈ lam.added := List.mem_filter.mpr ⟨h, by simp [e]⟩
    rw [ha.2.1] at he
    exact List.not_mem_nil he
  exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨h, by simpa using hn⟩, rfl⟩

/-- No action in any admitted wall record is on any dyadic time plane
of any of its tiles. No hypothesis on the distribution of the clocks. -/
theorem no_plane (ha : Admitted P H Q lam) {a : Action} (h : a ∈ lam.acts)
    (hj : j ≤ lastLevel P.B Q.s) (hk : k ≤ 2 ^ j) :
    a.t ≠ tplane Q j k := by
  have hh := separated ha.2.2.2.2.1 (clock_of_admitted ha h) hj hk
  intro e
  rw [e, sub_self, abs_zero] at hh
  exact not_lt.mpr hh (Real.exp_pos _)

lemma plane_reflect (hq : Q'.t0 = s - Q.t0 - Q.len) (hl : Q'.len = Q.len)
    (hk : k ≤ 2 ^ j) : tplane Q' j (2 ^ j - k) = s - tplane Q j k := by
  unfold tplane
  rw [hq, hl, Nat.cast_sub hk]
  push_cast
  field_simp
  ring

lemma ivlt_reflect (hq : Q'.t0 = s - Q.t0 - Q.len) (hl : Q'.len = Q.len)
    (hk : k < 2 ^ j) (h0 : t ≠ tplane Q j k) (h1 : t ≠ tplane Q j (k+1)) :
    s - t ∈ ivlt Q' j (2 ^ j - (k+1)) ↔ t ∈ ivlt Q j k := by
  unfold ivlt
  rw [Set.mem_Ico, Set.mem_Ico, plane_reflect hq hl hk,
    show 2 ^ j - (k+1) + 1 = 2 ^ j - k by omega, plane_reflect hq hl hk.le]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by linarith, lt_of_le_of_ne (by linarith) h1⟩
  · rintro ⟨a,b⟩
    exact ⟨by linarith, by linarith [lt_of_le_of_ne a (Ne.symm h0)]⟩

/-- Exact half-open tile transport in time, including an affine shift. -/
theorem admitted_ivlt (ha : Admitted P H Q lam) {a : Action} (h : a ∈ lam.acts)
    (hq : Q'.t0 = s - Q.t0 - Q.len) (hl : Q'.len = Q.len)
    (hj : j ≤ lastLevel P.B Q.s) (hk : k < 2 ^ j) :
    s - a.t ∈ ivlt Q' j (2 ^ j - (k+1)) ↔ a.t ∈ ivlt Q j k :=
  ivlt_reflect hq hl hk (no_plane ha h hj hk.le) (no_plane ha h hj hk)

end FH.P84S
#print axioms FH.P84S.raw_plane
#print axioms FH.P84S.separated
#print axioms FH.P84S.no_plane
#print axioms FH.P84S.admitted_ivlt
