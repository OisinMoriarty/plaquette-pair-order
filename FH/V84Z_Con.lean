/-
V84Z_Con. Contraction of the four slots of a jet with test functions and
offsets, and the set partition formulas for e^W in the jet algebra.
Slot i carries the functional  Σ_a p_i(a) ∂_a + o_i.
-/
import FH.C86Z_Shift
import FH.C86Z_Linear
import FH.C86Z_Exp
import FH.HY_H13a

noncomputable section
namespace FH.V84Z
open Classical Function FH.W13 FH.W13.Slot FH.C86Z
variable {α : Type} [Fintype α]

theorem probe_hit (p : α → ℂ) (i : Fin 4) (A : Jet α) :
    probe p i A = ∑ a, Jet.base (p a) * hit (fun _ : Unit => a) i A := by
  ext u
  rw [Jet.sum_cf]
  by_cases h : u i = none
  · simp [probe, h, Jet.base_mul]
  · simp [probe, h, Jet.base_mul]

theorem probe_add (p : α → ℂ) (i : Fin 4) (A B : Jet α) :
    probe p i (A + B) = probe p i A + probe p i B := by
  ext u
  by_cases h : u i = none <;> simp [probe, h, mul_add, Finset.sum_add_distrib]

theorem probe_mul (p : α → ℂ) (i : Fin 4) (A B : Jet α) :
    probe p i (A * B) = blank i A * probe p i B + probe p i A * blank i B := by
  simp only [probe_hit, hit_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem probe_exp (p : α → ℂ) (i : Fin 4) (A : Jet α) :
    probe p i (expJ A) = blank i (expJ A) * probe p i A := by
  simp only [probe_hit, hit_expJ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem probe_blank (p : α → ℂ) {i j : Fin 4} (h : i ≠ j) (A : Jet α) :
    probe p i (blank j A) = blank j (probe p i A) := by
  ext u
  by_cases hi : u i = none <;> by_cases hj : u j = none <;>
    simp [probe, hi, hj, update_of_ne h.symm]

theorem blank_probe (p : α → ℂ) (i : Fin 4) (A : Jet α) : blank i (probe p i A) = probe p i A := by
  ext u
  by_cases hi : u i = none <;> simp [probe, hi]

theorem zero_blank (i : Fin 4) (A : Jet α) : Jet.zeroProbe (blank i A) = Jet.zeroProbe A := by
  change (blank i A) vacant = A vacant
  rw [blank_apply, if_pos (show (vacant : Slot α) i = none from rfl)]

/-- one slot: test function p, offset o -/
def leg (p : α → ℂ) (o : ℂ) (i : Fin 4) (A : Jet α) : Jet α := probe p i A + Jet.base o * blank i A

/-- all four slots -/
def con (p : Fin 4 → α → ℂ) (o : Fin 4 → ℂ) (A : Jet α) : ℂ :=
  Jet.zeroProbe (leg (p 0) (o 0) 0 (leg (p 1) (o 1) 1 (leg (p 2) (o 2) 2 (leg (p 3) (o 3) 3 A))))

/-- coefficient functional of one slot -/
def coef (p : α → ℂ) (o : ℂ) : Option α → ℂ
  | none => o
  | some a => p a

theorem leg_apply (p : α → ℂ) (o : ℂ) (i : Fin 4) (A : Jet α) (u : Slot α) :
    leg p o i A u = if u i = none then ∑ b, coef p o b * A (update u i b) else 0 := by
  unfold leg
  rw [Jet.add_cf, Jet.base_mul, blank_apply]
  by_cases h : u i = none
  · have e : update u i none = u := by rw [← h, update_eq_self]
    simp [probe, h, Fintype.sum_option, coef, e, add_comm]
  · simp [probe, h]

def quad (β : Type) : (β × β × β × β) ≃ (Fin 4 → β) where
  toFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

/-- **The contraction is a pairing with the coefficients.** An empty slot
is paired with the offset. -/
theorem con_eq (p : Fin 4 → α → ℂ) (o : Fin 4 → ℂ) (A : Jet α) :
    con p o A = ∑ u : Slot α, (∏ i, coef (p i) (o i) (u i)) * A u := by
  rw [← (quad (Option α)).sum_comp]
  simp only [Fintype.sum_prod_type]
  change leg _ _ _ _ vacant = _
  rw [leg_apply, if_pos (show (vacant : Slot α) 0 = none from rfl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [leg_apply, if_pos (by simp [vacant]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [leg_apply, if_pos (by simp [vacant]), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [leg_apply, if_pos (by simp [vacant]), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e : update (update (update (update (vacant : Slot α) 0 a) 1 b) 2 c) 3 d = ![a,b,c,d] := by
    funext i; fin_cases i <;> simp [update]
  rw [e, Fin.prod_univ_four]
  change _ = coef (p 0) (o 0) a * coef (p 1) (o 1) b * coef (p 2) (o 2) c * coef (p 3) (o 3) d * A ![a,b,c,d]
  ring

/-- The error of a contraction, from the jet mass alone. -/
theorem con_bound (p : Fin 4 → α → ℂ) (o : Fin 4 → ℂ) {M : Fin 4 → ℝ} (hp : ∀ i a, ‖p i a‖ ≤ M i) (ho : ∀ i, ‖o i‖ ≤ M i) (A : Jet α) :
    ‖con p o A‖ ≤ (∏ i, M i) * A.mass := by
  rw [con_eq, Jet.mass, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_)
    (norm_nonneg _)
  cases u i with
  | none => exact ho i
  | some a => exact hp i a

theorem con_sub (p : Fin 4 → α → ℂ) (o : Fin 4 → ℂ) (A B : Jet α) :
    con p o (A - B) = con p o A - con p o B := by
  simp only [con_eq, Jet.sub_cf, mul_sub, Finset.sum_sub_distrib]

/-- w_S: the mixed derivative of X in the slots S, contracted. -/
def blk (p : Fin 4 → α → ℂ) (X : Jet α) (S : Finset (Fin 4)) : ℂ :=
  Jet.zeroProbe (probes p X ((List.finRange 4).filter (· ∈ S)))

/-- w with the offsets added to the singletons -/
def off (o : Fin 4 → ℂ) (w : Finset (Fin 4) → ℂ) (S : Finset (Fin 4)) : ℂ :=
  w S + ∑ i, if S = {i} then o i else 0

theorem zero_exp (X : Jet α) : Jet.zeroProbe (expJ X) = Complex.exp (Jet.zeroProbe X) := by
  simp

set_option maxHeartbeats 2000000 in
/-- **Fifteen partitions, offsets included.** An offset joins the singleton
of its slot and nothing else. -/
theorem con_exp (p : Fin 4 → α → ℂ) (o : Fin 4 → ℂ) (X : Jet α) :
    con p o (expJ X) = Complex.exp (Jet.zeroProbe X) * HY.p15 (off o (blk p X)) := by
  have s1 : ∀ i : Fin 4, (List.finRange 4).filter (· ∈ ({i} : Finset (Fin 4))) = [i] := by decide
  have e01 : (List.finRange 4).filter (· ∈ ({0,1} : Finset (Fin 4))) = [0,1] := by decide
  have e02 : (List.finRange 4).filter (· ∈ ({0,2} : Finset (Fin 4))) = [0,2] := by decide
  have e03 : (List.finRange 4).filter (· ∈ ({0,3} : Finset (Fin 4))) = [0,3] := by decide
  have e12 : (List.finRange 4).filter (· ∈ ({1,2} : Finset (Fin 4))) = [1,2] := by decide
  have e13 : (List.finRange 4).filter (· ∈ ({1,3} : Finset (Fin 4))) = [1,3] := by decide
  have e23 : (List.finRange 4).filter (· ∈ ({2,3} : Finset (Fin 4))) = [2,3] := by decide
  have e012 : (List.finRange 4).filter (· ∈ ({0,1,2} : Finset (Fin 4))) = [0,1,2] := by decide
  have e013 : (List.finRange 4).filter (· ∈ ({0,1,3} : Finset (Fin 4))) = [0,1,3] := by decide
  have e023 : (List.finRange 4).filter (· ∈ ({0,2,3} : Finset (Fin 4))) = [0,2,3] := by decide
  have e123 : (List.finRange 4).filter (· ∈ ({1,2,3} : Finset (Fin 4))) = [1,2,3] := by decide
  have e4 : (List.finRange 4).filter (· ∈ ({0,1,2,3} : Finset (Fin 4))) = [0,1,2,3] := by decide
  have z (c : ℂ) : Jet.zeroProbe (Jet.base c : Jet α) = c := Jet.zeroProbe_base c
  have pb (q : α → ℂ) (i : Fin 4) (c : ℂ) : probe q i (Jet.base c : Jet α) = 0 := by
    rw [probe_hit]; simp
  unfold con leg HY.p15 off blk
  simp only [s1, e01, e02, e03, e12, e13, e23, e012, e013, e023, e123, e4, probes]
  simp only [probe_add, probe_mul, probe_exp, pb, map_add, map_mul, blank_base, zero_blank, z, zero_exp,
    probe_blank _ (show (0:Fin 4) ≠ 1 by decide), probe_blank _ (show (0:Fin 4) ≠ 2 by decide),
    probe_blank _ (show (0:Fin 4) ≠ 3 by decide), probe_blank _ (show (1:Fin 4) ≠ 2 by decide),
    probe_blank _ (show (1:Fin 4) ≠ 3 by decide), probe_blank _ (show (2:Fin 4) ≠ 3 by decide),
    zero_mul, add_zero]
  simp [Fin.sum_univ_four, show ∀ i : Fin 4, ∀ j, (({i} : Finset (Fin 4)) = {j}) = (i = j) from
      fun i j => by simp,
    show ∀ i : Fin 4, (({0,1} : Finset (Fin 4)) = {i}) = False by decide,
    show ∀ i : Fin 4, (({0,2} : Finset (Fin 4)) = {i}) = False by decide,
    show ∀ i : Fin 4, (({0,3} : Finset (Fin 4)) = {i}) = False by decide,
    show ∀ i : Fin 4, (({1,2} : Finset (Fin 4)) = {i}) = False by decide,
    show ∀ i : Fin 4, (({1,3} : Finset (Fin 4)) = {i}) = False by decide,
    show ∀ i : Fin 4, (({2,3} : Finset (Fin 4)) = {i}) = False by decide,
    show ∀ i : Fin 4, (({0,1,2} : Finset (Fin 4)) = {i}) = False by decide,
    show ∀ i : Fin 4, (({0,1,3} : Finset (Fin 4)) = {i}) = False by decide,
    show ∀ i : Fin 4, (({0,2,3} : Finset (Fin 4)) = {i}) = False by decide,
    show ∀ i : Fin 4, (({1,2,3} : Finset (Fin 4)) = {i}) = False by decide,
    show ∀ i : Fin 4, (({0,1,2,3} : Finset (Fin 4)) = {i}) = False by decide]
  ring

end FH.V84Z
#print axioms FH.V84Z.con_eq
#print axioms FH.V84Z.con_bound
#print axioms FH.V84Z.con_exp
