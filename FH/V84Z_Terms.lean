/-
V84Z_Terms. Signs and multiplicities of the bare part, and the named terms
of the second, third and fourth coefficient of effJ.
Slots: 0 = a_i (or l_i), 1 = v_x with row f_i, 2 = a_j, 3 = v_y with row f_j.
-/
import FH.V84Z_Law

open MeasureTheory
noncomputable section
namespace FH.V84Z
open Classical Function FH.W13 FH.W13.Slot FH.C86Z
variable {T X E ι : Type} [Fintype T] [Fintype X] [Fintype E] [Fintype ι]

/-- e^W with an arbitrary correction jet; `effJ` is the case of `WJ`. -/
def full (f : T → X → ℂ) (g : ι → E → ℂ) (Φ : Jet (Coord T X E)) : Jet (Coord T X E) :=
  linear (exposure f) + ∑ i, logJ (linear (eventOnly (g i))) + Φ

/-- slots 1, 3 test densities only; slots 0, 2 test events only -/
structure Shape (p : Fin 4 → Coord T X E → ℂ) : Prop where
  ev0 : ∀ t x, p 0 (.inl (t,x)) = 0
  ev2 : ∀ t x, p 2 (.inl (t,x)) = 0
  de1 : ∀ e, p 1 (.inr e) = 0
  de3 : ∀ e, p 3 (.inr e) = 0

/-- density reading of a slot -/
def rd (q : Coord T X E → ℂ) (f : T → X → ℂ) : ℂ := ∑ t, ∑ x, q (.inl (t,x)) * f t x
/-- slope of one event in a slot -/
def sl (q : Coord T X E → ℂ) (g : E → ℂ) : ℂ := ∑ e, q (.inr e) * g e

theorem one_exposure (q : Coord T X E → ℂ) (f : T → X → ℂ) : one q (exposure f) = rd q f := by
  simp [one, rd, exposure, Fintype.sum_sum_type, Fintype.sum_prod_type]

theorem one_event (q : Coord T X E → ℂ) (g : E → ℂ) : one q (eventOnly g) = sl q g := by
  simp [one, sl, eventOnly, Fintype.sum_sum_type]

variable {p : Fin 4 → Coord T X E → ℂ} (hp : Shape p) (f : T → X → ℂ) (g : ι → E → ℂ)
  (Φ : Jet (Coord T X E))
include hp

theorem sl1 (g : E → ℂ) : one (p 1) (eventOnly g) = 0 := by
  rw [one_event]; exact Finset.sum_eq_zero fun e _ => by rw [hp.de1, zero_mul]
theorem sl3 (g : E → ℂ) : one (p 3) (eventOnly g) = 0 := by
  rw [one_event]; exact Finset.sum_eq_zero fun e _ => by rw [hp.de3, zero_mul]
theorem rd0 : one (p 0) (exposure f) = 0 := by
  rw [one_exposure]
  exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun x _ => by rw [hp.ev0, zero_mul]
theorem rd2 : one (p 2) (exposure f) = 0 := by
  rw [one_exposure]
  exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun x _ => by rw [hp.ev2, zero_mul]

/-- The complete table of the blocks. The bare part contributes to the four
singletons and to {a_i,a_j} only, there with a MINUS sign. -/
theorem table :
    blk p (full f g Φ) {0} = ∑ i, sl (p 0) (g i) + blk p Φ {0} ∧
    blk p (full f g Φ) {1} = rd (p 1) f + blk p Φ {1} ∧
    blk p (full f g Φ) {2} = ∑ i, sl (p 2) (g i) + blk p Φ {2} ∧
    blk p (full f g Φ) {3} = rd (p 3) f + blk p Φ {3} ∧
    blk p (full f g Φ) {0,2} = -∑ i, sl (p 0) (g i) * sl (p 2) (g i) + blk p Φ {0,2} ∧
    blk p (full f g Φ) {0,1} = blk p Φ {0,1} ∧ blk p (full f g Φ) {2,3} = blk p Φ {2,3} ∧
    blk p (full f g Φ) {1,3} = blk p Φ {1,3} ∧ blk p (full f g Φ) {0,3} = blk p Φ {0,3} ∧
    blk p (full f g Φ) {1,2} = blk p Φ {1,2} ∧ blk p (full f g Φ) {0,1,2} = blk p Φ {0,1,2} ∧
    blk p (full f g Φ) {0,2,3} = blk p Φ {0,2,3} ∧ blk p (full f g Φ) {0,1,3} = blk p Φ {0,1,3} ∧
    blk p (full f g Φ) {1,2,3} = blk p Φ {1,2,3} ∧
    blk p (full f g Φ) {0,1,2,3} = blk p Φ {0,1,2,3} := by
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
  have z (c : ℂ) : Jet.zeroProbe (Jet.base c : Jet (Coord T X E)) = c := Jet.zeroProbe_base c
  have L (i : Fin 4) : probe (p i) i (linear (exposure f)) = Jet.base (one (p i) (exposure f)) :=
    probe_linear _ _ _
  have b (i : Fin 4) (c : ℂ) := probe_base (α := Coord T X E) (p i) i c
  have k1 (h) := log_off (p 1) 1 (sl1 hp h)
  have k3 (h) := log_off (p 3) 3 (sl3 hp h)
  have c12 := probe_comm (α := Coord T X E) (p 1) (p 2) (show (1:Fin 4) ≠ 2 by decide)
  have k02 (h : E → ℂ) := log_two (p 0) (p 2) (show (0:Fin 4) ≠ 2 by decide) (eventOnly (T := T) (X := X) h)
  have k0 (h : E → ℂ) := log_one (p 0) 0 (eventOnly (T := T) (X := X) h)
  have k2 (h : E → ℂ) := log_one (p 2) 2 (eventOnly (T := T) (X := X) h)
  have bb : (Jet.base 0 : Jet (Coord T X E)) = 0 := map_zero Jet.scalar
  unfold full
  simp only [blk_add, blk_sum]
  unfold blk
  simp only [s1, e01, e02, e03, e12, e13, e23, e012, e013, e023, e123, e4, probes]
  simp only [c12, L, b, k1, k3, k02, k0, k2, z, bb, probe_zero, map_zero, rd0 hp, rd2 hp, one_exposure,
    one_event, Finset.sum_const_zero, Finset.sum_neg_distrib, zero_add, add_zero]
  simp

/-- the eleven joining terms, in the order of `J86D.Join.Parts` -/
def item (p : Fin 4 → Coord T X E → ℂ) (o1 o3 : ℂ) (f : T → X → ℂ) (g : ι → E → ℂ)
    (Φ : Jet (Coord T X E)) : Fin 11 → ℂ :=
  let u := blk p Φ
  let A := ∑ i, sl (p 0) (g i) + u {0}
  let A' := ∑ i, sl (p 2) (g i) + u {2}
  let R := rd (p 1) f + u {1} + o1
  let R' := rd (p 3) f + u {3} + o3
  let AA := -∑ i, sl (p 0) (g i) * sl (p 2) (g i) + u {0,2}
  ![AA * R * R', u {1,3} * A * A', u {0,3} * R * A', u {1,2} * A * R', AA * u {1,3},
    u {0,3} * u {1,2}, u {0,1,2} * R', u {0,2,3} * R, u {0,1,3} * A', u {1,2,3} * A, u {0,1,2,3}]

/-- one pair that is not joined to the other -/
def pairS (q r : Coord T X E → ℂ) (o u0 u1 u01 : ℂ) (f : T → X → ℂ) (g : ι → E → ℂ) : ℂ :=
  (rd r f + u1 + o) * (∑ i, sl q (g i) + u0) + u01

/-- **Fourth coefficient, with offsets d entering as o1, o3.** -/
theorem fourth_terms (o1 o3 : ℂ) :
    HY.p15 (off ![0,o1,0,o3] (blk p (full f g Φ))) =
      pairS (p 0) (p 1) o1 (blk p Φ {0}) (blk p Φ {1}) (blk p Φ {0,1}) f g *
      pairS (p 2) (p 3) o3 (blk p Φ {2}) (blk p Φ {3}) (blk p Φ {2,3}) f g +
        ∑ k, item p o1 o3 f g Φ k := by
  obtain ⟨h0,h1,h2,h3,h02,h01,h23,h13,h03,h12,h012,h023,h013,h123,h4⟩ := table hp f g Φ
  rw [HY.mixed4_split]
  have o1' (i j : Fin 4) : (({i} : Finset (Fin 4)) = {j}) = (i = j) := by simp
  have ns : ∀ S : Finset (Fin 4), 2 ≤ S.card → ∀ i, S ≠ {i} := by
    rintro S h i rfl; simp at h
  have off2 (S : Finset (Fin 4)) (hS : 2 ≤ S.card) (o w) : off o w S = w S := by
    unfold off
    rw [Finset.sum_eq_zero fun i _ => if_neg (ns S hS i), add_zero]
  have offs (i : Fin 4) (o : Fin 4 → ℂ) (w) : off o w {i} = w {i} + o i := by
    unfold off; simp [o1']
  rw [off2 {0,1} (by decide), off2 {2,3} (by decide), off2 {0,2} (by decide), off2 {1,3} (by decide),
    off2 {0,3} (by decide), off2 {1,2} (by decide), off2 {0,1,2} (by decide), off2 {0,2,3} (by decide),
    off2 {0,1,3} (by decide), off2 {1,2,3} (by decide), off2 {0,1,2,3} (by decide), offs, offs, offs, offs,
    h0,h1,h2,h3,h02,h01,h23,h13,h03,h12,h012,h023,h013,h123,h4]
  unfold item pairS
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

/-- **Third coefficient**: slot 2 empty (test function 0, offset 1). -/
theorem third_terms (hz : p 2 = 0) (o1 o3 : ℂ) :
    HY.p15 (off ![0,o1,1,o3] (blk p (full f g Φ))) =
      let u := blk p Φ
      let R := rd (p 1) f + u {1} + o1
      let R' := rd (p 3) f + u {3} + o3
      (∑ i, sl (p 0) (g i)) * R * R' + u {0} * R * R' + (u {0,1} * R' + u {0,3} * R) +
        (∑ i, sl (p 0) (g i) + u {0}) * u {1,3} + u {0,1,3} := by
  have key : off ![0,o1,1,o3] (blk p (full f g Φ)) =
      fun S => off ![0,o1,0,o3] (blk p (full f g Φ)) S + if S = {2} then 1 else 0 := by
    funext S
    unfold off
    simp only [Fin.sum_univ_four]
    simp
    ring
  have pz (A : Jet (Coord T X E)) : probe (p 2) 2 A = 0 := by rw [hz]; ext u; simp [probe]
  have c12 := probe_comm (α := Coord T X E) (p 1) (p 2) (show (1:Fin 4) ≠ 2 by decide)
  have uz : ∀ S ∈ ([{2},{0,2},{2,3},{1,2},{0,1,2},{0,2,3},{1,2,3},{0,1,2,3}] : List (Finset (Fin 4))),
      blk p Φ S = 0 := by
    have h : ∀ S ∈ ([{2},{0,2},{2,3},{1,2},{0,1,2},{0,2,3},{1,2,3},{0,1,2,3}] : List (Finset (Fin 4))),
        (List.finRange 4).filter (· ∈ S) ∈ ([[2],[0,2],[2,3],[1,2],[0,1,2],[0,2,3],[1,2,3],[0,1,2,3]] :
          List (List (Fin 4))) := by decide
    intro S hS
    unfold blk
    have := h S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e|e|e|e|e|e|e|e <;> rw [e] <;>
      simp only [probes, pz, probe_zero, map_zero]
  have s2 : ∀ i, sl (p 2) (g i) = 0 := fun i => by rw [hz]; simp [sl]
  have h4 := fourth_terms hp f g Φ o1 o3
  rw [key]
  have e : ∀ w : Finset (Fin 4) → ℂ, HY.p15 (fun S => w S + if S = {2} then 1 else 0) =
      HY.p15 w + (w {0} * w {1} * w {3} + w {0,1} * w {3} + w {0,3} * w {1} + w {1,3} * w {0} +
        w {0,1,3}) := by
    intro w
    have d : ∀ S : Finset (Fin 4), S ≠ {2} → (if S = {2} then (1:ℂ) else 0) = 0 := fun S h => if_neg h
    unfold HY.p15
    beta_reduce
    rw [d {0} (by decide), d {1} (by decide), d {3} (by decide), d {0,1} (by decide), d {0,2} (by decide),
      d {0,3} (by decide), d {1,2} (by decide), d {1,3} (by decide), d {2,3} (by decide),
      d {0,1,2} (by decide), d {0,1,3} (by decide), d {0,2,3} (by decide), d {1,2,3} (by decide),
      d {0,1,2,3} (by decide), if_pos rfl]
    ring
  rw [e, h4]
  obtain ⟨h0,h1,-,h3,-,h01,-,h13,h03,-,-,-,h013,-,-⟩ := table hp f g Φ
  have ns : ∀ S : Finset (Fin 4), 2 ≤ S.card → ∀ i, S ≠ {i} := by
    rintro S h i rfl; simp at h
  have off2 (S : Finset (Fin 4)) (hS : 2 ≤ S.card) (o w) : off o w S = w S := by
    unfold off
    rw [Finset.sum_eq_zero fun i _ => if_neg (ns S hS i), add_zero]
  have offs (i : Fin 4) (o : Fin 4 → ℂ) (w) : off o w {i} = w {i} + o i := by
    unfold off; simp
  rw [offs, offs, offs, off2 {0,1} (by decide), off2 {0,3} (by decide), off2 {1,3} (by decide),
    off2 {0,1,3} (by decide), h0, h1, h3, h01, h13, h03, h013]
  unfold item pairS
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [uz, s2]
  ring

/-- **Second coefficient** in two density slots; both event slots empty. -/
theorem second_terms (hz : p 0 = 0) (hz2 : p 2 = 0) (o1 o3 : ℂ) :
    HY.p15 (off ![1,o1,1,o3] (blk p (full f g Φ))) =
      (rd (p 1) f + blk p Φ {1} + o1) * (rd (p 3) f + blk p Φ {3} + o3) + blk p Φ {1,3} := by
  have key : off ![1,o1,1,o3] (blk p (full f g Φ)) =
      fun S => off ![0,o1,1,o3] (blk p (full f g Φ)) S + if S = {0} then 1 else 0 := by
    funext S
    unfold off
    simp only [Fin.sum_univ_four]
    simp
    ring
  have pz (A : Jet (Coord T X E)) : probe (p 0) 0 A = 0 := by rw [hz]; ext u; simp [probe]
  have pz2 (A : Jet (Coord T X E)) : probe (p 2) 2 A = 0 := by rw [hz2]; ext u; simp [probe]
  have uz : ∀ S ∈ ([{0},{0,1},{0,3},{0,1,3}] : List (Finset (Fin 4))), blk p Φ S = 0 := by
    have h : ∀ S ∈ ([{0},{0,1},{0,3},{0,1,3}] : List (Finset (Fin 4))),
        (List.finRange 4).filter (· ∈ S) ∈ ([[0],[0,1],[0,3],[0,1,3]] : List (List (Fin 4))) := by decide
    intro S hS
    unfold blk
    have := h S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e|e|e|e <;> rw [e] <;> simp only [probes, pz, map_zero]
  have vz : ∀ S ∈ ([{0,2},{2,3},{1,2},{0,1,2},{0,2,3},{1,2,3},{0,1,2,3}] : List (Finset (Fin 4))),
      blk p (full f g Φ) S = 0 := by
    have h : ∀ S ∈ ([{0,2},{2,3},{1,2},{0,1,2},{0,2,3},{1,2,3},{0,1,2,3}] : List (Finset (Fin 4))),
        (List.finRange 4).filter (· ∈ S) ∈ ([[0,2],[2,3],[1,2],[0,1,2],[0,2,3],[1,2,3],[0,1,2,3]] :
          List (List (Fin 4))) := by decide
    intro S hS
    unfold blk
    have := h S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e|e|e|e|e|e|e <;> rw [e] <;>
      simp only [probes, pz, pz2, probe_zero, map_zero]
  have s0 : ∀ i, sl (p 0) (g i) = 0 := fun i => by rw [hz]; simp [sl]
  have e : ∀ w : Finset (Fin 4) → ℂ, HY.p15 (fun S => w S + if S = {0} then 1 else 0) =
      HY.p15 w + (w {1} * w {2} * w {3} + w {1,2} * w {3} + w {1,3} * w {2} + w {2,3} * w {1} +
        w {1,2,3}) := by
    intro w
    have d : ∀ S : Finset (Fin 4), S ≠ {0} → (if S = {0} then (1:ℂ) else 0) = 0 := fun S h => if_neg h
    unfold HY.p15
    beta_reduce
    rw [d {2} (by decide), d {1} (by decide), d {3} (by decide), d {0,1} (by decide), d {0,2} (by decide),
      d {0,3} (by decide), d {1,2} (by decide), d {1,3} (by decide), d {2,3} (by decide),
      d {0,1,2} (by decide), d {0,1,3} (by decide), d {0,2,3} (by decide), d {1,2,3} (by decide),
      d {0,1,2,3} (by decide), if_pos rfl]
    ring
  rw [key, e, third_terms hp f g Φ hz2]
  obtain ⟨-,h1,h2,h3,-,-,-,h13,-,-,-,-,-,-,-⟩ := table hp f g Φ
  have ns : ∀ S : Finset (Fin 4), 2 ≤ S.card → ∀ i, S ≠ {i} := by
    rintro S h i rfl; simp at h
  have off2 (S : Finset (Fin 4)) (hS : 2 ≤ S.card) (o w) : off o w S = w S := by
    unfold off
    rw [Finset.sum_eq_zero fun i _ => if_neg (ns S hS i), add_zero]
  have offs (i : Fin 4) (o : Fin 4 → ℂ) (w) : off o w {i} = w {i} + o i := by
    unfold off; simp
  have u2 : blk p (full f g Φ) {2} = 0 := by
    unfold blk
    rw [show (List.finRange 4).filter (· ∈ ({2} : Finset (Fin 4))) = [2] by decide]
    simp only [probes, pz2, map_zero]
  rw [offs, offs, offs, off2 {1,2} (by decide), off2 {1,3} (by decide), off2 {2,3} (by decide),
    off2 {1,2,3} (by decide), h1, h3, h13, u2]
  simp [uz, vz, s0]

end FH.V84Z
#print axioms FH.V84Z.table
#print axioms FH.V84Z.fourth_terms
#print axioms FH.V84Z.third_terms
#print axioms FH.V84Z.second_terms
