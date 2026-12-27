/-
Charge differences of nonzero matrix entries. In a product a contributing
intermediate state must exist, so its two charge differences telescope.
Signs and cancellation in a sum require no positivity assumption.
-/
import FH.C86F_Flow

open Matrix FH.HI FH.HR FH.P FH.PA FH.R6
noncomputable section
namespace FH.C86F
set_option linter.unusedSectionVars false

variable {I V : Type} [Fintype I] [DecidableEq I]

/-- A precise sitewise grading in the given basis. -/
def Shift (q : I → V → ℤ) (z : V → ℤ) (A : Matrix I I ℂ) : Prop :=
  ∀ i j, A i j ≠ 0 → ∀ x, q i x - q j x = z x

/-- Add the two layer charges site by site. -/
def doubled (q : I → V → ℤ) (p : I × I) (x : V) := q p.1 x + q p.2 x

variable {q : I → V → ℤ} {z w : V → ℤ} {A B : Matrix I I ℂ}

lemma Shift.one : Shift q 0 (1 : Matrix I I ℂ) := by
  intro i j h x
  have hij : i = j := by by_contra n; exact h (one_apply_ne n)
  rw [hij, sub_self]; rfl

lemma Shift.zero : Shift q z (0 : Matrix I I ℂ) := fun _ _ h => (h rfl).elim

lemma Shift.add (h : Shift q z A) (k : Shift q z B) : Shift q z (A + B) := by
  intro i j hn
  by_cases e : A i j = 0
  · exact k i j fun e' => hn (by rw [Matrix.add_apply, e, e', add_zero])
  · exact h i j e

lemma Shift.smul (c : ℂ) (h : Shift q z A) : Shift q z (c • A) :=
  fun i j hn => h i j fun e => hn (by rw [Matrix.smul_apply, e, smul_zero])

lemma Shift.neg (h : Shift q z A) : Shift q z (-A) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma Shift.sub (h : Shift q z A) (k : Shift q z B) : Shift q z (A - B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Shift.sum {T : Type*} (u : Finset T) {M : T → Matrix I I ℂ}
    (h : ∀ t, Shift q z (M t)) : Shift q z (∑ t ∈ u, M t) := by
  intro i j hn
  rw [Matrix.sum_apply] at hn
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact h t i j ht

lemma Shift.star (h : Shift q z A) : Shift q (-z) Aᴴ := by
  intro i j hn x
  rw [Pi.neg_apply, ← h j i (fun e => hn (by rw [conjTranspose_apply, e, star_zero])), neg_sub]

lemma Shift.mul (h : Shift q z A) (k : Shift q w B) : Shift q (z + w) (A * B) := by
  intro i j hn x
  rw [mul_apply] at hn
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Pi.add_apply, ← h i m (left_ne_zero_of_mul hm), ← k m j (right_ne_zero_of_mul hm)]
  ring

lemma Shift.left (h : Shift q z A) (k : Shift q 0 B) : Shift q z (B * A) := by
  simpa only [zero_add] using k.mul h

lemma Shift.right (h : Shift q z A) (k : Shift q 0 B) : Shift q z (A * B) := by
  simpa only [add_zero] using h.mul k

lemma Shift.fcal (h : Shift q 0 A) (g : ℝ → ℂ) : Shift q 0 (HI.fcal A g) := by
  intro i j hn x
  have hd : CD (fun k => (q k x : ℂ)) A := CD.of_entry fun a b hab => by
    exact_mod_cast sub_eq_zero.mp (h a b hab x)
  have he : q i x = q j x := by exact_mod_cast (hd.fcal g).entry hn
  rw [he, sub_self]; rfl

lemma Shift.first (h : Shift q z A) : Shift (doubled q) z (l1 A) := by
  intro i j hn x
  change A i.1 j.1 * (1 : Matrix I I ℂ) i.2 j.2 ≠ 0 at hn
  have e : i.2 = j.2 := by by_contra ne; exact right_ne_zero_of_mul hn (one_apply_ne ne)
  unfold doubled
  rw [e, ← h i.1 j.1 (left_ne_zero_of_mul hn) x]
  ring

lemma Shift.second (h : Shift q z A) : Shift (doubled q) z (l2 A) := by
  intro i j hn x
  change (1 : Matrix I I ℂ) i.1 j.1 * A i.2 j.2 ≠ 0 at hn
  have e : i.1 = j.1 := by by_contra ne; exact left_ne_zero_of_mul hn (one_apply_ne ne)
  unfold doubled
  rw [e, ← h i.2 j.2 (right_ne_zero_of_mul hn) x]
  ring

lemma Shift.both (h : Shift q z A) : Shift (doubled q) z (two A) := h.first.add h.second

section moves
variable {s : FHG.Shape} {X Y : Finset s.V} {d k : ℕ} {r : I → s.V → ℤ} {f : s.V → ℤ}

/-- Each nonzero entry has a witness, allowed to depend on both endpoints. -/
def Moves (q : I → s.V → ℤ) (X : Finset s.V) (d : ℕ) (A : Matrix I I ℂ) : Prop :=
  ∀ i j, A i j ≠ 0 → FW X d (fun x => q i x - q j x)

lemma Shift.moves (h : Shift r f A) (hf : FW X d f) : Moves r X d A :=
  fun i j hn => hf.congr fun x => (h i j hn x).symm

lemma Shift.still (h : Shift r 0 A) : Moves r X d A := h.moves (.zero fun _ => rfl)

lemma Moves.zero : Moves r X d (0 : Matrix I I ℂ) := Shift.zero.still

lemma Moves.add (h : Moves r X d A) (k : Moves r X d B) : Moves r X d (A + B) := by
  intro i j hn
  by_cases e : A i j = 0
  · exact k i j fun e' => hn (by rw [Matrix.add_apply, e, e', add_zero])
  · exact h i j e

lemma Moves.smul (c : ℂ) (h : Moves r X d A) : Moves r X d (c • A) :=
  fun i j hn => h i j fun e => hn (by rw [Matrix.smul_apply, e, smul_zero])

lemma Moves.neg (h : Moves r X d A) : Moves r X d (-A) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma Moves.sub (h : Moves r X d A) (k : Moves r X d B) : Moves r X d (A - B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Moves.star (h : Moves r X d A) : Moves r X d Aᴴ := by
  intro i j hn
  exact (h j i (fun e => hn (by rw [conjTranspose_apply, e, star_zero]))).neg.congr
    fun _ => neg_sub _ _

lemma Moves.mul (h : Moves r X d A) (h' : Moves r Y k B) :
    Moves r (X ∪ Y) (d + k) (A * B) := by
  intro i j hn
  rw [mul_apply] at hn
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ((h i m (left_ne_zero_of_mul hm)).add (h' m j (right_ne_zero_of_mul hm))).congr
    fun _ => sub_add_sub_cancel _ _ _

lemma Moves.left (h : Moves r X d A) (h' : Shift r 0 B) : Moves r X d (B * A) := by
  simpa only [Finset.union_self, zero_add] using (h'.still (X := X) (d := 0)).mul h

lemma Moves.right (h : Moves r X d A) (h' : Shift r 0 B) : Moves r X d (A * B) := by
  simpa only [Finset.union_self, add_zero] using h.mul (h'.still (X := X) (d := 0))

lemma Moves.sandwich (h : Moves r X d A) (h' : Shift r 0 B) : Moves r X d (B * A * B) :=
  (h.left h').right h'

lemma Moves.first (h : Moves r X d A) : Moves (doubled r) X d (l1 A) := by
  intro i j hn
  change A i.1 j.1 * (1 : Matrix I I ℂ) i.2 j.2 ≠ 0 at hn
  have e : i.2 = j.2 := by by_contra ne; exact right_ne_zero_of_mul hn (one_apply_ne ne)
  exact (h i.1 j.1 (left_ne_zero_of_mul hn)).congr fun x => by unfold doubled; rw [e]; ring

lemma Moves.second (h : Moves r X d A) : Moves (doubled r) X d (l2 A) := by
  intro i j hn
  change (1 : Matrix I I ℂ) i.1 j.1 * A i.2 j.2 ≠ 0 at hn
  have e : i.1 = j.1 := by by_contra ne; exact left_ne_zero_of_mul hn (one_apply_ne ne)
  exact (h i.2 j.2 (right_ne_zero_of_mul hn)).congr fun x => by unfold doubled; rw [e]; ring

lemma Moves.both (h : Moves r X d A) : Moves (doubled r) X d (two A) := h.first.add h.second

end moves
end FH.C86F

#print axioms FH.C86F.Shift.one
#print axioms FH.C86F.Shift.zero
#print axioms FH.C86F.Shift.add
#print axioms FH.C86F.Shift.smul
#print axioms FH.C86F.Shift.neg
#print axioms FH.C86F.Shift.sub
#print axioms FH.C86F.Shift.sum
#print axioms FH.C86F.Shift.star
#print axioms FH.C86F.Shift.mul
#print axioms FH.C86F.Shift.left
#print axioms FH.C86F.Shift.right
#print axioms FH.C86F.Shift.fcal
#print axioms FH.C86F.Shift.first
#print axioms FH.C86F.Shift.second
#print axioms FH.C86F.Shift.both
#print axioms FH.C86F.Shift.moves
#print axioms FH.C86F.Shift.still
#print axioms FH.C86F.Moves.zero
#print axioms FH.C86F.Moves.add
#print axioms FH.C86F.Moves.smul
#print axioms FH.C86F.Moves.neg
#print axioms FH.C86F.Moves.sub
#print axioms FH.C86F.Moves.star
#print axioms FH.C86F.Moves.mul
#print axioms FH.C86F.Moves.left
#print axioms FH.C86F.Moves.right
#print axioms FH.C86F.Moves.sandwich
#print axioms FH.C86F.Moves.first
#print axioms FH.C86F.Moves.second
#print axioms FH.C86F.Moves.both
