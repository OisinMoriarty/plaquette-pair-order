/-
H.4, marked visits. A nonzero, source-free PA.Lt entry has both integer
spin witnesses and a real current on its actual bonds. Failures retain
their own charge. Summing currents against a gradient needs no smoothness.
-/
import FH.C86F_Series

open Matrix FH.HI FH.P FH.PA FH.R6
noncomputable section
namespace FH.C86F

variable {D : Local} {s : FHG.Shape} {b : SBas D} {l : Lt s} {β α : s.V → b.Λ}
  {ε : ℝ} {hor : Bool}

/-- All eight constructors of PA.Lt. Only the charge-changing pin is
excluded. This also treats the crossed term before multiplying by a. -/
theorem mat_moves (a : Option Bool) (hD : D.Good) (ε : ℝ) (hor : Bool)
    (l : Lt s) (hl : l.src = 0) :
    Moves (doubled (occupation a)) (l.X D) l.deg (l.mat D ε hor) := by
  rcases l with p | p | e | p | p | p | p | p
  · exact ((Wh_moves a p).sandwich (local_QX a hD _)).both.smul _
  · have h := A2_moves a hD p.1 p.2
    unfold Assigned at h
    exact (h.sandwich (local_QX a hD _)).both.smul _
  · have h : Shift (occupation a) 0
        ((D.v0 : ℂ) • (1 : M1 s) + (D.f : ℂ) • (qq (bfs e) + qq (bsn e))) :=
      (Shift.one.smul _).add (((local_qq a (bfs e)).add (local_qq a (bsn e))).smul _)
    exact (h.still.sandwich (local_QX a hD (Xe s e))).both.smul _
  · have h : Moves (occupation a) (Xe s p.1) 2
        (if p.2 then ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s)
          else ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1))ᴴ) := by
      have m := (pair_transfer a hD (bsn p.1) (bfs p.1)).moves (pair_FW p.1 a)
      split
      · exact m
      · exact m.star
    have pr := local_PX a hD (Xe s p.1)
    exact ((h.first.right (Shift.one.sub pr.second)).add
      (h.second.right (Shift.one.sub pr.first))).smul _
  · have h := (crossed_transfer a hD (bsn p.1) (bfs p.1)).moves (pair_FW p.1 a)
    show Moves _ (Xe s p.1) 2 (if p.1.1.2 = hor then _ else _)
    split_ifs
    · exact h.sandwich (local_QQ a hD _)
    · exact h.star.neg.sandwich (local_QQ a hD _)
    · exact .zero
  · change (if p.2 then (1 : ℤ) else -1) = 0 at hl
    split at hl <;> omega
  · have h := series_one a hD p.1 p.2.1 p.2.2
    unfold Assigned at h
    show Moves _ _ _ (if _ then _ else (0 : M2 s))
    split
    · exact h.both.smul _
    · exact .zero
  · have h := series_two a hD p.1 p.2
    unfold Assigned at h
    show Moves _ _ _ (if _ then (0 : M2 s) else _)
    split
    · exact .zero
    · exact h.both.smul _

/-- Nonzero components on the two sides of a nonzero matrix entry.
A site basis need not diagonalise the two layers separately. -/
theorem sit_witness {A : M2 s} (hn : sit b s A β α ≠ 0) :
    ∃ p q, Um b s β p ≠ 0 ∧ A p q ≠ 0 ∧ Um b s α q ≠ 0 := by
  unfold sit at hn
  rw [mul_apply] at hn
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h := left_ne_zero_of_mul hq
  rw [mul_apply] at h
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨p, q, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp, fun e => ?_⟩
  exact right_ne_zero_of_mul hq (by rw [conjTranspose_apply, e, star_zero])

def labelCount (a : Option Bool) (b : SBas D) (i : b.Λ) :=
  species a true * b.nu' i + species a false * b.nd' i

lemma basis_count (a : Option Bool) {p} (h : Um b s β p ≠ 0) (x : s.V) :
    labelCount a b (β x) = doubled (occupation a) p x - 2 * pairUnits a := by
  unfold Um at h
  have hu := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (star_ne_zero.mp h)) x
    (Finset.mem_univ x)
  unfold labelCount doubled occupation electrons pairUnits
  rw [← b.hnu _ _ hu, ← b.hnd _ _ hu]
  ring

theorem site_moves (a : Option Bool) (hD : D.Good) (hl : l.src = 0)
    (hn : sit b s (l.mat D ε hor) β α ≠ 0) :
    FW (l.X D) l.deg (fun x => labelCount a b (β x) - labelCount a b (α x)) := by
  obtain ⟨p,q,hp,hm,hq⟩ := sit_witness hn
  exact (mat_moves a hD ε hor l hl p q hm).congr fun x => by
    rw [basis_count a hp, basis_count a hq]
    ring

theorem spins_FW (hD : D.Good) (hl : l.src = 0)
    (hn : sit b s (l.mat D ε hor) β α ≠ 0) :
    FW (l.X D) l.deg (fun x => b.nu' (β x) - b.nu' (α x)) ∧
    FW (l.X D) l.deg (fun x => b.nd' (β x) - b.nd' (α x)) := by
  constructor
  · simpa [labelCount, species] using site_moves (some true) hD hl hn
  · simpa [labelCount, species] using site_moves (some false) hD hl hn

theorem combined_FW (hD : D.Good) (hl : l.src = 0)
    (hn : sit b s (l.mat D ε hor) β α ≠ 0) :
    FW (l.X D) l.deg (delta b β α) := by
  exact (site_moves none hD hl hn).congr fun x => by simp [delta, labelCount, species]

theorem current_support (hD : D.Good) (hl : l.src = 0)
    (hn : sit b s (l.mat D ε hor) β α ≠ 0) (e : Bd s)
    (he : current b l β α e ≠ 0) : bfs e ∈ l.X D ∧ bsn e ∈ l.X D :=
  (current_of_FW (combined_FW hD hl hn)).1 e he

/-- A single electron counts as half a pair. The stronger d/2 estimate
uses the same budget for the sum of both counts. -/
theorem current_half_mass (hD : D.Good) (hl : l.src = 0)
    (hn : sit b s (l.mat D ε hor) β α ≠ 0) :
    ∑ e, |current b l β α e| ≤ (l.deg : ℝ) / 2 :=
  (current_of_FW (combined_FW hD hl hn)).2.1

theorem current_mass (hD : D.Good) (hl : l.src = 0)
    (hn : sit b s (l.mat D ε hor) β α ≠ 0) :
    ∑ e, |current b l β α e| ≤ (l.deg : ℝ) :=
  (current_half_mass hD hl hn).trans (half_le_self (Nat.cast_nonneg _))

theorem current_div (hD : D.Good) (hl : l.src = 0)
    (hn : sit b s (l.mat D ε hor) β α ≠ 0) (x : s.V) :
    divJ (current b l β α) x = b.q (β x) - b.q (α x) :=
  (current_of_FW (combined_FW hD hl hn)).2.2 x

theorem current_row (hD : D.Good) (hl : l.src = 0)
    (hn : sit b s (l.mat D ε hor) β α ≠ 0) (g : s.V → ℝ) :
    ∑ x, g x * (b.q (β x) - b.q (α x)) =
      ∑ e, (g (bsn e) - g (bfs e)) * current b l β α e := by
  rw [← divJ_row]
  exact Finset.sum_congr rfl fun x _ => by rw [current_div hD hl hn x]

theorem current_total (hD : D.Good) (hl : l.src = 0)
    (hn : sit b s (l.mat D ε hor) β α ≠ 0) :
    ∑ x, b.q (β x) = ∑ x, b.q (α x) := by
  have h := current_row hD hl hn (fun _ => 1)
  simpa [Finset.sum_sub_distrib, sub_eq_zero] using h

/-- A coefficient identity even for a vanishing entry. -/
theorem current_weighted (hD : D.Good) (hl : l.src = 0)
    (g : s.V → ℝ) (b : SBas D) (β α : s.V → b.Λ) (ε : ℝ) (hor : Bool) :
    sit b s (l.mat D ε hor) β α * ((∑ x, g x * (b.q (β x) - b.q (α x)) : ℝ) : ℂ) =
    sit b s (l.mat D ε hor) β α *
      ((∑ e, (g (bsn e) - g (bfs e)) * current b l β α e : ℝ) : ℂ) := by
  by_cases hn : sit b s (l.mat D ε hor) β α = 0
  · simp [hn]
  · rw [current_row hD hl hn g]

end FH.C86F

#print axioms FH.C86F.mat_moves
#print axioms FH.C86F.sit_witness
#print axioms FH.C86F.basis_count
#print axioms FH.C86F.site_moves
#print axioms FH.C86F.spins_FW
#print axioms FH.C86F.combined_FW
#print axioms FH.C86F.current_support
#print axioms FH.C86F.current_half_mass
#print axioms FH.C86F.current_mass
#print axioms FH.C86F.current_div
#print axioms FH.C86F.current_row
#print axioms FH.C86F.current_total
#print axioms FH.C86F.current_weighted
