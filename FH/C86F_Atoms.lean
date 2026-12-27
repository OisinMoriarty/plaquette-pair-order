/-
Elementary one-electron and pair changes of the actual occupation matrices.
Track up, down, and total electron number using the same algebra. For total
electron number each hop costs one, while a pair transfer costs two.
-/
import FH.C86F_Grading
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA FH.R6
noncomputable section
namespace FH.C86F
set_option linter.unusedSectionVars false

/-- `none` counts both spins, `some σ` counts exactly spin σ. -/
def species (a : Option Bool) (σ : Bool) : ℤ := if a = none ∨ a = some σ then 1 else 0
def pairUnits (a : Option Bool) : ℤ := species a true + species a false
def electrons (a : Option Bool) (v : Loc) : ℤ :=
  species a true * nup v + species a false * ndn v

variable {S : Type} [Fintype S] [DecidableEq S] {D : Local}
def occupation (a : Option Bool) (v : S → Loc) (x : S) := electrons a (v x)
def point (x : S) (k : ℤ) (y : S) := if y = x then k else 0

variable (a : Option Bool) (o : S → ℕ)

/-- The Jordan-Wigner string is diagonal. Only the occupied mode can change. -/
theorem annihilator_shift (x : S) (m : LMode) :
    Shift (occupation a) (-point x (species a m.2)) (cOp o x m) := by
  intro i j hn y
  rw [cOp_entry] at hn
  have h : j x m = true ∧ i = FH.HR.rem j x m := by by_contra he; exact hn (if_neg he)
  rw [h.2]
  unfold FH.HR.rem occupation point
  rw [Pi.neg_apply]
  by_cases e : y = x
  · subst y
    rw [Function.update_self, if_pos rfl]
    have hu := nup_upd (j x) m.1 m.2 h.1
    have hd := ndn_upd (j x) m.1 m.2 h.1
    unfold electrons
    rw [hu, hd]
    rcases m with ⟨r, σ⟩
    cases σ <;> simp <;> ring
  · rw [Function.update_of_ne e, if_neg e, sub_self, neg_zero]

theorem hop_shift (x y : S) (i j : ZMod 4) (σ : Bool) :
    Shift (occupation a) (point x (species a σ) - point y (species a σ))
      ((cOp o x (i,σ))ᴴ * cOp o y (j,σ)) := by
  simpa only [neg_neg, sub_eq_add_neg] using
    (annihilator_shift a o x (i,σ)).star.mul (annihilator_shift a o y (j,σ))

theorem local_hop (x : S) (i j : ZMod 4) (σ : Bool) :
    Shift (occupation a) 0 ((cOp o x (i,σ))ᴴ * cOp o x (j,σ)) := by
  simpa only [sub_self] using hop_shift a o x x i j σ

theorem local_raw (x : S) : Shift (occupation a) 0 (hRaw o x) := by
  unfold hRaw
  refine Shift.add (.neg (.sum _ fun i => .sum _ fun σ => .add (local_hop a o x i _ σ) ?_)) ?_
  · simpa only [neg_zero] using (local_hop a o x i (i+1) σ).star
  · exact .smul _ (.sum _ fun i => (local_hop a o x i i true).right (local_hop a o x i i false))

theorem local_diagonal (x : S) (f : Loc → ℂ) :
    Shift (occupation a) 0 (emb x (diagonal f)) := by
  intro i j hn y
  rw [emb_entry] at hn
  split at hn
  next h =>
    have e : i x = j x := by by_contra he; exact hn (diagonal_apply_ne _ he)
    have ey : i y = j y := by by_cases hy : y = x; rwa [hy]; exact h y hy
    unfold occupation
    rw [ey, sub_self]; rfl
  next => exact (hn rfl).elim

theorem local_hx (x : S) : Shift (occupation a) 0 (D.hx o x) :=
  ((local_raw a o x).sub (Shift.one.smul _)).sub ((local_diagonal a x _).smul _)

theorem local_RX (X : Finset S) : Shift (occupation a) 0 (D.RX o X) :=
  (Shift.sum X fun x => local_hx a o x).fcal _

theorem local_qq (x : S) : Shift (occupation a) 0 (qq x) := local_diagonal a x _

variable (hD : D.Good)
include hD

theorem local_PX (X : Finset S) : Shift (occupation a) 0 (D.PX X) := by
  intro i j hn x
  unfold Local.PX prodEmb at hn
  have h := Finset.prod_ne_zero_iff.mp hn x (Finset.mem_univ _)
  have he : nup (i x) = nup (j x) ∧ ndn (i x) = ndn (j x) := by
    dsimp only at h
    split at h
    · exact p_num hD _ _ h
    · exact one_num _ _ h
  unfold occupation electrons
  rw [he.1, he.2, sub_self]; rfl

theorem local_QX (X : Finset S) : Shift (occupation a) 0 (D.QX X) :=
  Shift.one.sub (local_PX a hD X)

theorem pair_shift (x : S) :
    Shift (occupation a) (-point x (pairUnits a)) (D.bF x) := by
  intro i j hn y
  unfold Local.bF at hn
  rw [emb_entry] at hn
  split at hn
  next h =>
    unfold occupation point
    rw [Pi.neg_apply]
    by_cases hy : y = x
    · subst y
      have h2 : D.v2 (i x) ≠ 0 := fun e => hn (by simp [kb, e])
      have h4 : D.v4 (j x) ≠ 0 := fun e => hn (by simp [kb, e])
      unfold electrons pairUnits
      rw [if_pos rfl, (hD.two _ h2).1, (hD.two _ h2).2, (hD.four _ h4).1, (hD.four _ h4).2]
      push_cast
      ring
    · rw [if_neg hy, h y hy, sub_self, neg_zero]
  next => exact (hn rfl).elim

theorem local_PP {s : FHG.Shape} (X : Finset s.V) :
    Shift (doubled (occupation a)) 0 (PP D s X) :=
  (local_PX a hD X).first.right (local_PX a hD X).second

theorem local_QQ {s : FHG.Shape} (X : Finset s.V) :
    Shift (doubled (occupation a)) 0 (QQ' D s X) := Shift.one.sub (local_PP a hD X)

theorem pair_transfer (x y : S) :
    Shift (occupation a) (point x (pairUnits a) - point y (pairUnits a))
      ((D.bF x)ᴴ * D.bF y) := by
  simpa only [neg_neg, sub_eq_add_neg] using (pair_shift a hD x).star.mul (pair_shift a hD y)

theorem crossed_transfer (x y : S) :
    Shift (doubled (occupation a)) (point x (pairUnits a) - point y (pairUnits a)) (Cxy D x y) := by
  simpa only [neg_neg, sub_eq_add_neg] using
    ((pair_shift a hD x).first.star.mul (pair_shift a hD y).second).add
      ((pair_shift a hD x).second.star.mul (pair_shift a hD y).first)

end FH.C86F

#print axioms FH.C86F.annihilator_shift
#print axioms FH.C86F.hop_shift
#print axioms FH.C86F.local_hop
#print axioms FH.C86F.local_raw
#print axioms FH.C86F.local_diagonal
#print axioms FH.C86F.local_hx
#print axioms FH.C86F.local_RX
#print axioms FH.C86F.local_qq
#print axioms FH.C86F.local_PX
#print axioms FH.C86F.local_QX
#print axioms FH.C86F.pair_shift
#print axioms FH.C86F.local_PP
#print axioms FH.C86F.local_QQ
#print axioms FH.C86F.pair_transfer
#print axioms FH.C86F.crossed_transfer
