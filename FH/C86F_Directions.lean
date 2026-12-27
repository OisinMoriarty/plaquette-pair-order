/-
Signed transfers on a single bond. PA.Wh uses a direction bit opposite to
the one on a pair transfer. The two choices must not be interchanged.
-/
import FH.C86F_Visits

open Matrix FH.HI FH.P FH.PA
noncomputable section
namespace FH.C86F
variable {D : Local} {s : FHG.Shape} {b : SBas D} {l : Lt s}
  {β α : s.V → b.Λ} {ε : ℝ} {hor : Bool}

/-- An exact occupation shift persists across the two site-basis factors. -/
theorem site_shift {A : M2 s} {v : s.V → ℤ} (a : Option Bool)
    (h : Shift (doubled (occupation a)) v A) (hn : sit b s A β α ≠ 0) (x : s.V) :
    labelCount a b (β x) - labelCount a b (α x) = v x := by
  obtain ⟨p,q,hp,hm,hq⟩ := sit_witness hn
  rw [basis_count a hp, basis_count a hq, ← h p q hm x]
  ring

theorem charge_shift {A : M2 s} {v : s.V → ℤ}
    (h : Shift (doubled (occupation none)) v A) (hn : sit b s A β α ≠ 0) (x : s.V) :
    b.q (β x) - b.q (α x) = (v x : ℝ) / 2 := by
  have hc := site_shift none h hn x
  simp only [labelCount, species, true_or, if_true, one_mul] at hc
  unfold SBas.q
  rw [← hc]
  push_cast
  ring

def pairLetter (e : Bd s) (dir : Bool) : Lt s := .inr (.inr (.inr (.inl (e,dir))))
def crossLetter (e : Bd s) (dir : Bool) : Lt s := .inr (.inr (.inr (.inr (.inl (e,dir)))))

/-- `true` is positive for pair and crossed terms, negative for PA.Wh. -/
def oriented (dir : Bool) (v : s.V → ℤ) := if dir then v else -v
def transfer (e : Bd s) (n : ℤ) := point (bsn e) n - point (bfs e) n

theorem Wh_signed (D : Local) (a : Option Bool) (p : At s) :
    Shift (occupation a) (oriented (!p.2.2) (transfer p.1 (species a p.2.1))) (Wh D s p) := by
  have h (i j : ZMod 4) := hop_shift a (ord s) (bfs p.1) (bsn p.1) i j p.2.1
  unfold Wh
  cases hd : p.2.2
  · simp only [Bool.false_eq_true, if_false, oriented, Bool.not_false, if_true, transfer]
    refine .neg (.sum _ fun i => .sum _ fun j => .smul _ ?_)
    simpa only [neg_sub] using (h i j).star
  · simp only [oriented, Bool.not_true, Bool.false_eq_true, if_false, if_true, transfer, neg_sub]
    exact .neg (.sum _ fun i => .sum _ fun j => .smul _ (h i j))

theorem hop_signed (hD : D.Good) (ε : ℝ) (hor : Bool) (a : Option Bool) (p : At s) :
    Shift (doubled (occupation a)) (oriented (!p.2.2) (transfer p.1 (species a p.2.1)))
      (Lt.mat D ε hor (.inl p)) := by
  have hQ := local_QX a hD (XA s p)
  exact (((Wh_signed D a p).left hQ).right hQ).both.smul _

theorem pair_signed (hD : D.Good) (ε : ℝ) (hor : Bool) (a : Option Bool) (e : Bd s)
    (dir : Bool) : Shift (doubled (occupation a)) (oriented dir (transfer e (pairUnits a)))
      ((pairLetter e dir).mat D ε hor) := by
  have h : Shift (occupation a) (oriented dir (transfer e (pairUnits a)))
      (if dir then ((D.bF (bsn e))ᴴ * D.bF (bfs e) : M1 s)
       else ((D.bF (bsn e))ᴴ * D.bF (bfs e))ᴴ) := by
    have h0 := pair_transfer a hD (bsn e) (bfs e)
    cases dir
    · exact h0.star
    · exact h0
  have hp := local_PX a hD (Xe s e)
  exact ((h.first.right (Shift.one.sub hp.second)).add
    (h.second.right (Shift.one.sub hp.first))).smul _

theorem cross_signed (hD : D.Good) (ε : ℝ) (hor : Bool) (a : Option Bool) (e : Bd s)
    (dir : Bool) : Shift (doubled (occupation a)) (oriented dir (transfer e (pairUnits a)))
      ((crossLetter e dir).mat D ε hor) := by
  have h0 := crossed_transfer a hD (bsn e) (bfs e)
  have hQ := local_QQ a hD (Xe s e)
  show Shift _ _ (if e.1.2 = hor then _ else (0 : M2 s))
  split
  · cases dir
    · exact (h0.star.neg.left hQ).right hQ
    · exact (h0.left hQ).right hQ
  · exact .zero

section torus
variable {L : ℕ} {e : Bd (FHG.tor L)} {β α : (FHG.tor L).V → b.Λ}

theorem transfer_head (h4 : 4 ≤ L) (e : Bd (FHG.tor L)) (n : ℤ) (dir : Bool) :
    oriented dir (transfer e n) (bsn e) = if dir then n else -n := by
  cases dir <;> simp [oriented, transfer, point, (PB.tor_ne h4 e).symm]

theorem hop_current (h4 : 4 ≤ L) (hD : D.Good) {p : At (FHG.tor L)}
    (hn : sit b (FHG.tor L) (Lt.mat D ε hor (.inl p)) β α ≠ 0) :
    current b (.inl p) β α = pulse p.1 (if p.2.2 then -(1/2 : ℝ) else 1/2) := by
  rw [edge_current h4 hD (e := p.1) rfl rfl hn, ordinaryCurrent,
    charge_shift (hop_signed hD ε hor none p) hn, transfer_head h4]
  cases hd : p.2.2 <;> norm_num [species]

theorem pair_current (h4 : 4 ≤ L) (hD : D.Good) {dir : Bool}
    (hn : sit b (FHG.tor L) ((pairLetter e dir).mat D ε hor) β α ≠ 0) :
    current b (pairLetter e dir) β α = pulse e (if dir then 1 else -1) := by
  rw [edge_current h4 hD (e := e) rfl rfl hn, ordinaryCurrent,
    charge_shift (pair_signed hD ε hor none e dir) hn, transfer_head h4]
  cases dir <;> norm_num [pairUnits, species]

theorem cross_current (h4 : 4 ≤ L) (hD : D.Good) {dir : Bool}
    (hn : sit b (FHG.tor L) ((crossLetter e dir).mat D ε hor) β α ≠ 0) :
    current b (crossLetter e dir) β α = pulse e (if dir then 1 else -1) := by
  rw [edge_current h4 hD (e := e) rfl rfl hn, ordinaryCurrent,
    charge_shift (cross_signed hD ε hor none e dir) hn, transfer_head h4]
  cases dir <;> norm_num [pairUnits, species]

/-- An individual nonzero directed pair summand has no reverse entry
within the same summand. Hermiticity is a statement about the paired
labels, or the original unsplit letter. -/
theorem directed_no_reverse (h4 : 4 ≤ L) (hD : D.Good) {dir : Bool}
    (hn : sit b (FHG.tor L) ((pairLetter e dir).mat D ε hor) β α ≠ 0) :
    sit b (FHG.tor L) ((pairLetter e dir).mat D ε hor) α β = 0 := by
  by_contra h'
  have h := congrFun (current_rev b (pairLetter e dir) β α) e
  rw [pair_current h4 hD hn, pair_current h4 hD h', Pi.neg_apply] at h
  cases dir <;> norm_num [pulse] at h

end torus
end FH.C86F

#print axioms FH.C86F.site_shift
#print axioms FH.C86F.charge_shift
#print axioms FH.C86F.Wh_signed
#print axioms FH.C86F.hop_signed
#print axioms FH.C86F.pair_signed
#print axioms FH.C86F.cross_signed
#print axioms FH.C86F.transfer_head
#print axioms FH.C86F.hop_current
#print axioms FH.C86F.pair_current
#print axioms FH.C86F.cross_current
#print axioms FH.C86F.directed_no_reverse
