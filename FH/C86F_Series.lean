/-
The two actual commutator series in (A9). Every contributing product uses
only the union of its assigned sets. Projection and reduced resolvent
factors consume no hop budget. No bound on the length of either series.
-/
import FH.C86F_Atoms

open Matrix FH.HI FH.P FH.PA FH.R6
noncomputable section
namespace FH.C86F

variable {D : Local} {s : FHG.Shape} {a : Option Bool} {X : Finset s.V} {d k : ℕ}

lemma single_FW (e : Bd s) (a : Option Bool) (σ : Bool) :
    FW (Xe s e) 1 (point (bfs e) (species a σ) - point (bsn e) (species a σ)) := by
  by_cases h : a = none ∨ a = some σ
  · rw [species, if_pos h]
    exact FW.bond e
  · exact FW.zero fun x => by simp [point, species, h]

lemma pair_FW (e : Bd s) (a : Option Bool) :
    FW (Xe s e) 2 (point (bsn e) (pairUnits a) - point (bfs e) (pairUnits a)) := by
  have h := ((single_FW e a true).add (single_FW e a false)).neg
  rw [Finset.union_self] at h
  exact h.congr fun x => by
    simp only [point, pairUnits, Pi.sub_apply]
    split_ifs <;> ring

/-- Matrix hops are resolved by bond, spin and direction as in PA.Wh. -/
theorem Wh_moves (a : Option Bool) (p : At s) :
    Moves (occupation a) (XA s p) 1 (Wh D s p) := by
  have f := single_FW p.1 a p.2.1
  have g (i j : ZMod 4) := hop_shift a (ord s) (bfs p.1) (bsn p.1) i j p.2.1
  unfold Wh
  split_ifs
  · exact (Shift.neg (Shift.sum _ fun i => Shift.sum _ fun j => (g i j).smul _)).moves f
  · exact (Shift.neg (Shift.sum _ fun i => Shift.sum _ fun j => (g i j).star.smul _)).moves f.neg

lemma Moves.off {A : M1 s} (h : Moves (occupation a) X d A)
    (hD : D.Good) (Y : Finset s.V) : Moves (occupation a) X d (D.offX Y A) :=
  ((h.left (local_PX a hD Y)).right (local_QX a hD Y)).add
    ((h.left (local_QX a hD Y)).right (local_PX a hD Y))

lemma Moves.rot {A : M1 s} (h : Moves (occupation a) X d A)
    (hD : D.Good) (Y : Finset s.V) : Moves (occupation a) X d (D.SX (ord s) Y A) :=
  ((h.left (local_RX a (ord s) Y)).right (local_PX a hD Y)).sub
    ((h.left (local_PX a hD Y)).right (local_RX a (ord s) Y))

def Assigned (a : Option Bool) (k : ℕ) (A : As s) : Prop :=
  Moves (occupation a) A.1 k A.2

lemma Assigned.br {A B : As s} (h : Assigned a d A) (h' : Assigned a k B) :
    Assigned a (d + k) (PA.br s A B) := by
  unfold Assigned PA.br at *
  dsimp only
  split
  · exact .zero
  · have hr := h'.mul h
    rw [Finset.union_comm, Nat.add_comm] at hr
    exact (h.mul h').sub hr

/-- A fold charges each bracket its degree even if disjoint brackets are
dropped from the series. -/
lemma Assigned.fold {T : Type} (f : T → As s) (hf : ∀ t, Assigned a d (f t))
    (l : List T) {A : As s} (h : Assigned a k A) :
    Assigned a (d * l.length + k) (l.foldl (fun B t => PA.br s (f t) B) A) := by
  induction l generalizing A k with
  | nil => simpa using h
  | cons t l ih =>
    rw [List.length_cons, List.foldl_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    exact ih ((hf t).br h)

variable (a) (hD : D.Good)
include hD

lemma SA_moves (p : At s) :
    Assigned a 1 ((XA s p, SA D s p) : As s) :=
  (Wh_moves a p).rot hD _

lemma A2_moves (p q : At s) : Assigned a 2 (A2h D s p q) := by
  unfold A2h
  refine Assigned.br (d := 1) (k := 1) (SA_moves a hD p) ?_
  exact (Wh_moves a q).sub (((Wh_moves a q).off hD _).smul _)

lemma S2_moves (p : At s × At s) : Assigned a 2 (S2h D s p) := by
  have h := A2_moves a hD p.1 p.2
  unfold Assigned at h
  exact h.rot hD _

theorem nested_moves (l : List (At s)) (r : List (At s × At s)) (A : As s)
    (h : Assigned a k A) :
    Assigned a (l.length + 2 * r.length + k) (nst D s A l r) := by
  have h1 := Assigned.fold (fun p => (XA s p, SA D s p)) (SA_moves a hD) l h
  have h2 := Assigned.fold (S2h D s) (S2_moves a hD) r h1
  rw [show l.length + 2 * r.length + k = 2 * r.length + (1 * l.length + k) by omega]
  exact h2

theorem series_one (p : At s) (l : List (At s)) (r : List (At s × At s)) :
    Assigned a (l.length + 2 * r.length + 1) (ser1 D s p l r) := by
  have h := nested_moves a hD l r
    (XA s p, Wh D s p - ((l.length + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA s p) (Wh D s p))
    (k := 1) ((Wh_moves a p).sub (((Wh_moves a p).off hD _).smul _))
  unfold Assigned at h
  exact h.smul _

theorem series_two (p : At s × At s) (r : List (At s × At s)) :
    Assigned a (2 * (r.length + 1)) (ser2 D s p r) := by
  have h := A2_moves a hD p.1 p.2
  unfold Assigned at h
  have hn := nested_moves a hD [] r
    ((A2h D s p.1 p.2).1, D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2)
    (k := 2) (h.off hD _)
  unfold Assigned at hn
  rw [show 2 * (r.length + 1) = ([] : List (At s)).length + 2 * r.length + 2 by simp; omega]
  exact hn.smul _

end FH.C86F

#print axioms FH.C86F.single_FW
#print axioms FH.C86F.pair_FW
#print axioms FH.C86F.Wh_moves
#print axioms FH.C86F.Moves.off
#print axioms FH.C86F.Moves.rot
#print axioms FH.C86F.Assigned.br
#print axioms FH.C86F.Assigned.fold
#print axioms FH.C86F.SA_moves
#print axioms FH.C86F.A2_moves
#print axioms FH.C86F.S2_moves
#print axioms FH.C86F.nested_moves
#print axioms FH.C86F.series_one
#print axioms FH.C86F.series_two
