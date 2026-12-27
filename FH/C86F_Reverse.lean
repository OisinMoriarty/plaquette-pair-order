/-
The adjoint of a directed label is generally another directed label.
A cancellation generator SX contributes a minus sign, as does the
commutator containing it. Consequently the list order of ad operators
stays fixed when all hop directions are reversed.
-/
import FH.C86F_Visits

open Matrix FH.HI FH.HR FH.P FH.PA
noncomputable section
namespace FH.C86F
variable {D : Local} {s : FHG.Shape}

def revHop (p : At s) : At s := (p.1, p.2.1, !p.2.2)
def revPair (p : At s × At s) := (revHop p.1, revHop p.2)

theorem revHop_twice (p : At s) : revHop (revHop p) = p := by simp [revHop]
theorem revPair_twice (p : At s × At s) : revPair (revPair p) = p := by
  simp [revPair, revHop_twice]

/-- Assigned adjoint and negative adjoint. -/
def adjAs (A : As s) : As s := (A.1, A.2ᴴ)
def skewAs (A : As s) : As s := (A.1, -A.2ᴴ)

theorem adj_br (A B : As s) :
    PA.br s (skewAs A) (adjAs B) = adjAs (PA.br s A B) := by
  unfold adjAs PA.br skewAs
  dsimp only
  split
  · rw [conjTranspose_zero]
  · rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, neg_mul, mul_neg, neg_sub_neg]

theorem adj_fold {T : Type} (r : T → T) (f : T → As s)
    (hf : ∀ t, f (r t) = skewAs (f t)) (xs : List T) (A : As s) :
    (xs.map r).foldl (fun B t => PA.br s (f t) B) (adjAs A) =
      adjAs (xs.foldl (fun B t => PA.br s (f t) B) A) := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, hf, adj_br, ih]

theorem Wh_rev (D : Local) (p : At s) : Wh D s (revHop p) = (Wh D s p)ᴴ := by
  unfold Wh revHop
  cases h : p.2.2 <;> simp [conjTranspose_sum, conjTranspose_smul]

theorem SA_rev (D : Local) (p : At s) :
    ((XA s (revHop p), SA D s (revHop p)) : As s) = skewAs (XA s p, SA D s p) := by
  unfold SA skewAs
  rw [Wh_rev, SX_star, neg_neg]
  rfl

theorem off_rev (D : Local) (p : At s) (c : ℂ) (hc : star c = c) :
    ((XA s (revHop p), Wh D s (revHop p) - c • D.offX (XA s (revHop p)) (Wh D s (revHop p))) : As s) =
      adjAs (XA s p, Wh D s p - c • D.offX (XA s p) (Wh D s p)) := by
  unfold adjAs
  dsimp only
  rw [Wh_rev, conjTranspose_sub, conjTranspose_smul, offX_star, hc]
  rfl

theorem A2_rev (D : Local) (p q : At s) :
    A2h D s (revHop p) (revHop q) = adjAs (A2h D s p q) := by
  unfold A2h
  rw [SA_rev, off_rev D q (1/2) (by simp), adj_br]

theorem S2_rev (D : Local) (p : At s × At s) :
    S2h D s (revPair p) = skewAs (S2h D s p) := by
  unfold S2h revPair
  dsimp only
  rw [A2_rev]
  unfold adjAs skewAs
  dsimp only
  rw [SX_star, neg_neg]

theorem nst_rev (D : Local) (A : As s) (xs : List (At s)) (ys : List (At s × At s)) :
    nst D s (adjAs A) (xs.map revHop) (ys.map revPair) = adjAs (nst D s A xs ys) := by
  unfold nst
  rw [adj_fold revHop (fun p => (XA s p, SA D s p)) (SA_rev D),
    adj_fold revPair (S2h D s) (S2_rev D)]

theorem ser1_rev (D : Local) (p : At s) (xs : List (At s)) (ys : List (At s × At s)) :
    ser1 D s (revHop p) (xs.map revHop) (ys.map revPair) = adjAs (ser1 D s p xs ys) := by
  unfold ser1
  simp only [List.length_map]
  rw [off_rev D p _ (by simp), nst_rev]
  simp [adjAs, conjTranspose_smul]

theorem ser2_rev (D : Local) (p : At s × At s) (ys : List (At s × At s)) :
    ser2 D s (revPair p) (ys.map revPair) = adjAs (ser2 D s p ys) := by
  have hoff (A : As s) :
      (((adjAs A).1, D.offX (adjAs A).1 (adjAs A).2) : As s) =
        adjAs (A.1, D.offX A.1 A.2) := by simp [adjAs, offX_star]
  have hnst (A : As s) : nst D s (adjAs A) [] (ys.map revPair) =
      adjAs (nst D s A [] ys) := nst_rev D A [] ys
  unfold ser2
  dsimp only
  rw [show (revPair p).1 = revHop p.1 from rfl, show (revPair p).2 = revHop p.2 from rfl,
    A2_rev, hoff, hnst]
  simp [adjAs, conjTranspose_smul]

end FH.C86F

#print axioms FH.C86F.revHop_twice
#print axioms FH.C86F.revPair_twice
#print axioms FH.C86F.adj_br
#print axioms FH.C86F.adj_fold
#print axioms FH.C86F.Wh_rev
#print axioms FH.C86F.SA_rev
#print axioms FH.C86F.off_rev
#print axioms FH.C86F.A2_rev
#print axioms FH.C86F.S2_rev
#print axioms FH.C86F.nst_rev
#print axioms FH.C86F.ser1_rev
#print axioms FH.C86F.ser2_rev
