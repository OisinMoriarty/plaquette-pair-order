/-
Recover adjoints on the actual direction-resolved PA.Lt family. The
reversal is an involution, preserving the support and degree. The
field-free rescaled matrices are real and transpose in opposite pairs.
-/
import FH.C86F_Reverse
import FH.C86F_Directions

open Matrix FH.HI FH.HR FH.P FH.PA
noncomputable section
namespace FH.C86F
variable {D : Local} {s : FHG.Shape}

def mirror : Lt s → Lt s
  | .inl p => .inl (revHop p)
  | .inr (.inl p) => .inr (.inl (revPair p))
  | .inr (.inr (.inl p)) => .inr (.inr (.inl p))
  | .inr (.inr (.inr (.inl p))) => .inr (.inr (.inr (.inl (p.1, !p.2))))
  | .inr (.inr (.inr (.inr (.inl p)))) => .inr (.inr (.inr (.inr (.inl (p.1, !p.2)))))
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => .inr (.inr (.inr (.inr (.inr (.inl (p.1, !p.2))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => .inr (.inr (.inr (.inr (.inr (.inr (.inl (revHop p.1, p.2.1.map revHop, p.2.2.map revPair)))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) => .inr (.inr (.inr (.inr (.inr (.inr (.inr (revPair p.1, p.2.map revPair)))))))

theorem mirror_twice (l : Lt s) : mirror (mirror l) = l := by
  have h1 : (revHop (s := s)) ∘ revHop = id := funext revHop_twice
  have h2 : (revPair (s := s)) ∘ revPair = id := funext revPair_twice
  rcases l with p | p | p | p | p | p | p | p <;>
    simp only [mirror, revPair_twice, revHop_twice, List.map_map, h1, h2, List.map_id,
      Bool.not_not, Prod.mk.eta]

def mirrorEquiv (s : FHG.Shape) : Equiv.Perm (Lt s) :=
  ⟨mirror, mirror, mirror_twice, mirror_twice⟩

theorem mirror_deg (l : Lt s) : (mirror l).deg = l.deg := by
  rcases l with p | p | p | p | p | p | p | p <;> simp [mirror, Lt.deg]

theorem mirror_X (D : Local) (l : Lt s) : (mirror l).X D = l.X D := by
  rcases l with p | p | p | p | p | p | p | p
  · rfl
  · simp only [mirror, Lt.X, revPair, A2_rev, adjAs]
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [mirror, Lt.X, ser1_rev, adjAs]
  · simp only [mirror, Lt.X, ser2_rev, adjAs]

theorem mirror_src (l : Lt s) : (mirror l).src = -l.src := by
  rcases l with p | p | p | p | p | p | p | p
  all_goals first | rfl | skip
  cases h : p.2 <;> simp [Lt.src, mirror, h]

theorem mirror_skew (l : Lt s) : (mirror l).skew = l.skew := by
  rcases l with p | p | p | p | p | p | p | p <;> rfl

theorem mirror_current (b : SBas D) (l : Lt s) (β α : s.V → b.Λ) :
    current b (mirror l) α β = -current b l β α := by
  rw [current_congr (mirror_X D l), current_rev]

theorem two_adj (A : M1 s) : (two A)ᴴ = two Aᴴ := by
  rw [two, two, conjTranspose_add, PC.l1_star', PC.l2_star']

theorem PP_adj (D : Local) (X : Finset s.V) : (PP D s X)ᴴ = PP D s X := by
  rw [PP, conjTranspose_mul, ← PC.l1_star', ← PC.l2_star', PX_herm D, PB.k12]

theorem QQ_adj (D : Local) (X : Finset s.V) : (QQ' D s X)ᴴ = QQ' D s X := by
  rw [QQ', conjTranspose_sub, conjTranspose_one, PP_adj]

/-- The unused layer projection commutes with the active layer. -/
theorem pair_block_adj (D : Local) (X : Finset s.V) (A : M1 s) :
    (l1 A * (1 - l2 (D.PX X)) + l2 A * (1 - l1 (D.PX X)))ᴴ =
      l1 Aᴴ * (1 - l2 (D.PX X)) + l2 Aᴴ * (1 - l1 (D.PX X)) := by
  simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_sub,
    ← PC.l1_star', ← PC.l2_star', show (D.PX X : M1 s)ᴴ = D.PX X from PX_herm D X,
    mul_sub, mul_one, PB.k12]

theorem pair_adj (D : Local) (ε : ℝ) (hor : Bool) (e : Bd s) (dir : Bool) :
    (pairLetter e (!dir)).mat D ε hor = ((pairLetter e dir).mat D ε hor)ᴴ := by
  cases dir <;>
    simp only [pairLetter, Lt.mat, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true] <;>
    rw [conjTranspose_smul, pair_block_adj] <;>
    simp only [conjTranspose_conjTranspose, star_div₀, star_one, star_ofNat]

theorem mirror_mat (D : Local) (ε : ℝ) (hor : Bool) (l : Lt s) (hk : l.skew = false) :
    (mirror l).mat D ε hor = (l.mat D ε hor)ᴴ := by
  have q (X : Finset s.V) : (D.QX X : M1 s)ᴴ = D.QX X := QX_herm D X
  rcases l with p | p | p | p | p | p | p | p
  · simp [mirror, Lt.mat, Wh_rev, conjTranspose_smul, PA.tw2, two_adj, q, Matrix.mul_assoc]
    rfl
  · simp only [mirror, Lt.mat, revPair, A2_rev, adjAs]
    simp [conjTranspose_smul, PA.tw2, two_adj, q, Matrix.mul_assoc]
  · simp [mirror, Lt.mat, conjTranspose_smul, PA.tw2, two_adj, q, qq_star, Matrix.mul_assoc]
  · exact pair_adj D ε hor p.1 p.2
  · exact Bool.noConfusion hk
  · cases hd : p.2 <;>
      simp [mirror, Lt.mat, hd, QQ_adj, PA.tw2, two_adj, Matrix.mul_assoc]
  · simp only [mirror, Lt.mat, List.length_map, ser1_rev, adjAs]
    split <;> simp [PA.tw2, two_adj, conjTranspose_smul]
  · simp only [mirror, Lt.mat, List.length_map, ser2_rev, adjAs]
    split <;> simp [PA.tw2, two_adj, conjTranspose_smul]

/-- At a = g = 0 the skew-only and pin terms vanish. -/
theorem mirror_weight (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s) :
    weight₀ b ε hor (mirror l) = (weight₀ b ε hor l)ᴴ := by
  unfold weight₀
  simp only [mirror_src, mirror_skew, neg_eq_zero]
  split
  next h =>
    rw [mirror_mat D ε hor l h.2, PC.sit_star, conjTranspose_smul]
    simp
  next => rw [zero_smul, zero_smul, conjTranspose_zero]

theorem transpose_weight (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s)
    (β α : s.V → b.Λ) :
    weight₀ b ε hor (mirror l) α β = weight₀ b ε hor l β α := by
  rw [mirror_weight, conjTranspose_apply]
  exact Complex.conj_eq_iff_im.mpr (weight₀_real hD b ε hor l β α)

end FH.C86F

#print axioms FH.C86F.mirror_twice
#print axioms FH.C86F.mirror_deg
#print axioms FH.C86F.mirror_X
#print axioms FH.C86F.mirror_src
#print axioms FH.C86F.mirror_skew
#print axioms FH.C86F.mirror_current
#print axioms FH.C86F.two_adj
#print axioms FH.C86F.PP_adj
#print axioms FH.C86F.QQ_adj
#print axioms FH.C86F.pair_block_adj
#print axioms FH.C86F.pair_adj
#print axioms FH.C86F.mirror_mat
#print axioms FH.C86F.mirror_weight
#print axioms FH.C86F.transpose_weight
