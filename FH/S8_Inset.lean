/-
FH.S8_Inset. The inner box is a genuine inset and all four
time faces are planes in Test 3.
-/
import FH.S8_Margin
noncomputable section
namespace FH.S8
open FH
variable {Q : Box} {P : Params} {L : List Action}

theorem inset (hc : Q.IsCube) (hB : 8192 ≤ (P.B:ℝ)) (hs : 4*W8.tol P.B ≤ Q.s) :
    Inset Q (inner P Q) Q.s (3*P.B) ∧
      (inner P Q).t1 = tplane Q (lastLevel P.B Q.s) (2^lastLevel P.B Q.s-1) := by
  have y : |(Q.L2:ℝ)-Q.s| ≤ b₀/2 := by rw [← hc.2.1];exact hc.2.2.1
  have m1 := margin _ _ hB hs _ _ _ Q.ph.up1 hc.1.1 hc.1.2.2.1 hc.2.2.1
  have m2 := margin _ _ hB hs _ _ _ Q.ph.up2 hc.1.2.1 hc.1.2.2.2 y
  have ht : 4 * (4*(P.B:ℝ)+4*256) ≤ Q.s := by simpa [W8.tol,b₀] using hs
  let j := lastLevel P.B Q.s
  let t := Q.s / 2^j
  have lev : (P.B:ℝ) ≤ t ∧ t < 2*(P.B:ℝ) :=
    FH.Fin.lastLevel_spec P.B Q.s (by exact_mod_cast (by linarith : 0 < (P.B:ℝ))) (by linarith)
  have n : 0 < (2:ℕ)^j := by positivity
  have a : (((2:ℕ)^j-1:ℕ):ℝ) = 2^j - (1:ℝ) := by rw [Nat.cast_sub n];push_cast;rfl
  have t0 : tplane Q j 1 = Q.t0+t := by unfold tplane t;rw [hc.2.2.2];simp
  have t1 : tplane Q j (2^j-1) = Q.t1-t := by
    unfold tplane Box.t1 t;rw [hc.2.2.2,a];field_simp;ring
  have eq : Q.t1 = Q.t0+Q.s := by rw [Box.t1,hc.2.2.2]
  have l : 1 ≤ tplane Q j (2^j-1)-tplane Q j 1 := by linarith
  have x0 : (inner P Q).t0 = Q.t0+t := t0
  have len : (inner P Q).len = tplane Q j (2^j-1)-tplane Q j 1 := if_pos (by linarith)
  have x1 : (inner P Q).t1 = tplane Q j (2^j-1) := by rw [Box.t1,x0,len,t0];ring
  refine ⟨⟨m1,m2,?_,?_,?_,?_,?_,?_⟩,x1⟩
  all_goals linarith [hc.2.2.2]

theorem safe (z : (inner P Q).t1 = tplane Q (lastLevel P.B Q.s) (2^lastLevel P.B Q.s-1))
    (h : ∀ k ≤ 2^lastLevel P.B Q.s, Safe P Q.s L (tplane Q (lastLevel P.B Q.s) k)) :
    Safe P Q.s L Q.t0 ∧ Safe P Q.s L Q.t1 ∧ Safe P Q.s L (inner P Q).t0 ∧ Safe P Q.s L (inner P Q).t1 := by
  let j := lastLevel P.B Q.s
  have n : 0 < (2:ℕ)^j := by positivity
  have p0 : tplane Q j 0 = Q.t0 := by simp [tplane]
  have p1 : tplane Q j (2^j) = Q.t1 := by
    unfold tplane Box.t1;push_cast;rw [mul_div_assoc,div_self (by positivity),mul_one]
  rw [z,← p0,← p1]
  exact ⟨h _ (Nat.zero_le _),h _ le_rfl,h 1 n,h _ (Nat.sub_le _ _)⟩

#print axioms inset
#print axioms safe
end FH.S8
