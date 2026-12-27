/-
FH.W8_Time. Trim by at most two time units per end to attain
uniformly nonexcluded faces at half-integers.
-/
import FH.W8_Crop
noncomputable section
namespace FH.W8
open FH
variable {P : Params} {Q : Box}

structure Thin (R W : Box) : Prop where
  sites : R.sites = W.sites
  lo : W.t0 ≤ R.t0
  hi : R.t1 ≤ W.t1
  left : R.t0 ≤ W.t0+2
  right : W.t1 ≤ R.t1+2

lemma paid (b j : ℤ) : η < |(b:ℝ)+1/2 - j| := by
  unfold η
  rcases lt_or_ge b j with h | h
  · have t : (b:ℝ)+1 ≤ j := by exact_mod_cast (show b+1 ≤ j by omega)
    linarith [neg_le_abs ((b:ℝ)+1/2-j)]
  · have t : (j:ℝ) ≤ b := by exact_mod_cast h
    linarith [le_abs_self ((b:ℝ)+1/2-j)]

lemma durations (hQ : Q.IsCube) (hB : 8192 ≤ (P.B:ℝ)) (hs : 4*tol P.B ≤ Q.s) :
    Q.s - 4*P.B ≤ (inner P Q).len ∧ (inner P Q).len ≤ Q.s := by
  have t : 4 * (4*(P.B:ℝ)+4*256) ≤ Q.s := by simpa [tol,b₀] using hs
  let j := lastLevel P.B Q.s
  have n : 0 < (2:ℕ)^j := by positivity
  have a : (((2:ℕ)^j-1:ℕ):ℝ) = 2^j - (1:ℝ) := by rw [Nat.cast_sub n]; push_cast; rfl
  have e : tplane Q j (2^j-1) - tplane Q j 1 = Q.s - 2*(Q.s/2^j) := by
    unfold tplane
    rw [hQ.2.2.2,a,Nat.cast_one]; field_simp;ring
  have g := FH.Fin.lastLevel_spec P.B Q.s
    (by exact_mod_cast (by linarith : 0 < (P.B:ℝ))) (by linarith)
  change (P.B:ℝ) ≤ Q.s/2^j ∧ _ at g
  have l : Q.s / 2 ^ j < 2 * (P.B:ℝ) := g.2
  have p : 0 < Q.s - 2*(Q.s/2^j) := by linarith
  have len : (inner P Q).len = Q.s - 2*(Q.s/2^j) := by
    unfold inner
    dsimp only
    rw [e,if_pos p]
  rw [len]
  constructor <;> linarith

theorem trim (hQ : Q.IsCube) (hB : 8192 ≤ (P.B:ℝ)) (hs : 4*tol P.B ≤ Q.s) :
    ∃ R : Box, Thin R (inner P Q) ∧ R.IsNearCube (tol P.B) ∧ R.s = Q.s ∧
      R.ph = Q.ph ∧ ∀ j : ℤ, η < |R.t0-j| ∧ η < |R.t1-j| := by
  let W := inner P Q
  let a : ℝ := ⌈W.t0⌉ + 1/2
  let b : ℝ := ⌊W.t1⌋ - 1/2
  have t : 4 * (4*(P.B:ℝ)+4*256) ≤ Q.s := by simpa [tol,b₀] using hs
  have g : Q.s-4*P.B ≤ W.len ∧ W.len ≤ Q.s := durations hQ hB hs
  have l : W.t0 ≤ a ∧ a ≤ W.t0+2 := by
    unfold a
    constructor <;> linarith [Int.le_ceil W.t0,Int.ceil_lt_add_one W.t0]
  have r : b ≤ W.t1 ∧ W.t1 ≤ b+2 := by
    unfold b
    constructor <;> linarith [Int.floor_le W.t1,Int.lt_floor_add_one W.t1]
  have v : W.t1 = W.t0+W.len := rfl
  have p : 0 < b-a := by linarith
  let R : Box := { W with t0 := a, len := b-a, hlen := p }
  have e : R.t1 = b := by change a + (b-a) = b;ring
  have y : |(Q.L2:ℝ)-Q.s| ≤ b₀/2 := by rw [← hQ.2.1];exact hQ.2.2.1
  obtain ⟨a1,b1,c1⟩ := spatial _ _ hB hs _ _ _ Q.ph.up1 hQ.1.1 hQ.1.2.2.1 hQ.2.2.1
  obtain ⟨a2,b2,c2⟩ := spatial _ _ hB hs _ _ _ Q.ph.up2 hQ.1.2.1 hQ.1.2.2.2 y
  refine ⟨R,⟨rfl,l.1,e.le.trans r.1,l.2,by rw [e];exact r.2⟩,⟨⟨a1,a2,b1,b2⟩,c1,c2,?_⟩,rfl,rfl,fun j => ⟨paid _ _,?_⟩⟩
  · change |b-a-Q.s| ≤ tol P.B
    rw [abs_le]
    norm_num [tol,b₀]
    constructor <;> linarith
  · rw [e]
    have eq : b = ((⌊W.t1⌋-1:ℤ):ℝ)+1/2 := by unfold b;push_cast;ring
    rw [eq]
    exact paid _ _

#print axioms trim
end FH.W8
