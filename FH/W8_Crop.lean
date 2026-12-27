/-
FH.W8_Crop. Remove a layer of elementary tiles on both sides
of each spatial axis and keep the original nominal side.
-/
import FH.W8_Bad
import FH.K_PlA
noncomputable section
namespace FH.W8
open FH
variable {P : Params} {Q : Box}

lemma spatial (B : ℕ) (s : ℝ) (hB : 8192 ≤ (B:ℝ)) (hs : 4*tol B ≤ s)
    (o a : ℤ) (W : ℕ) (u : Bool) (ha : (b₀:ℤ) ∣ a-o) (hw : b₀ ∣ W)
    (hd : |(W:ℝ)-s| ≤ b₀/2) :
    let j := lastLevel B s
    let p := xplane o u a (a+W) j
    (b₀:ℤ) ∣ p 1-o ∧ b₀ ∣ (p (2^j-1)-p 1).toNat ∧
      |((p (2^j-1)-p 1).toNat:ℝ) - s| ≤ tol B := by
  let j := lastLevel B s
  let p := xplane o u a (a+W) j
  have ht : 4 * (4*(B:ℝ)+4*256) ≤ s := by simpa [tol,b₀] using hs
  have hs' := (FH.Fin.lastLevel_spec B s (by exact_mod_cast (by linarith : 0 < (B:ℝ))) (by linarith)).2
  have n : 0 < (2:ℕ)^j := by positivity
  have t : (2:ℕ)^j-1 < 2^j := by omega
  have at_end : (2:ℕ)^j-1+1 = 2^j := by omega
  have ef : p 0 = a := (K.xp_ends j).1
  have el : p (2^j-1+1) = a+W := by rw [at_end]; exact (K.xp_ends j).2
  have w : ∀ k < 2^j, ((p (k+1)-p k:ℤ):ℝ) ≤ 2*(B:ℝ) + 384 := by
    intro k hk
    have l := (abs_lt.mp (FH.Fin.tile_width o u a W ha hw s _ hd j k hk)).2
    have q : (b₀:ℝ)/2/(2:ℝ)^j ≤ 128 := by
      rw [div_le_iff₀ (by positivity)]
      norm_num [b₀]
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)]
    change s / 2 ^ j < 2*(B:ℝ) at hs'
    unfold p
    linarith
  have e1 := w 0 n
  have e2 := w _ t
  rw [ef] at e1
  rw [el] at e2
  have p₁ : a ≤ p 1 := ef ▸ (piece o a W u ha hw j 0 n).1
  have p₂ : p (2^j-1) ≤ a+W := le_trans (piece o a W u ha hw j _ t).1 el.le
  have p₃ : (b₀:ℤ) ∣ p 1-o := (piece o a W u ha hw j 0 n).2.2
  have p₄ : (b₀:ℤ) ∣ p (2^j-1)-o := (piece o a W u ha hw j _ t).2.1
  have p₅ : (b₀:ℤ) ∣ p (2^j-1)-p 1 := by simpa using dvd_sub p₄ p₃
  push_cast at e1 e2
  norm_num [b₀,abs_le] at hd
  have l : 0 ≤ p (2^j-1)-p 1 := by
    exact_mod_cast (by linarith : 0 ≤ (p (2^j-1):ℝ) - (p 1:ℝ))
  have en := Int.toNat_of_nonneg l
  refine ⟨p₃, ?_, ?_⟩
  · exact_mod_cast (show (b₀:ℤ) ∣ ((p (2^j-1)-p 1).toNat:ℤ) by rw [en]; exact p₅)
  · have g : ((p (2^j-1)-p 1).toNat:ℝ) = (p (2^j-1):ℝ)-(p 1:ℝ) := by exact_mod_cast en
    have ll : (a:ℝ) ≤ (p 1:ℝ) := by exact_mod_cast p₁
    have rr : (p (2^j-1):ℝ) ≤ (a:ℝ) + (W:ℝ) := by exact_mod_cast p₂
    change |((p (2^j-1)-p 1).toNat:ℝ) - s| ≤ tol B
    rw [g,abs_le]
    norm_num [tol,b₀]
    constructor <;> linarith

#print axioms spatial
end FH.W8
