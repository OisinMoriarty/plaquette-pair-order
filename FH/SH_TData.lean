/-
  A single rectangular energy estimate per component supplies all dyadic transition estimates.
-/
import FH.SH_TLong
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

theorem Linear.rect (h : Linear μ S f r δ A B σ) (he : Unit e) (hn : 0 < n)
    (hr : 2*(n:ℝ) ≤ r) (hd : 0 ≤ δ) (hd' : δ ≤ 1/288) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Rect μ S e f n r (r*n^2/144) (r*n^2*Patch.rate (2*A) (2*B) σ n) := by
  intro j a b hj ha hb hw
  have h₁ := Nat.cast_nonneg (α:=ℝ) n
  have h₂ : 0 ≤ r := by linarith
  have t {x : ℕ} (hx : (x:ℝ) ≤ r) :
      ((x:ℝ)+n)*(δ*n^2) ≤ r*n^2/144 ∧
      ((x:ℝ)+n)*(n^2*Patch.rate A B σ n) ≤ r*n^2*Patch.rate (2*A) (2*B) σ n := by
    have l : (x:ℝ)+n ≤ 2*r := by linarith
    refine ⟨(mul_le_mul l
      (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)) (by positivity) (by positivity)).trans_eq
      (by ring),?_⟩
    exact (mul_le_mul_of_nonneg_right l (by unfold Patch.rate;positivity :
      0 ≤ (n:ℝ)^2*Patch.rate A B σ n)).trans_eq (by unfold Patch.rate;ring)
  rcases hw with hl|h'
  · exact (h.long_z he hn hr hj hl hd hA hB b).bound (t hb).1 (t hb).2
  · exact (h.long_y he hn hr hj h' hd hA hB a).bound (t ha).1 (t ha).2

structure Data (μ : Mean) (S : Finset Pos) (F : Field) (r δ A B σ : ℝ) : Prop where
  pos : 0 < σ
  nnA : 0 ≤ A
  nnB : 0 ≤ B
  fine : 0 < δ
  cost : δ ≤ 1/288
  normal : Linear μ S F.nx r δ A B σ
  first : Linear μ S F.ay r δ A B σ
  second : Linear μ S F.bz r δ A B σ

namespace Patch
variable (H : Patch) {d : Depth}

theorem level_data (h : Data μ S F H.r δ A B σ)
    (he : Unit e) (hs : ∀ k ∈ H.stages, ∀ t : Test, (t = before d k ∨ t = last d k) →
      Uniform μ S (mask t e) P 0 (M/2^k)) :
    H.levels μ S F P e d (2*A) (2*B) σ M := by
  intro k hk
  have hx (t : Test) (ht : t = before d k ∨ t = last d k) : Scale μ S (mask t e) F P (2^k) H.r
      (H.r*(2^k)^2/144) (H.r*(2^k)^2*rate (2*A) (2*B) σ (2^k)) (M/2^k) := by
    have hn : 0 < 2^k := Nat.two_pow_pos _
    have hr := H.valid k (H.stage_le hk)
    have hh := he.masked t
    have hp := H.pos
    have h₁ := h.nnA
    have h₂ := h.nnB
    refine ⟨hn,hr,by positivity,by unfold rate;positivity,?_,?_,?_,hs k hk t ht⟩
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.normal.rect hh hn hr h.fine.le h.cost h.nnA h.nnB
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.first.rect hh hn hr h.fine.le h.cost h.nnA h.nnB
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.second.rect hh hn hr h.fine.le h.cost h.nnA h.nnB
  exact ⟨hx _ (Or.inl rfl),hx _ (Or.inr rfl)⟩

end Patch

#print axioms Patch.level_data
end FH.QG.SH.MF.Tr
