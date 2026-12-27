/-
FH.S8_Even. Tilewise even parity adds to even parity on the
whole inner rectangle. No nondegeneracy of the small tiles is needed.
-/
import FH.S8_Inset
noncomputable section
namespace FH.S8
open FH

theorem interval (p : ℕ → ℤ) (f : ℤ → ZMod 2) {n : ℕ} (h : 1 ≤ n)
    (mono : ∀ k, 1 ≤ k → k < n → p k ≤ p (k+1))
    (zero : ∀ k, 1 ≤ k → k < n → ∑ i ∈ Finset.Ico (p k) (p (k+1)), f i = 0) :
    p 1 ≤ p n ∧ ∑ i ∈ Finset.Ico (p 1) (p n), f i = 0 := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨a,b⟩ := ih (fun k hk lt => mono k hk (by omega)) (fun k hk lt => zero k hk (by omega))
    have c := mono n hn (by omega)
    have e : Finset.Ico (p 1) (p (n+1)) =
        Finset.Ico (p 1) (p n) ∪ Finset.Ico (p n) (p (n+1)) := by
      ext z;simp only [Finset.mem_Ico,Finset.mem_union];omega
    have d : Disjoint (Finset.Ico (p 1) (p n)) (Finset.Ico (p n) (p (n+1))) := by
      rw [Finset.disjoint_left]
      intro z l r
      exact not_lt_of_ge (Finset.mem_Ico.mp r).1 (Finset.mem_Ico.mp l).2
    refine ⟨a.trans c,?_⟩
    rw [e,Finset.sum_union d,b,zero n hn (by omega),add_zero]

theorem even {Q : Box} {P : Params} {w : Word} (hc : Q.IsCube)
    (hi : Inset Q (inner P Q) Q.s (3*P.B)) (h : EvenT P Q w) :
    parity (inner P Q).sites w = 0 := by
  let j := lastLevel P.B Q.s
  let n := (2:ℕ)^j-1
  let X := W8.X Q j
  let Y := W8.Y Q j
  have x1 : 2 ≤ (X n-X 1).toNat := hi.x.mid
  have y1 : 2 ≤ (Y n-Y 1).toNat := hi.y.mid
  have n1 : 1 ≤ n := by
    have k : 0 < (2:ℕ)^j := by positivity
    by_contra! bad
    have e : (2:ℕ)^j = 1 := by omega
    have l : X 0 = Q.x1 := (K.xp_ends j).1
    have r : X 1 = Q.x1 + Q.L1 := by rw [← e]; exact (K.xp_ends j).2
    rw [show n = 0 by omega,l,r] at x1
    omega
  have mx : ∀ k, 1 ≤ k → k < n → X k ≤ X (k+1) := fun k _ h =>
    (W8.piece _ _ _ _ hc.1.1 hc.1.2.2.1 j k (by omega)).1
  have my : ∀ k, 1 ≤ k → k < n → Y k ≤ Y (k+1) := fun k _ h =>
    (W8.piece _ _ _ _ hc.1.2.1 hc.1.2.2.2 j k (by omega)).1
  have z : ∀ k l, 1 ≤ k → k < n → 1 ≤ l → l < n →
      parity (Finset.Ico (X k) (X (k+1)) ×ˢ Finset.Ico (Y l) (Y (l+1))) w = 0 := by
    intro k l k0 k1 l0 l1
    have a := h k l k0 (show k+1 < 2^j by omega) l0 (show l+1 < 2^j by omega)
    rw [W8.trect hc.1 rfl (show k < 2^j by omega) (show l < 2^j by omega)] at a
    exact a
  have rect : (inner P Q).sites = Finset.Ico (X 1) (X n) ×ˢ Finset.Ico (Y 1) (Y n) := by
    change Finset.Ico (X 1) (X 1+(X n-X 1).toNat) ×ˢ
      Finset.Ico (Y 1) (Y 1+(Y n-Y 1).toNat) = _
    rw [Int.toNat_of_nonneg (show 0 ≤ X n-X 1 by omega),Int.toNat_of_nonneg (show 0 ≤ Y n-Y 1 by omega),
      add_sub_cancel,add_sub_cancel]
  rw [rect,parity,Finset.sum_product]
  refine (interval X _ n1 mx ?_).2
  intro k k0 k1
  rw [Finset.sum_comm]
  refine (interval Y _ n1 my ?_).2
  intro l l0 l1
  have a := z k l k0 k1 l0 l1
  rw [parity,Finset.sum_product,Finset.sum_comm] at a
  exact a

#print axioms even
end FH.S8
