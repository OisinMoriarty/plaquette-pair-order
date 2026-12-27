import FH.B86A_Bridge
import FH.B86A_Transport
open FH.C
noncomputable section
namespace FH.B86A
variable {M : PM} {g : ℝ} {F G : Fam M g} {c : Cst} {R₀ C : ℝ}
  {D N : ℕ} {h : ℕ → ℝ}

theorem originalLC {ok : Finset M.Cell → ML M → Prop}
    (he : erase F = erase G)
    (hl : ∀ k ≤ N, FH.R6.CN.LCrS M ok g (c.Rj R₀ k) (stage c R₀ F k).1
      c.r₀ c.K c.Ccl c.ccl c.Clow) :
    ∀ k ≤ N, FH.R6.CN.LCrS M ok g (c.Rj R₀ k) (stage c R₀ G k).1
      c.r₀ c.K c.Ccl c.ccl c.Clow := by
  intro k hk
  rw [← (transport c R₀ he k).1]
  exact hl k hk

theorem induct (p : Prefix c R₀ C D h F N)
    (P : ∀ j, (stage c R₀ F j).2.ι → ℝ → Prop)
    (mono : ∀ j ≤ N, ∀ a x y, x ≤ y → P j a x → P j a y)
    (base : ∀ a, P 0 a (liftA (h 0) (F.lab a)).A)
    (advance : ∀ j < N,
      (∀ k ≤ j, ∀ a, P k a (liftA (h k) ((stage c R₀ F k).2.lab a)).A) →
      (∀ k ≤ j, BLe c (lifted (h k) (stage c R₀ F k).2) (c.lam R₀ k - h k) 1) →
      let q := stage c R₀ F j
      ∀ a, P (j+1) a (need q.1 q.2 (c.Rj R₀ j) (2^j) j D c.c₀ (c.eps R₀ j)
        (h j) (fee c R₀ C D j (h j)) a)) :
    ∀ j ≤ N, ∀ a, P j a (liftA (h j) ((stage c R₀ F j).2.lab a)).A := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj a
    cases j with
    | zero => exact base a
    | succ j =>
      exact mono _ hj a _ _ (p.pay j hj a)
        (advance j hj (fun k hk => ih k (by omega) (by omega))
          (fun k hk => p.site k (by omega)) a)
#print axioms originalLC
#print axioms induct
end FH.B86A
