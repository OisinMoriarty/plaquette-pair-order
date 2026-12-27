import FH.CT_Order
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

lemma restrict_shift {J K : ℕ} (x : ℝ) (f g : ℝ → ℝ)
    (hf : ∀ t ∉ Set.Ioc (0:ℝ) (J:ℝ), f t = 0)
    (hg : ∀ t ∉ Set.Ioc (0:ℝ) (K:ℝ), g t = 0)
    (hm : ∀ t, g (t+x) = f t) :
    (∫ t in (0:ℝ)..K, g t) = ∫ t in (0:ℝ)..J, f t := by
  rw [intervalIntegral.integral_of_le (by positivity),intervalIntegral.integral_of_le (by positivity),
    setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    setIntegral_eq_integral_of_forall_compl_eq_zero hg,← integral_add_right_eq_self g x]
  simp_rw [hm]

open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}

namespace Room
variable (h : Room a b ε hor ω)
include h

lemma int_out (f : Option b.Λ → ℝ) (h0 : f none = 0) :
    ∀ t ∉ Set.Ioc (0:ℝ) (J:ℝ), (∑ x, f (stt ω t x)) = 0 := by
  intro t ht
  refine Finset.sum_eq_zero fun x _ => ?_
  have n : stt ω t x = none := by
    by_contra hn
    have g := h.live hn
    exact ht ⟨g.1,g.2.1.le⟩
  rwa [n]

lemma int (f : Option b.Λ → ℝ) (h0 : f none = 0) :
    (∫ t in (0:ℝ)..K, ∑ y, f (stt (a.move b ε hor ω) t y)) =
      ∫ t in (0:ℝ)..J, ∑ x, f (stt ω t x) := by
  apply restrict_shift a.k _ _ (h.int_out f h0) (h.moved.int_out f h0)
  intro t
  apply a.points.sums
  · intro x hx; rw [stt,h.stk_out _ hx,h0]
  · intro y hy; rw [h.stt_out _ hy,h0]
  · exact fun _ hx => congrArg f (h.stt_on t hx)

lemma time_fail : Tfail (K*1) (a.move b ε hor ω) = Tfail (J*1) ω := by
  classical
  simp only [Tfail,mul_one,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact h.int (fun c => if c ≠ none then 1 else 0) (if_neg (not_not.mpr rfl))

lemma decays (μ : ℝ) : decay μ (K*1) (a.move b ε hor ω) = decay μ (J*1) ω := by
  simp only [decay,mul_one]
  exact congrArg (fun r : ℝ => Real.exp (-r))
    (h.int (fun c => c.elim 0 (fun l => (Y₁).en l - μ * (Y₁).q l)) rfl)

end Room
end Gate

#print axioms Gate.Room.int
#print axioms Gate.Room.time_fail
end FH.CT
