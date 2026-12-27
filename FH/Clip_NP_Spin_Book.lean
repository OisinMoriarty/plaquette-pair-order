/-
One stage family and the null-field price data. This module does not assume
an all-history lower estimate. The same argument works on a subtype.
-/
import FH.Clip_NP_Spin_Cover
open MeasureTheory FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG (er)
open scoped ENNReal NNReal
noncomputable section
namespace FH.RiskH.NP.Spin
open FH.PF FH.HY FH.RiskH.NP.Part FH.RiskH.Part
open FH.R6.CN (LCrS LokS)
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {A C₅ R₀ : ℝ}
  {U : Pot M} {F : Fam M g} {i k N : ℕ}

abbrev lw (c : Cst) (A : ℝ) := {c with Clow := A}

structure Book {M : PM} {g : ℝ} (mG : MeasurableSpace (ML M)) (Ki : M.Cb → M.Hist → ℕ)
    (ok : Finset M.Cell → ML M → Prop) (agree : Finset M.Cell → M.Hist → M.Hist → Prop)
    (A : ℝ) (c : Cst) (R₀ : ℝ) (F : Fam M g) (i : ℕ) : Prop where
  md : Mod6 M mG Ki ok g agree c c5 R₀
  fi : In5 mG agree c (c.lam R₀ 0) 14 F
  fl : ∀ j, LokS ok (F.lab j)
  ko : OkC ok
  hc : c.Ok
  low : (lw c A).Ok
  th : Th (lw c A) c5 R₀
  h4 : 69984 * c.Cv ^ 2 ≤ c.C4
  m5 : Md5 M mG g agree c.ys
  bound : Track.Bound (lw c A) c5 14 R₀
  per : 200 * c.Rj R₀ i ≤ M.per
  lc : ∀ k ≤ i, LCrS M ok g (c.Rj R₀ k) (stage c R₀ F k).1
    c.r₀ c.K c.Ccl c.ccl A

variable (u : Book mG Ki ok agree A c R₀ F i)
include u

theorem Book.lower : ∀ k ≤ i, LCrS M ok g (c.Rj R₀ k)
    (stage (lw c A) R₀ F k).1 c.r₀ c.K c.Ccl c.ccl A := by
  intro k hk
  rw [stage_low];exact u.lc k hk

theorem Book.pre' : ∀ k ≤ i+1, R6.CN.Pre5 mG ok agree (lw c A) R₀ k
    (stage (lw c A) R₀ F k).1 (stage (lw c A) R₀ F k).2 :=
  u.bound _ _ _ _ _ _ _ i (u.md.lw A) u.ko (u.fi.lw A) u.fl u.per u.lower

theorem Book.pre (hk : k ≤ i+1) : R6.CN.Pre5 mG ok agree c R₀ k
    (stage c R₀ F k).1 (stage c R₀ F k).2 := by
  have v := u.pre' k hk
  rw [stage_low] at v
  exact ⟨v.lab,v.pot,v.c17,v.B,v.okm⟩

theorem Book.trace (hk : k ≤ i+1) (y : Fld) (hy : ‖y‖ ≤ c.del R₀ k) :
    Zrep (stage c R₀ F k).1 (stage c R₀ F k).2 y = Zrep (Pot.zero M) F y := by
  have v := FH.PF.CN.C_5_all (u.md.lw A) u.low u.th u.ko u.h4 u.m5 F i u.per u.lower
    (fun j hj => u.pre' j (hj.trans (Nat.le_succ _))) k hk y hy
  rw [stage_low] at v
  exact v

theorem Book.spin {Θ} (a : SpinFac F c.κ N Θ) (hk : k ≤ i+1) (hn : 2^k ≤ N) :
    R6.CN.Pre5 mG ok agree c R₀ k (stage c R₀ (mulF F Θ) k).1
      (stage c R₀ (mulF F Θ) k).2 ∧
    Zrep (stage c R₀ (mulF F Θ) k).1 (stage c R₀ (mulF F Θ) k).2 0 =
      Zrep (Pot.zero M) (mulF F Θ) 0 := by
  have lok : ∀ j, LokS ok ((mulF F Θ).lab j) := by
    intro j
    have h := u.fl j
    exact ⟨fun ω G θ s y z => h.1 ω G θ s y (right_ne_zero_of_mul z),
      fun ω G θ s y z => h.2 ω G θ s y (right_ne_zero_of_mul z)⟩
  have fi := mulF_in5 a u.fi u.hc.s.2.2
  rcases Nat.eq_zero_or_pos k with z|z
  · subst k
    exact ⟨pre0 a (u.pre hk) fi lok,rfl⟩
  have b : Book mG Ki ok agree A c R₀ (mulF F Θ) (k-1) := by
    refine ⟨u.md,fi,lok,u.ko,u.hc,u.low,u.th,u.h4,u.m5,u.bound,
      (mul_le_mul_of_nonneg_left (Rj_mon u.hc u.th.h1 (by omega : k-1 ≤ i))
        (by norm_num)).trans u.per,?_⟩
    intro j hj
    have pj : 2^j ≤ N := (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ k)).trans hn
    exact lcrS_sim (sim_stage (mulF_sim a) c R₀ j pj).1 (u.lc j (by omega))
  exact ⟨b.pre (by omega),b.trace (by omega) 0
    (by rw [norm_zero]; exact (del_pos u.hc u.th.h1 k).le)⟩

end FH.RiskH.NP.Spin
#print axioms FH.RiskH.NP.Spin.Book.spin
