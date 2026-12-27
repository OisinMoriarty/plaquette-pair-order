/-
In particular the absolute budget pays for any nonempty marked
input through the first 684 steps under the existing thresholds.
For a prescribed finite number of steps, a larger Rmin suffices.
-/
import FH.Window_Direct
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Window
open FH.R6 FH.R6.CN FH.BR Classical
variable {c : Cst} {R₀ : ℝ} {j k : ℕ}
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (er V3)
variable {s : Data} {n : ℕ}
variable {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool}
variable {V : CbB d J} {e : ExB d J} {G : Finset (MkB d J)}
variable {x : Fin n → V3} {ρ : Fin n → ℝ} {Γ : FHG.Graph}

def Short (s : Data) (k : ℕ) := s.R k ≤ s.q.R₀ ^ 58

theorem rho12 (hv : s.Valid) : s.c.ϱ ^ 12 ≤ s.q.R₀ := by
  have h0 : 0 < s.c.ϱ := by linarith [hv.hc.r.1]
  have h4 : 1 ≤ s.c.C4 := hv.hc.pos.2.2.2.2
  have h : s.c.ϱ ^ 12 ≤ (211 * s.c.ϱ) ^ 12 :=
    pow_le_pow_left₀ h0.le (by linarith) _
  have hc : 0 ≤ charge s.c := by unfold charge; positivity
  have hc' : s.c.ϱ ^ 12 ≤ charge s.c := by
    unfold charge
    linarith [show 0 ≤ (211 * s.c.ϱ) ^ 12 by positivity]
  exact hc'.trans ((show charge s.c ≤ 80 * charge s.c * s.c.C4 by
    linarith [mul_le_mul_of_nonneg_left h4 hc]).trans hv.ho)

theorem first (hv : s.Valid) (hk : k ≤ 684) : Short s k := by
  have h0 : 1 ≤ s.c.ϱ := by linarith [hv.hc.r.1]
  have hq : 1 ≤ s.q.R₀ := hv.h1
  have hl : s.c.ϱ ^ k ≤ s.q.R₀ ^ 57 := by
    calc
      _ ≤ s.c.ϱ ^ (12 * 57) := pow_le_pow_right₀ h0 hk
      _ = (s.c.ϱ ^ 12) ^ 57 := pow_mul _ _ _
      _ ≤ s.q.R₀ ^ 57 := pow_le_pow_left₀ (by positivity) (rho12 hv) _
  change s.q.R₀ * s.c.ϱ ^ k ≤ s.q.R₀ ^ 58
  rw [show 58 = 57 + 1 from rfl,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_right hl (by linarith)

theorem short_mono (hv : s.Valid) (h : Short s k) (hle : j ≤ k) : Short s j :=
  (Rj_mon hv.hc hv.h1 hle).trans h

theorem small (hv : s.Valid) (h : Short s k) : 4 * err s k ≤ 1 / s.q.R₀ := by
  have hq : 128 ≤ s.q.R₀ := hv.hs
  have hr : 0 < s.q.R₀ := by linarith
  have hn : 0 ≤ s.R k := (Rj0 hv.hc hv.h1 k).le
  have h3 := pow_le_pow_left₀ hn (show s.R k ≤ s.q.R₀ ^ 58 from h) 3
  have h4 : 16 ≤ s.q.R₀ ^ 3 :=
    le_trans (by norm_num : (16:ℝ) ≤ 128 ^ 3) (pow_le_pow_left₀ (by norm_num) hq _)
  calc
    _ = 16 * s.R k ^ 3 / s.q.R₀ ^ 178 := by unfold err; ring
    _ ≤ s.q.R₀ ^ 3 * (s.q.R₀ ^ 58) ^ 3 / s.q.R₀ ^ 178 := by gcongr
    _ = _ := by rw [← pow_mul,← pow_add]; field_simp

theorem marked (hv : s.Valid) (hc : Scales s) (h : Input s k hor V e G x ρ)
    (hl : Short s k) (hg : G ≠ ∅) : Paid s k G (total ρ) := by
  have hG : 1 ≤ (countE G : ℝ) := by
    have hn : countE G ≠ 0 := mt (FH.RiskH.Prim.spn_no_edges
      (b:=s.b) (ε:=s.q.ε) (P:=s.P) (hor:=hor) (κ:=s.c.κ) (g:=s.g) h.mark).mp hg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hq : 1 / s.q.R₀ ≤ 1 / 128 := one_div_le_one_div_of_le (by norm_num) hv.hs
  unfold Paid
  linarith [small hv hl,mul_nonneg (sub_nonneg.mpr hc.low) (h.total_nn hc)]

end FH.RiskH.Window
#print axioms FH.RiskH.Window.first
#print axioms FH.RiskH.Window.marked
