/-
  A uniform pointwise estimate on uncut minimum-width cells. No continuity, alignment, or single-field assumption inside a cell.
-/
import FH.SH_WFlat
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {V : ℝ}

def Ceiling (F : Tilt G) (V : ℝ) :=
  ∀ Q : Box, ∀ u l, F.vert Q u l ≤ V * Q.vol

def eventCap (P : Params) (Q : Box) (e : FreeEvent) : ℝ≥0∞ :=
  if e ∈ evs Q.sites then er (8 * P.τ) else 0

theorem event_sum (P : Params) (Q : Box) :
    ∑' e, eventCap P Q e ≤ er (4224 * P.τ * Q.sites.card) := by
  have ht := P.hτ
  unfold eventCap
  rw [tsum_eq_sum (s:=evs Q.sites) fun e h => if_neg h,
    Finset.sum_congr rfl fun e h => if_pos h,Finset.sum_const,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  have hd : ((evs Q.sites).card:ℝ) ≤ 528 * Q.sites.card := by exact_mod_cast evs_card Q.sites
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right hd ht.le])

theorem Setup.windows (h : Setup rk X Cs ps c Cb C₀ K w) (hc : 0 ≤ Cs) :
    |c.P.μ| ≤ Cs ∧ |c.P.p - ps| ≤ Cs := by
  have hs : Cs * c.P.ε₀ ≤ Cs := mul_le_of_le_one_right hc h.prior.c11.small
  exact ⟨h.prior.std.1.trans hs,h.prior.std.2.2.trans hs⟩

theorem Setup.crude_exp (h : Setup rk X Cs ps c Cb C₀ K w) (hc : 0 ≤ Cs)
    (hg : Safe c G F Q s) (hv : Ceiling F V) (hl : 1 ≤ Q.len)
    (E : ExtM) (lam : Record) (ℓ : List Ev) :
    energy c E Q lam G [] F ℓ ≤ (2 * X.X.P₀.τ * Cs + 3 + V) * Q.vol := by
  have tq := c.P.hτ
  have v := volume_nn Q
  have he := net_nonpos hg.edge
  have ho := BR.occ_bounds Q lam.wlo (events lam Q G ℓ)
  have hm := (h.windows hc).1
  have h1 := mul_le_mul hm ho (abs_nonneg _) hc
  have h2 := mul_le_mul_of_nonneg_left h1 tq.le
  rw [← abs_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (c.P.μ * occupation Q lam.wlo
    (events lam Q G ℓ))) tq.le
  have h4 : pot c.Φ E Q lam G ℓ ≤ 3*Q.vol := (le_abs_self _).trans
    ((FH.U.phi_boundF h.prior.c11 h.prior.par.2.2.2.1 hl E G.marks _).trans
      (mul_le_of_le_one_left (by positivity) h.prior.c11.small))
  have h5 := hv Q lam.wlo (events lam Q G ℓ)
  rw [← h.same.1]
  unfold energy
  rw [show premium [] = 0 by rfl]
  linarith only [he,h2,h3,h4,h5]

theorem Setup.crude_pt (h : Setup rk X Cs ps c Cb C₀ K w) (hc : 0 ≤ Cs)
    (hg : Safe c G F Q s) (hv : Ceiling F V) (hl : 1 ≤ Q.len)
    (E : ExtM) (lam : Record) {ℓ : List Ev} (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1) :
    cash rk c E Q lam G [] F ℓ ≤ er (Real.exp ((2 * X.X.P₀.τ * Cs + 3 + V) * Q.vol)) *
      (ℓ.map fun y => eventCap c.P Q y.2).prod := by
  classical
  rw [cash]
  split_ifs with hh
  swap
  · exact zero_le _
  have hr : ∀ y ∈ ℓ, er (rate c F y) ≤ eventCap c.P Q y.2 := by
    intro y hy
    rw [eventCap,if_pos (ok_mem (hh.1 y hy))]
    exact ENNReal.ofReal_le_ofReal (cap c (hg.mv y (ht y hy).1 (ht y hy).2 (hh.1 y hy)))
  have hpow := ENNReal.ofReal_le_one.mpr (pow_le_one₀ (g_nonneg c) (g_le c) (n:=nSrc Q G))
  have he := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h.crude_exp hc hg hv hl E lam ℓ))
  rw [show odds rk c.P c.H [] Q lam G ℓ = 1 by rfl,mul_one,mul_comm _ (er (Real.exp (energy ..)))]
  exact mul_le_mul' he ((mul_le_of_le_one_left' hpow).trans (crossing ℓ hr))

#print axioms Setup.crude_pt
end FH.QG.SH.MF
