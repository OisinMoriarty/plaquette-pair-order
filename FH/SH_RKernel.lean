/-
  A rectangular terminal with distinct prescribed times. The two
  boundary gaps pay for O(r³) moves. Every intermediate gap pays for
  O(r) moves. Each surcharge in the latter estimate belongs to one
  earlier prescribed action.
-/
import FH.SH_RGsum
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.R
open FH FH.R7
variable {P₀ : Params} {c : DConst} {S : State}
    {q U Δ : ℝ} {p : Action → ℝ} {W : Box} {r : Record}

def diam (W : Box) := W.L1 + W.L2
def first (W : Box) := FF W.sites.card (diam W)
def middle (W : Box) := KK (diam W)
def expense (W : Box) (r : Record) (p : Action → ℝ) (q U : ℝ) :=
  2 * (first W * (U + Real.log (1/q))) +
    middle W * (r.acts.length * (U + Real.log (1/q)) + tally p r)

structure Stock (P : Params) (W : Box) (r : Record) (Δ : ℝ) : Prop where
  rect : R7.Rect W.sites (diam W)
  ht : 1 ≤ W.len
  size : 40 * Δ + 32 ≤ W.sites.card
  init : |(count W.sites r.wlo : ℝ) - P.ν * W.sites.card| ≤ Δ
  finalW : |(count W.sites r.whi : ℝ) - P.ν * W.sites.card| ≤ Δ
  lo : Mobile W.sites r.wlo
  hi : Mobile W.sites r.whi
  wf : WellFormed W r
  prefixDn : ∀ θ : ℝ, |(sumDn (r.acts.filter fun a => decide (a.t < θ)) : ℝ)| ≤ 8 * Δ + 2
  net : netCount W r = 0
  par : netParity W r = 0

set_option maxHeartbeats 900000 in
theorem terminal_kernel (hS : StateOk P₀ c S) (ht : Timing q p W r)
    (hb : Stock S.P W r Δ) (hu : 0 ≤ U)
    (hU : Real.log (max 1 (2 / P₀.τ)) + Real.log (first W + 1) ≤ U) (e : Ext) :
    lower (-(expense W r p q U + (2 * P₀.τ * |c.cμ| + 3) * W.vol)) (Zfree S 0 e W r) := by
  let as := (srt r.acts).map tu
  have so : as.Pairwise fun a b => a.1 < b.1 := by
    unfold as
    rw [List.pairwise_map]
    exact srt_lt ht.nd
  have mem : ∀ b ∈ as, ∃ a ∈ r.acts, b = tu a := fun b h => by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 h
    exact ⟨a,(srt_perm _).subset ha,rfl⟩
  have hx : ∀ b ∈ as, b.2.x ∈ W.sites := fun b h => by
    obtain ⟨a,ha,rfl⟩ := mem b h
    exact (hb.wf a ha).1
  have hp : r.timed.Perm (as.map tm) := by
    unfold as
    rw [List.map_map]
    exact (srt_perm r.acts).symm.map _
  have hs : ∀ i < as.length, |(sn (as.take i) : ℝ)| ≤ 8 * Δ + 2 := fun i hi => by
    obtain ⟨θ,hθ⟩ := sn_take ht.nd hi
    rw [hθ]
    exact hb.prefixDn θ
  have ht' : ∀ b ∈ as, q ≤ b.1 - W.t0 ∧ q ≤ W.t1 - b.1 := fun b h => by
    obtain ⟨a,ha,rfl⟩ := mem b h
    exact ht.ends a ha
  have hsp : sp as = (r.acts.map fun a => a.u.dpar).sum := by
    unfold sp as
    rw [List.map_map]
    exact ((srt_perm r.acts).map _).sum_eq
  have hsn : sn as = sumDn r.acts := by
    unfold as
    rw [sn_tu]
    exact sumDn_perm (srt_perm _)
  have htall : |(sn as : ℝ)| ≤ 8 * Δ + 2 := by
    have h := hb.prefixDn W.t1
    rw [List.filter_eq_self.2 fun a ha => decide_eq_true (hb.wf a ha).2.2.1] at h
    rwa [hsn]
  have hpar : parity W.sites r.wlo + sp as = parity W.sites r.whi := by
    have := hb.par
    unfold netParity at this
    rw [hsp]
    linear_combination -this
  have hν : |S.P.ν - 1| ≤ 1/4 := hS.d1.nu.trans (by norm_num)
  have hg := goalN hb.rect as hx hν hb.size hb.init hb.finalW hb.lo hb.hi hs htall hpar
  have he : count W.sites r.whi - count W.sites r.wlo - sn as = 0 := by
    rw [hsn]; exact hb.net
  rw [he,Int.natAbs_zero] at hg
  obtain ⟨w,hw,hg⟩ := hg
  rw [← hS.same.τ] at hU
  have hl := low S.P (g := 0) le_rfl zero_le_one (b := 0) (β := 0) (by simp)
    (T8.potential hS.pot hS.supp hb.ht e) W rfl KF hp hg so ht.hq ht.q1 ht' hb.ht hU hw
  rw [pow_zero, one_mul, ← neg_add'] at hl
  refine le_trans (EReal.coe_le_coe_iff.2 (neg_le_neg ?_)) (logZ_ge hl)
  have hm : |S.P.μ| ≤ |c.cμ| :=
    hS.mu.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hS.eps).trans
      (mul_le_of_le_one_right (abs_nonneg _) hS.pot.small))
  have h0 : 0 ≤ W.vol := by unfold Box.vol; have := W.hlen; positivity
  have hτ := P₀.hτ
  rw [Xp,zero_mul,add_zero,hS.same.τ]
  refine add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (ht.total hu) (Nat.cast_nonneg _))) ?_
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * P₀.τ * W.vol by positivity)]

#print axioms terminal_kernel
end FH.QG.SH.R
