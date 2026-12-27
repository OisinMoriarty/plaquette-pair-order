/-
Uniform lower bound for a grouped prescription. The number of inserted free moves is bounded in advance, and their time intervals all have the same fixed width.
-/
import FH.T8_Plan
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

variable {K n : ℕ} {δ E : ℝ} {p : List It} {v : Word}

theorem product (h : Block Q.sites (width δ K) Q.t0 Q.t1 lam.wlo v lam.acts n p) :
    ((frs p).map fun q => amplitude P 0 q.1 * (q.2.2 - q.2.1)).prod =
      (P.τ / 2 * width δ K) ^ (frs p).length := by
  have h1 : (frs p).map (fun q => amplitude P 0 q.1 * (q.2.2 - q.2.1)) =
      (frs p).map (fun _ => P.τ / 2 * width δ K) := by
    refine List.map_congr_left fun q hq => ?_
    obtain ⟨_,nop,_,_,e⟩ := h.free _ hq
    rw [e]
    cases hc : q.1 with
    | move => rfl
    | pin => rw [hc] at nop; cases nop
  rw [h1,List.map_const',List.prod_replicate]

theorem pay (P : Params) (hd : 0 < δ) {m : ℕ} (hm : m ≤ (n+1)*K) (u : ℝ) :
    Real.exp (-(charge P.τ δ K n + u)) ≤
      (P.τ / 2 * width δ K) ^ m * Real.exp (-u) := by
  have hτ := P.hτ; have hw := width_pos hd K
  let b := P.τ / 2 * width δ K
  have e : b ^ m = Real.exp ((m:ℝ) * Real.log b) := by
    rw [Real.exp_nat_mul,Real.exp_log (by unfold b; positivity)]
  change Real.exp (-((((n+1)*K : ℕ) : ℝ) * |Real.log b| + u)) ≤ b ^ m * _
  rw [e,← Real.exp_add,Real.exp_le_exp]
  have q : (m:ℝ) ≤ (((n+1)*K : ℕ) : ℝ) := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_right q (abs_nonneg (Real.log b)),
    mul_le_mul_of_nonneg_left (neg_abs_le (Real.log b)) (Nat.cast_nonneg (α := ℝ) m)]

theorem grouped : GroupedKernel := by
  intro P Q lam D K n G δ E Φ h hm hk hn hd hg hΦ
  have net : count Q.sites lam.wlo + sumDn G.flatten = count Q.sites lam.whi := by
    have ne := hg.net
    unfold netCount at ne; unfold sumDn at ne ⊢
    rw [(hg.perm.map (fun a : Action => a.u.dn)).sum_eq]
    omega
  have par : parity Q.sites lam.wlo + dp G.flatten = parity Q.sites lam.whi := by
    have pe := hg.par
    unfold netParity at pe; unfold dp
    rw [(hg.perm.map (fun a : Action => a.u.dpar)).sum_eq,← sub_eq_zero.mp pe]
    abel
  obtain ⟨p,v,blk,hv⟩ := plan h hm hk hd hg.lo lam.whi hg.hi hg.inv hg.small hg.diff
    (fun b hb => hg.inside b (hg.perm.mem_iff.mp hb)) hg.gap net par
  have blk' : Block Q.sites (width δ K) Q.t0 Q.t1 lam.wlo v lam.acts ((G.length+1)*K) p :=
    {blk with act := blk.act.trans (hg.perm.map atom)}
  have mm := blk.bound.trans (Nat.mul_le_mul_right K (Nat.add_le_add_right hn 1))
  have bd : ∀ q ∈ frs p, Q.t0 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ Q.t1 := by
    intro q hq
    obtain ⟨_,_,a,b,e⟩ := blk.free _ hq
    exact ⟨a,by linarith [width_pos hd K],b⟩
  have k := kernel_ties P (le_refl (0:ℝ)) (b := 0) (β := 0) (fun i => by simp) hΦ Q
    (w' := lam.whi) (pres := lam.timed) p blk'.act.symm blk.order bd (fun q hq => (blk.free _ hq).1) blk.run hv
  rw [product blk',Xp,zero_mul,add_zero] at k
  exact logZ_ge (le_trans (ENNReal.ofReal_le_ofReal (pay P hd mm _)) k)

end FH.T8
#print axioms FH.T8.grouped
