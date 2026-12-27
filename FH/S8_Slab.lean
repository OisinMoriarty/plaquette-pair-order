/-
FH.S8_Slab. A surface-sized lower bound on a filled rectangle,
for the whole screened range including unit pinning.
-/
import FH.S8_Schedule
open scoped ENNReal
noncomputable section
namespace FH.S8
open FH FH.R7 FH.HX.Sh FH.QG
variable {s b M : ℝ} {R : Box} {L : List Action} {lam : Record}
    {Ha : ℝ≥0∞} {S : State}

def Live (R : Box) (lam : Record) :=
  ∀ a ∈ lam.acts, a.u.x ∈ R.sites ∧ R.t0 < a.t ∧ a.t < R.t1

theorem Thin.card_one (g : Thin s b R) : 1 ≤ R.sites.card := by
  simp [Box.sites]
  have := g.lo1
  have := g.lo2
  nlinarith

set_option maxHeartbeats 900000 in
theorem slab (hS : Regular S M) (hb : 0 ≤ b) (hl : Lg S.P.τ S.P.σ s) (ha : Ha ≠ ⊤)
    (g : Thin s b R) (c : Schedule S.P s L) (sub : lam.acts.Sublist L)
    (lo : Safe S.P s L R.t0) (hi : Safe S.P s L R.t1)
    (hw : Live R lam) (hp : netParity R lam = 0) :
    lower (-(slabC S.P.τ b M * br12 S.P Ha s)) (Zg S (gOf Ha) .open_ R lam) := by
  have s1 : 1 ≤ s := by linarith [hl.s3]
  have s0 : 0 < s := by linarith
  have hR : FH.R7.Rect R.sites (R.L1+R.L2) := ⟨R.x1,R.x2,R.L1,R.L2,g.lo1,g.lo2,le_rfl,rfl⟩
  set as := (srt lam.acts).map tu with has
  have nod : (lam.acts.map (·.t)).Nodup := c.nd.sublist (sub.map _)
  have so : as.Pairwise fun a b => a.1 < b.1 := by rw [has,List.pairwise_map]; exact srt_lt nod
  have mem : ∀ q ∈ as, ∃ x ∈ lam.acts, q = tu x := fun q hq => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hq
    exact ⟨x,(srt_perm _).subset hx,rfl⟩
  have hx : ∀ q ∈ as, q.2.x ∈ R.sites := fun q hq => by
    obtain ⟨x,hx,rfl⟩ := mem q hq;exact (hw x hx).1
  have perm : lam.timed.Perm (as.map tm) := by
    rw [has,List.map_map];exact (srt_perm lam.acts).symm.map _
  have nlen : as.length = lam.acts.length := by rw [has,List.length_map];exact (srt_perm _).length_eq
  have len : (as.length:ℝ) ≤ s^(2+3*S.P.σ) := by
    rw [nlen]; exact (Nat.cast_le.mpr sub.length_le).trans c.len
  set q := qAp S.P s with hq
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg s0.le _))
  have lq : Real.log (1 / q) = s^(4*S.P.σ) := by rw [hq,qAp,one_div,Real.log_inv,Real.log_exp,neg_neg]
  have ht : ∀ x ∈ as, q ≤ x.1 - R.t0 ∧ q ≤ R.t1 - x.1 := fun x hx' => by
    obtain ⟨a,ha,rfl⟩ := mem x hx'
    have k0 := lo a (sub.subset ha)
    have k1 := hi a (sub.subset ha)
    obtain ⟨-,x0,x1⟩ := hw _ ha
    rw [abs_of_pos (by linarith)] at k0
    rw [abs_of_neg (by linarith),neg_sub] at k1
    exact ⟨k0,k1⟩
  have hsp : sp as = (lam.acts.map fun a => a.u.dpar).sum := by
    unfold sp;rw [has,List.map_map];exact ((srt_perm lam.acts).map _).sum_eq
  have par : parity R.sites lam.wlo + sp as = parity R.sites lam.whi := by
    unfold netParity at hp;rw [hsp];linear_combination -hp
  set F := 5*R.sites.card with hF
  have f : (F:ℝ) ≤ 20*s^2 := by rw [hF];push_cast;linarith [g.card]
  have hU : Real.log (max 1 (2/S.P.τ)) + Real.log (F+1) ≤ s^S.P.σ := by
    refine le_trans (add_le_add le_rfl (Real.log_le_log (by positivity) ?_)) hl.U
    have t : 1 ≤ s^2 := one_le_pow₀ s1
    have u : s^2 ≤ s^3 := by nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr s1)]
    linarith
  have gap : gsm (fun x => s^S.P.σ+lam1 x) (as.map (·.1)) ≤
      s^(2+S.P.σ)+as.length*(s^S.P.σ+s^(4*S.P.σ)) := by
    rw [nlen,has,List.map_map]
    exact gap_charge s0 c.nd c.gap sub
  obtain ⟨g0,g1⟩ := gOf_mem Ha
  have pn := plan hR g.card_one lam.whi as lam.wlo hx par
  have l := low S.P g0 g1 (b:=z3) (β:=0) (fun _ => by simp [z3]) (hS.op g.dur)
    R (w':=lam.whi) rfl (K:=5) (F:=F) (by have := g.card_one;omega) perm pn so q0 q1 ht
    g.dur hU (fun x hx => by simp [pat,hx])
  refine lower_of (le_trans (ENNReal.ofReal_le_ofReal ?_) l)
  rw [gOf,if_neg ha,← Real.exp_nat_mul,← Real.exp_add,lq]
  apply Real.exp_le_exp.mpr
  simp only [Xp,zero_mul,add_zero]
  change _ ≤ ((5*as.length+F:ℕ):ℝ)*(-Ha.toReal) + _
  push_cast
  linarith only [S8.arith (Ha:=Ha) hl hb hS.mu len f gap g.vol]

#print axioms slab
end FH.S8
