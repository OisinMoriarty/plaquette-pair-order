/- The patch theorem is called once for the axis-independent frame.
   All constants precede the dyadic and subsequence limits. -/
import FH.J23_Draw
import FH.J13_Pressure
import FH.J16_Rates
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}


variable {G : ℕ → V3_D → ℝ} {Y : V3_D → ℝ}

lemma uniform [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (hμ : 0 ≤ c.cμ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (sn : ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (lim : Density R G Y) (cp' : (cp:ℝ) = c.cP) (hk : 5 ≤ k)
    (free : FH.QG.SH.Avg.FreeTrace P₀ c) (z : V3_D) :
    ∃ U > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → Frame P₀ c S Q a (a • z) lam (|Y z|+3) k cp U := by
  obtain ⟨T,hT,press⟩ := J13.pressure h0 hμ p4 sn lim
  let ξ := (1:ℝ)/2^(k+1)/4
  obtain ⟨U,u,d₀,r⟩ := free k cp ξ (n3 z) (|Y z|+3) T
    (by unfold ξ;positivity) (Real.sqrt_nonneg _) (by positivity) hT.le
  refine ⟨U,u,?_⟩
  filter_upwards [J14.samples h0 h16 sn lim z] with j s
  have gg := J16.side_growth R j
  filter_upwards [s,press,J12.room R k j cp',J8.side_est R j ((2:ℝ) • z) 0 one_pos,
    gg.eventually_ge_atTop d₀,gg.eventually_ge_atTop ((P₀.B:ℝ)*2^k)]
    with n s p v e d₁ d₂
  intro S D Q a lam w
  have l := s lam w
  have d := ((FH.R8.Q.exact_origin e.1).2.1).le.trans e.2.1
  have h : n3 (a • z) ≤ n3 z*a := by
    rw [FH.KQ.n3_smul l.ap.le,mul_comm]
  have m := e.2.2.2
  rw [smul_comm,FH.KQ.n3_smul (by norm_num : (0:ℝ) ≤ 2)] at m
  have b : n3 (a • z) ≤ 1/2 := by unfold a S D; linarith
  refine ⟨l,hk,v,?_,u,?_⟩
  · rw [l.ok.same.B];exact (le_div_iff₀ (by positivity)).mpr d₂
  · have h := r S Q D (a • z) lam l p d₁ d h b v
    rw [show ξ*Q.s = floorSize Q.s k/4 by unfold ξ floorSize;ring] at h
    exact h

end FH.J23
#print axioms FH.J23.uniform
