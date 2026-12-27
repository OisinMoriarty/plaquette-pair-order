/-
FH.N8_Upper. The unmarked P+ estimate needed for F.6. Constants are
chosen before the sequence and the wall, uniformly in the limiting
price ratio. All time origins are allowed.
-/
import FH.N8_Size
import FH.N8_Wall
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH FH.F8 FH.T
variable [FHGR.U.Item3] {F : FHG.Fix3} {Cs ps : ℝ}

set_option maxHeartbeats 550000 in
theorem prior_upper (rk : RankRule) (hF : F.Ok) (hc : 0 < Cs) (ps : ℝ)
    (pure : PureBound F.X.P₀.τ ps) :
    ∃ C > 0, ∀ᶠ D : ℝ in atTop,
      ∀ c : Case, c.D = D → FH.U.SPrior rk (XF F Cs ps) c →
      ∀ H Ha, FH.F8.Price F D H Ha → ∀ b, FHG.n3 b ≤ c.a →
      ∀ Q lam e, Q.IsCube → Q.s = D → Adm c.P c.H Q lam → FHGR.U.ExtOk e Q lam →
        upper (FHG.Zo c.P (gOf Ha) b c.Φ e Q lam) (c.P.p * Q.vol + C * c.T) := by
  obtain ⟨Cb,hb,C0,h0,bb⟩ := leaf_bare rk (XF F Cs ps) hc pure
  obtain ⟨K,hk,len⟩ := price_length hF
  have tot := total_nn h0 hk hF
  obtain ⟨i,stop⟩ := start_level hF (total F C0 K)
  let B := Cb + F.X.C₁
  have h1 := hF.x.pos.2.2.2.1
  have b0 : 0 < B := add_pos hb h1
  refine ⟨3 * (B + 1 + 8 * total F C0 K), by positivity, ?_⟩
  filter_upwards [first_level hF i] with D g
  intro c eq pri H Ha p b l Q lam e sq sd had ext
  subst D
  have same : SameP F.X.P₀ c.P := pri.same
  have ht := l.trans (g.2.2 c rfl same)
  obtain ⟨j,ij,z,u,a⟩ := select_mesh
    (fun y => FHG.n3 b ≤ y ^ (-(F.X.P₀.γ+F.X.P₀.δ))) g.2.1 ht
  have j1 := mesh_one j
  have jp : 0 < (mesh j:ℝ) := by linarith
  have jw : (mesh j:ℝ) ≤ c.D := by linarith
  have jr : (mesh j:ℝ) ≤ c.D/2 := by linarith
  have jl : Large Q (mesh j) := large_mesh (by rw [sd]; exact z) sq (by rw [sd];exact g.1)
  have pr := p.down hF jp jw
  have a1 : Cb ≤ B := le_add_of_nonneg_right h1.le
  have a2 : F.X.C₁ ≤ B := le_add_of_nonneg_left hb.le
  have bd := mesh_bound hF pri (bb c pri) h0 hk a1 a2 jr pr (tilt_test hF j1 u H)
    (len _ j1 H Ha pr) jl (flat_adm had) (flat_ext ext)
  rw [flat_zo] at bd
  refine FH.K.up_iff.mpr (bd.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
  have step := last_cost (F := F) (B := B) (Cb := B+1) (w := c.D) (b := b)
    hF jp jw tot le_rfl le_rfl (a.imp_right (stop j ij b)) c.P
  exact (mul_le_mul_of_nonneg_right step (volume_nn _)).trans
    (terminal_budget hF same g.1 sq sd (by positivity) (by positivity) l)

#print axioms prior_upper
end FH.N8
