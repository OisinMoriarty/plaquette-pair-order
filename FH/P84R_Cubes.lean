/-
Terminal cube bounds with the long prefix and no comparison of the
pressure across volumes. The selected cube carries one actual extra test.
-/
import FH.P84R_Fund
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Thr Model prm Pref)
open FH.T (pull)
variable {M : Model} {F : Fix3} {q : Par} {μ m s c s₀ : ℝ}
    {b L J : ℕ} {z : World} {Q : Box} {V : Network L J → Prop}

structure LocalWall (w : World) (s : ℝ) (Q : Box) (lam : Record) (E : FHG.ExtM)
    (G : FHG.Graph) (Fl : List FHG.Flag) : Prop where
  cube : Q.IsCube
  len : Q.s = s
  wall : FHG.Unrestr Q lam
  ext : FHGR.U.ExtOk E Q lam
  graph : FHGR.U.GraphOk Q G
  charge : ∀ i, w.Λ ≤ (G.edge i).charge
  flags : FHG.FlagsOk w.P w.r₀ s Q Fl

structure Chosen (P : Params) (s : ℝ) (Q : Box) (e : FHG.Flag) : Prop where
  law : ∑' ph,e.law ph = 1
  depth : Q.gdeep e.x (s/8)
  size : (P.B:ℝ) ≤ e.r
  lo : 2 * P.K * e.r ≤ s
  hi : s ≤ 2 * P.K^2 * e.r

structure Cubes (w : World) (s C₂ c : ℝ) : Prop where
  plain : ∀ Q lam E G Fl, LocalWall w s Q lam E G Fl →
    FHG.Zw (pull w.rk) w.P 0 0 w.Φ E Q lam G ⊤ Fl (fun _ => 1) ≤
      expW (w.P.p * Q.vol + C₂*s^(2+w.P.σ) + 1/100)
  selected : ∀ Q lam E G Fl, LocalWall w s Q lam E G Fl → ∀ e, Chosen w.P s Q e →
    FHG.Zw (pull w.rk) w.P 0 0 w.Φ E Q lam G ⊤ Fl
      (fun fl => e.prob (pull w.rk) w.P ⊤ ⟨Q,lam,G,fl,false⟩) ≤
      expW (w.P.p * Q.vol - c*s^(3-2*w.P.γ) + 1/100)

theorem cube_tail {Φ Ψ : FHG.MPot} (y : FH.T.TailLe Φ Ψ s (1/100))
    (hc : Q.IsCube) (hs : Q.s = s) (P : Params) (E : FHG.ExtM) (lam : Record)
    (G : FHG.Graph) (Fl : List FHG.Flag) (f : FreeList → ℝ≥0∞) {x : ℝ}
    (h : upper (FHG.Zw (pull rank) P 0 0 Ψ E Q lam G ⊤ Fl f) x) :
    FHG.Zw (pull rank) P 0 0 Φ E Q lam G ⊤ Fl f ≤ expW (x+1/100) := by
  apply FHGR.le_of_upper
  refine FH.T.upper_tail ?_ h
  rw [← FH.T.zw_eq,← FH.T.zw_eq]
  exact FH.T.zw_tail y hc hs _ _ _ _ _ _ _ _ _ _

theorem cubes [FHGR.U.Item3] (h : F.Ok) (d : 1 ≤ q.Df)
    (a : Room F q b L)
    (inp : FHGR.U.Inp (pull rank) M F q s₀ μ m (L/2))
    (nineteen : FHGR.U.F19At (pull rank) M F q μ m c (side b L))
    (tail : ∀ u, 3/2*q.Df ≤ u → u ≤ L →
      FH.T.TailLe (Pref M F q μ L) (Pref M F q μ u) u (1/100)) :
    Cubes (concrete M F q μ m b L J V) (side b L) F.X.C₂ c := by
  let P := prm M F q μ m
  let u := side b L
  have one : 2 ≤ (L:ℝ) := by exact_mod_cast a.L2
  have low : (L:ℝ)/4 ≤ u := a.low
  have pos : 0 < u := by linarith
  have lo : 3/2*q.Df ≤ u := by
    have y := (max_le_iff.mp a.room).1
    have w := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) L)
    have j := (max_le_iff.mp (max_le_iff.mp a.room).2).2
    nlinarith
  have hi : u ≤ (L:ℝ)/2 := a.high
  have y := tail u lo (by linarith)
  have pay : ∀ (G : FHG.Graph), (∀ i, q.Λ ≤ (G.edge i).charge) →
      ∀ i, q.Λ-u^(-P.δ) ≤ (G.edge i).charge :=
    fun G p i => (sub_le_self _ (Real.rpow_nonneg pos.le _)).trans (p i)
  constructor
  · intro Q lam E G Fl w
    refine cube_tail y w.cube w.len P E lam G Fl _ ?_
    have r := (inp.1 u lo hi).asP Q ⊤ ⊤ 0 lam E G Fl w.cube w.len le_top
      ⟨le_top,le_rfl⟩ (RiskC.tilt_free P u pos.le _) w.wall w.ext w.graph
      (pay _ w.charge) w.flags
    simpa only [gOf,if_true,show FHG.n3 0 = 0 by simp [FHG.n3],
      zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] using r
  intro Q lam E G Fl w e k
  refine cube_tail y w.cube w.len P E lam G Fl _ ?_
  have r := nineteen Q lam E G Fl e w.cube w.len w.wall w.ext w.graph w.graph.base
    (pay _ w.charge) w.flags k.law k.depth k.size k.lo k.hi
  have p : 0 < P.p₁ := h.x.g12.1
  rw [(TT_mono_top P p ⊤ pos).2] at r
  exact r

#print axioms cube_tail
#print axioms cubes
end FH.P84R
