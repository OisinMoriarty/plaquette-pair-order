/-
Single-field F.4 for the full unit ball. No alignment or separation
condition on the time faces. Use B.7 only after the top mesh is chosen.
-/
import FH.F8_Last
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FHG (Fix3 Model Par Thr prm Pref InI Sub)
open FHGR.U (Item3 Adm3 SPrAll)
variable [Item3] {rk : FHG.RankRule} {M : Model}

def Uniform (rk : FHG.RankRule) (M : Model) (Cb : ℝ) :=
  ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ C > 0, ∃ d : ℝ,
    ∀ (q : Par) (R μ m : ℝ), SPrAll rk M F q t s₀ R → 1 ≤ R → InI M F q R μ → Sub M q.ε μ m →
    (d ≤ R ∨ FHGR.U.PotOkM q.ε₀ (Pref M F q μ R)) →
    ∀ (w : ℝ) (H Ha : ℝ≥0∞) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (e : FHG.ExtM),
      1 ≤ w → w ≤ 2*R → Large Q w → FHG.Unrestr Q lam → FHGR.U.ExtOk e Q lam →
      Price F w H Ha → FHG.n3 b ≤ 1 →
      ∀ B E : ℝ, Cb + F.X.C₁ + 1 ≤ B → C ≤ E →
        upper (FHG.Zo (prm M F q μ m) (gOf Ha) b (Pref M F q μ R) e Q lam)
          ((prm M F q μ m).p * Q.vol + B * FHG.sq3 b * Q.vol + E * (Q.vol * w ^ (-1+F.σ)))

set_option maxHeartbeats 900000 in
theorem uniform_of_setup (base : Setup rk M) : ∃ Cb > 0, Uniform rk M Cb := by
  obtain ⟨Cb,hb,C0,c,H⟩ := base
  refine ⟨Cb,hb,fun F h hτ s₀ => ?_⟩
  obtain ⟨t,d,pre⟩ := H F h hτ s₀
  obtain ⟨K,k,len⟩ := price_length h.ok
  have tot := total_nn c k h.ok
  obtain ⟨i,stop⟩ := start_level h.ok (total F C0 K)
  let test := fun u : ℝ => u ^ (-(F.X.P₀.γ+F.X.P₀.δ))
  have ip : 0 < (mesh i:ℝ) := by linarith [mesh_one i]
  have tp : 0 < test (mesh i) := Real.rpow_pos_of_pos ip _
  let I := C0*(4*(mesh i:ℝ)+K) + 2*C0
  have i0 : 0 < I := by
    have z := mul_pos c (show 0 < 4*(mesh i:ℝ)+K by linarith)
    unfold I;linarith
  refine ⟨t.sup ⟨C0/(test (mesh i))^2,fun _ _ _ _ => 0,1,one_pos⟩, max I (8*total F C0 K),
    i0.trans_le (le_max_left _ _), d, fun q R μ m hq hR hμ hm po w H Ha b Q lam e hw wr lg wl ex p tilt B E big hi => ?_⟩
  obtain ⟨r,pt⟩ := pre q R μ m ⟨hq.1.left,hq.2⟩ hR hμ hm
  have pot := po.elim pt id
  have e0 := i0.le.trans ((le_max_left _ _).trans hi)
  have wp : 0 < w := by linarith
  have cx := h.x.pos.2.2.2.1
  have s : 0 < F.σ := h.x.g11.1
  refine finish (F:=F) hw ?_
  by_cases go : 4*(mesh i:ℝ) ≤ w ∧ FHG.n3 b ≤ test (mesh i)
  swap
  · obtain ⟨g0,g1⟩ := FHGR.gOf_mem Ha
    have da : Data (prm M F q μ m) (gOf Ha) b (Pref M F q μ R) := ⟨g0,g1,tilt,pot⟩
    have d0 : C0 / (test (mesh i))^2 ≤ q.Df := hq.1.right.Df.1
    exact Bare.scale r.bare da c.le s.le e0 ((le_max_left _ _).trans hi)
      (initial_cost hq.1 c.le (by linarith) wp (len w hw H Ha p) ip tp d0 go) hw lg wl e
  obtain ⟨j,ij,l,u,a⟩ := select_mesh (fun x => FHG.n3 b ≤ test x) go.1 go.2
  have j1 := mesh_one j
  have jp : 0 < (mesh j:ℝ) := by linarith
  have jw : (mesh j:ℝ) ≤ w := by linarith
  have jr : (mesh j:ℝ) ≤ R/2 := by linarith
  have jl : Large Q (mesh j) := ⟨jw.trans lg.1,jw.trans lg.2.1,jw.trans lg.2.2⟩
  have pr := p.down h.ok jp jw
  have a1 : Cb ≤ Cb + F.X.C₁ := by linarith
  have a2 : F.X.C₁ ≤ Cb + F.X.C₁ := by linarith
  have bd := r.bound h.ok hq.1 pot c k a1 a2 jr pr (tilt_test h.ok j1 u H)
    (len _ j1 H Ha pr) jl wl ex
  refine bd.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (volume_nn Q))))
  exact last_cost h.ok jp jw tot ((le_max_right _ _).trans hi) big (a.imp_right (stop j ij b)) _
end FH.F8
#print axioms FH.F8.uniform_of_setup
