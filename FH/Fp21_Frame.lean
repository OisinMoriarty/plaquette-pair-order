/-
FH.Fp21_Frame. Cut the cleared box with distinct central and peripheral densities.
-/
import FH.Fp21_Admit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}

/-- Arbitrary exteriors on the boundary and the charge scale of the marked parent. -/
def Edges (rk : RankRule) (c : Case) (b : Fin 3 → ℝ) (x : ℝ) :=
  ∀ Q : Box, Large Q (c.D/32) → ∀ G : Graph,
    Bound rk c G (fixed c.P G b) Q c.D (x*Q.vol)

def Cubes (rk : RankRule) (c : Case) (b : Fin 3 → ℝ) (s x : ℝ) :=
  ∀ Q : Box, Q.IsCube → Q.s = s → ∀ G : Graph,
    Bound rk c G (fixed c.P G b) Q s (x*Q.vol)

variable {U x : ℝ}

theorem frame_cut (p : Division Q R (c.D/32) c.D)
    (h : Setup rk X Cs ps c Cb C₀ K w)
    (frame : Edges rk c b x) (hD : 1 ≤ c.D)
    (hg : Safe c G (fixed c.P G b) Q c.D) (hf : FlagsOk c.P c.r₀ c.D Q Fl)
    (hl : Unrestr Q lam) (he : FH.U.ExtOk E Q lam)
    (hq : Quiet R G Fl) (hu : Inner c b R U) :
    upper (Zw rk c.P c.g b c.Φ E Q lam G c.H Fl fun _ => 1)
      (U + x * (Q.vol - R.vol) + unitFee c.P.τ * c.D^2) := by
  classical
  have hp := zero_lt_one.trans_le hD
  have hret := retain27 p.dv grid_count h.paper.hk hD p.limits hf h.r0 h.paper.hδ
  let a := fun i : Points => if i = center then U else x * (p.V i).vol
  have sub : ∀ i ∈ grid, ∀ r, Unrestr (p.V i) r →
      mass (p.V i) (cash rk c .open_ (p.V i) r G (saved c.P c.D p.V Fl i) (fixed c.P G b)) ≤
        er (Real.exp (a i)) := by
    intro i hi r hr
    unfold a
    split_ifs with m
    · subst i
      rw [p.mid] at hr
      rw [p.mid,hq.saved_empty p.mid,hq.inner h.prior.c11 hr]
      exact FH.K.up_iff.mp (hu _ .open_ hr trivial)
    · exact frame _ (p.large _ hi) G
        (hg.child hp le_rfl h.paper.hδ (p.dv.sub _ hi)) _
        (saved_ok hf le_rfl hp h.paper.hδ _ _) r .open_ hr trivial
  have m := cut h.hm p.dv h.prior.c11 he hl (fixed_add _ _ _) (fixed_meas _ _ _)
    hg.edge hret hg.mv p.crosses (U:=fun i => er (Real.exp (a i))) sub
  rw [fixed_mass rk c E Q (show plain lam from fun a ha => (hl _ ha).1),
      ← ex_sum,er_exp] at m
  refine FH.K.up_iff.mpr (m.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
  unfold a
  rw [price_sum p]
  linarith only [p.fee c h.prior.c11.small]

theorem closure (h : Setup rk X Cs ps c Cb C₀ K w) (p : Seat W.Q R c.D)
    (hb : n3 W.b ≤ 1) (frame : Edges rk c W.b x) (core : Inner c W.b R U) :
    Cap rk c W R (U+x*(W.Q.vol-R.vol) + unitFee X.X.P₀.τ * c.D^2) := by
  obtain ⟨m⟩ := p.division
  have hD : 1 ≤ c.D := by linarith [p.large]
  intro G hg hc Fl hf hq lam E hl he
  rw [←h.same.1]
  exact frame_cut m h frame hD (h.safe hD hg hb hc) hf hl he hq core

#print axioms closure
end FH.Fp21
