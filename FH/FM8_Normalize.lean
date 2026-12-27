/-
FH.FM8_Normalize. Normalize with the actual witness mass and cancel the compulsory pin term exactly.
-/
import FH.FM8_Score
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.FM8
open FH FH.U FH.BP
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {X : Fixd} {w : Wit} {c : Case} {Cb M C : ℝ}

def cubic (X : Fixd) (A : ℝ) := overhead X.P₀.τ X.Cst + (|X.pst|+X.Cst)*8 + |A|

theorem cubic_pos (h : FixOk X) (A : ℝ) : 0 < cubic X A := by
  have p := overhead_pos X.P₀.hτ X.Cst
  have q := h.pos.2.2.2.2.2.2.2.1
  unfold cubic
  positivity

structure Controlled (rk : RankRule) (c : Case) (w : Wit) (C : ℝ) : Prop where
  pos : w.mass rk c (fun _ => 1) ≠ 0
  fin : w.mass rk c (fun _ => 1) ≠ ⊤
  exp : w.E rk c (fun fl => E (score w fl)) ≤ E (C*c.D^3)

theorem controlled (h : U.WitOk rk w c Cb) (b : B9 c.P c.D c.H c.Hact)
    {L : ℝ} (p : L - (c.P.p*w.Q.vol-w.B) ≤ C*c.D^3)
    (a : w.mass rk c (fun fl => E (score w fl)) ≤ E (L-(debt c w).toReal)) :
    Controlled rk c w C := by
  have x := debt_lower h
  have z : logZ (w.mass rk c (fun fl => E (score w fl))) + (debt c w:EReal) ≤ (L:EReal) := by
    have i : (debt c w:EReal) = ((debt c w).toReal:EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (debt_fin h b)]
      rw [EReal.coe_ennreal_ofReal,max_eq_left ENNReal.toReal_nonneg]
    refine (add_le_add (logZ_mono a) le_rfl).trans ?_
    change logZ (FH.er (Real.exp _)) + _ ≤ _
    rw [U.logZ_exp,i,← EReal.coe_add,sub_add_cancel]
  have k : w.mass rk c (fun _ => 1) ≤ w.mass rk c (fun fl => E (score w fl)) :=
    mass_mono c w fun fl => E_zero.ge.trans (BP.E_le (score_nn w fl))
  obtain ⟨e,f,g⟩ := ratio_le x z k
  exact ⟨e,ne_top_of_le_ne_top f k,ENNReal.div_le_of_le_mul
    (g.trans (mul_le_mul_right' (BP.E_le p) _))⟩

theorem window_of (p : U.SPrior rk X c) : Window X.Cst c.P := by
  obtain ⟨_,_,_,a,b,_⟩ := p.par
  exact ⟨a,b.trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg c.Λ])),p.std.1,p.std.2.1⟩

theorem c_floor (h : U.WitOk rk w c Cb) (d : 256 ≤ c.D) (p : |c.P.p| ≤ |X.pst| + X.Cst)
    {A : ℝ} (b : w.B ≤ |A| *c.D^3) :
    overhead X.P₀.τ X.Cst*c.D^3 - (c.P.p*w.Q.vol-w.B) ≤ cubic X A*c.D^3 := by
  have v := cube_vol h.cube.1 (by rw [h.cube.2];exact d)
  rw [h.cube.2] at v
  have t := (abs_nonneg _).trans p
  have q : |c.P.p*w.Q.vol| ≤ (|X.pst|+X.Cst)*(8*c.D^3) := by
    rw [abs_mul,abs_of_nonneg v.1]
    exact mul_le_mul p (by linarith [v.1,v.2]) v.1 t
  unfold cubic
  linarith only [b,(abs_le.mp q).1]
#print axioms controlled
end FH.FM8
