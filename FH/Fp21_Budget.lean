/-
FH.Fp21_Budget. Combine the two regimes, including all surface and clearing charges.
-/
import FH.Fp21_Detect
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

def debit (P : Params) := unitFee P.τ + (opening P+1)

theorem pay (k : Tools rk) (r : Reserve rk X Cs ps c W.b (shield X.X.P₀))
    (arr : Arrives rk X.X.d c) (h : Trial rk c W) (p : Seat W.Q R c.D)
    (wide : 2048 ≤ X.X.d*c.D) (hw : face X Cs ≤ c.D)
    (ht : c.P.p * W.Q.vol ≤ t) (g : Cap rk c W R t) :
    upper (W.mass rk c fun _ => 1) (t + (opening X.X.P₀+1)*c.D^2) := by
  by_cases l : 3/2*c.Df ≤ (1-8*X.X.d)*c.D
  swap
  · exact (short_bound p r h.ok h.no h.all (lt_of_not_ge l) hw ht g).trans
      (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right
       (mul_nonneg (by unfold opening; linarith [shield_nn X.X.P₀]) (sq_nonneg _))))
  have o := centre (P:=c.P) p.parent r.ok.x.dd.1 r.ok.x.dd.2
    (by exact_mod_cast r.K₀) (by rw [p.side,div_le_iff₀ r.ok.x.dd.1];linarith)
  rw [p.side] at o
  have side : (midCand W.Q X.X.d).u = (1-8*X.X.d)*c.D := by rw [←p.side];rfl
  have b : Unrestr W.Q W.wall := by simpa [h.no] using h.ok.wall
  have y := all_phases k r p (by linarith) rfl l g h.ok b h.all side o
  have u : er (3/4) ≤ W.mass rk c (hitPay rk c W (midCand W.Q X.X.d)) /
       W.mass rk c (fun _ => 1) := arr W h _ o
  apply FH.K.up_iff.2
  refine (ratio u).trans ((mul_le_mul_left' y _).trans ?_)
  rw [← expE_add,← expE_add]
  have hd := r.D
  exact expE_le (by nlinarith)

theorem budget (k : Tools rk) (r : Reserve rk X Cs ps c b (shield X.X.P₀))
    (setup : Setup rk X Cs ps c Cb C₀ K w)
    (arr : Arrives rk X.X.d c) (wide : 2048 ≤ X.X.d*c.D) (hw : face X Cs ≤ c.D)
    (hd : 65536 ≤ c.D) {x y : ℝ}
    (hx : c.P.p ≤ x) (hy : c.P.p ≤ y) (ht : c.P.p ≤ t)
    (border : Edges rk c b x)
    (center : ∀ R : Box, R.IsCube → R.s = c.D/16 → Inner c b R (y*R.vol))
    (absorb : ∀ Q R, Seat Q R c.D →
      y*R.vol + x*(Q.vol-R.vol) + debit X.X.P₀*c.D^2 ≤ t*Q.vol) :
    Cubes rk c b c.D t := by
  apply test r ht
  intro W h he
  subst b
  obtain ⟨R,p⟩ := seat h.ok.cube.1 h.ok.cube.2 hd
  have g := closure setup p r.unit border (center R p.box p.len)
  have z : 0 ≤ unitFee X.X.P₀.τ * c.D^2 := by
    have := X.X.P₀.hτ;unfold unitFee;positivity
  have hp := mul_le_mul_of_nonneg_right hy (volume_nn R)
  have hq := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr p.volume)
  refine (pay k r arr h p wide hw (by linarith only [hp,hq,z]) g).trans
    (EReal.coe_le_coe_iff.mpr ?_)
  have hh := absorb W.Q R p
  unfold debit at hh
  linarith only [hh]

#print axioms budget
end FH.Fp21
