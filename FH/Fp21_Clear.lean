/-
FH.Fp21_Clear. Clear flags through a strongly inset candidate.
-/
import FH.Fp21_Centre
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
variable {P : Params} {a t r ε η e κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}

variable {ρ : RCand}
theorem at_phase (k : Tools rk) (r : Reserve rk X Cs ps c W.b (shield X.X.P₀))
    (p : Seat W.Q R c.D) (wide : 1024 ≤ X.X.d*c.D) (a : s = (1-8*X.X.d)*c.D)
    (l : 3/2*c.Df ≤ s) (g : Cap rk c W R t) (w : FH.U.WitOk rk W c 1)
    (wall : Unrestr W.Q W.wall) (side : ρ.u = s) (h : ρ.Ok c.P c.D (5/2*X.X.d) X.X.d W.Q)
    (ph : Phase) (hp : ρ.law ph ≠ 0) :
    mass W.Q (fun ℓ => original rk c W ℓ *
      prevalence rk c W.Q W.wall W.G ρ.κ ph ρ.x ρ.u ℓ) ≤
      expE (opening X.X.P₀*c.D^2) * expE t := by
  obtain ⟨_,_,_,d,m,i⟩ := h
  have j : plain W.wall := fun _ y => (wall _ y).1
  have b : Borel (original rk c W) :=
    cash_borel k.borel r.prior.c11 W.ext W.Q j W.G W.Fl (fixed_meas _ _ _)
  have u : 1024 ≤ ρ.u := by linarith [r.start,r.floor_le]
  refine average k.borel j b (mul_pos (r.ok.x.dd.1.trans_le d) (by linarith)) ?_
  intro v z y
  have M := (margin_iff (show 0 ≤ 5/2*X.X.d*c.D by linarith)).2 (i ph v hp z)
  have k' := (candidate_box ph ρ.x z u m)
  have b' := mul_le_mul_of_nonneg_right r.ok.x.dd.2 (show 0 ≤ c.D by linarith [p.large])
  have w₀ : RiskF.Panel W.Q (cand ph ρ.x ρ.u v) R c.D X.X.d s :=
    ⟨wide,by linarith,a,k',side,⟨ph,ρ.x,ρ.u,v,rfl⟩,M.weak (by linarith),
     p.inside r.ok.x.dd.2 a k' side M⟩
  exact Scope.entered ⟨k,r,wall,w₀,l,g⟩ w y

theorem all_phases (k : Tools rk) (r : Reserve rk X Cs ps c W.b (shield X.X.P₀))
    (p : Seat W.Q R c.D) (wide : 1024 ≤ X.X.d*c.D) (a : s = (1-8*X.X.d)*c.D)
    (l : 3/2*c.Df ≤ s) (g : Cap rk c W R t) (w : FH.U.WitOk rk W c 1)
    (wall : Unrestr W.Q W.wall) (e : ∀ fl,W.ev fl = 1)
    (side : ρ.u = s) (h : ρ.Ok c.P c.D (5/2*X.X.d) X.X.d W.Q) :
    W.mass rk c (hitPay rk c W ρ) ≤ expE (opening X.X.P₀*c.D^2) * expE t := by
  rw [phase_mass k r.prior.c11 (fun _ y => (wall _ y).1) e]
  let Y := expE (opening X.X.P₀*c.D^2) * expE t
  have v : ∑' ph, ρ.law ph * Y = Y := by rw [ENNReal.tsum_mul_right,h.2.2.1,one_mul]
  refine le_trans ?_ v.le
  apply ENNReal.tsum_le_tsum
  intro ph
  by_cases n : ρ.law ph = 0
  · simp [n]
  exact mul_le_mul_left' (at_phase k r p wide a l g w wall side h ph n) _

def Bridge (rk : RankRule) (X : FHG.Fix3) (Cs ps : ℝ) :=
  ∃ C ≥ 0, ∃ Df₀ : ℝ, ∀ c : Case, FH.U.SPriorv rk (XF X Cs ps) Df₀ c →
  Range c → B9 c.P c.D c.H c.Hact → 3/2*c.Df ≤ (1-8*X.X.d)*c.D →
  ∀ W : Wit, FH.U.WitOk rk W c 1 → W.adm = false → (∀ fl, W.ev fl = 1) →
  B10 c.P c.D c.H W.b → ∀ r : RCand, r.u = (1 - 8 * X.X.d)*c.D →
  r.Ok c.P c.D (5/2*X.X.d) X.X.d W.Q → Hit rk c W r →
  ∀ R : Box, Seat W.Q R c.D → 1024 ≤ X.X.d*c.D →
    ∀ t, Cap rk c W R t → upper (W.mass rk c fun _ => 1) (t + C*c.D^2)

theorem compare_long (k : Tools rk) (hX : X.Ok) (hc : 0 < Cs) (hp : 0 < ps) :
    Bridge rk X Cs ps := by
  obtain ⟨Df₀,E⟩ := reserve_early hX hc hp (shield_nn X.X.P₀) rk
  refine ⟨opening X.X.P₀+1,by unfold opening; linarith [shield_nn X.X.P₀],Df₀,?_⟩
  intro c h hr m l W w a e tilt ρ side ok hit R p wide t g
  have hd : 1 ≤ c.D := by linarith [p.large]
  have r := E c h hr m hd W.b tilt
  have b : Unrestr W.Q W.wall := by simpa [a] using w.wall
  have y := all_phases k r p wide rfl l g w b e side ok
  have u : er (3/4) ≤ W.mass rk c (hitPay rk c W ρ) / W.mass rk c (fun _ => 1) := hit
  apply FH.K.up_iff.2
  refine (ratio u).trans ((mul_le_mul_left' y _).trans ?_)
  rw [← expE_add,← expE_add]
  exact expE_le (by nlinarith)

#print axioms compare_long
end FH.Fp21
