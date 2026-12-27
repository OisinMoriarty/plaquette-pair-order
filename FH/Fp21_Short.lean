/-
FH.Fp21_Short. The sub-floor case with or without a full edge.
-/
import FH.Fp21_Clear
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

def face (X : FHG.Fix3) (Cs : ℝ) := 81 * (2*(cV X.X.P₀ Cs + 1056*X.X.P₀.τ)+100)

theorem terminal (p : Seat Q R c.D) (h : Reserve rk X Cs ps c b L)
    (hP : -1 ≤ c.P.p) (hlo : c.D < 3*c.Df) (hw : face X Cs ≤ c.D) :
    (cV c.P Cs + 1056*c.P.τ)*Q.vol + 25 - c.Λ - 0 ≤ c.P.p * Q.vol := by
  unfold face at hw
  have hp := h.D
  have hc := p.cap
  have hl := mul_le_mul_of_nonneg_right hP (volume_nn Q)
  have h₁ := pow_le_pow_left₀ (zero_le_one.trans hp) hlo.le 4
  have h₂ := mul_le_mul_of_nonneg_right hw (pow_nonneg (zero_le_one.trans hp) 3)
  have h₃ := one_le_pow₀ hp (n:=3)
  have ht := X.X.P₀.hτ
  have h₄ := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ cV X.X.P₀ Cs + 1056*X.X.P₀.τ by unfold cV; positivity)
  have hτ : cV c.P Cs = cV X.X.P₀ Cs := by unfold cV; rw [h.same.1]
  rw [hτ,h.same.1]
  linarith only [h₁,h₂,h₃,h₄,h.prior.par.2.1,hl,hc]

theorem short_bound (p : Seat W.Q R c.D) (h : Reserve rk X Cs ps c W.b L)
    (w : FH.U.WitOk rk W c 1) (ha : W.adm = false) (e : ∀ fl, W.ev fl = 1)
    (hlo : (1-8*X.X.d)*c.D < 3/2*c.Df)
    (hw : face X Cs ≤ c.D) (ht : c.P.p*W.Q.vol ≤ t) (g : Cap rk c W R t) :
    upper (W.mass rk c fun _ => 1) t := by
  have hD := h.D
  obtain ⟨hs,hr⟩ := (RiskF.split (XF_ok h.ok h.hcs h.hps)
      h.prior hD).resolve_right (fun k => hlo.not_ge k.1)
  have hk : 1 ≤ c.P.K := by exact_mod_cast (show (1:ℝ) ≤ c.P.K by linarith [h.K₀])
  have hn := small_flags w.flags hk (zero_le_one.trans hD) hr
  have hf := w.flags
  rw [hn] at hf
  have l : Unrestr W.Q W.wall := by simpa [ha] using w.wall
  unfold Wit.mass
  simp only [hn,e,mul_one]
  by_cases hex : ∃ i, Full W.Q W.G i
  swap
  · exact g W.G w.graph w.ch [] hf (bare_quiet (p.gap.weak (by linarith [p.large]))
      w.graph hex) W.wall W.ext l w.ext
  obtain ⟨i,hi⟩ := hex
  have hw' : 1 ≤ W.Q.len := by rw [p.parent.2.2.2,p.side];exact hD
  have hδ := Real.rpow_le_one_of_one_le_of_nonpos hD (neg_nonpos.mpr h.δ)
  obtain ⟨hst,hP⟩ := RiskF.stand h.prior h.hps h.large
  have m := RiskF.gross w.graph.toGraphOk h.unit (fun i _ => h.charge.trans (w.ch i))
    ⟨i,hi,(sub_le_sub_left hδ _).trans (w.ch i)⟩ hst h.prior.c11 hw' rk W.wall W.ext (L:=0)
    (fun _ _ _ _ => by rw [neg_zero,Real.exp_zero]; exact pow_le_one₀ (g_nonneg c) (g_le c))
  exact m.trans (EReal.coe_le_coe_iff.mpr ((terminal p h hP hs hw).trans ht))

#print axioms short_bound
end FH.Fp21
