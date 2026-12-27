/-
  Marked exponential-moment bound for centered currents in any finite disjoint family of rectangular subfields.
-/
import FH.SH_YPhysical
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}

theorem mean_bound (hp : FH.U.SPrior rk (XF X Cs ps) c) (hc : 0 ≤ Cs) :
    2 + |c.P.ν| ≤ 4 + Cs := by
  have h₁ : |c.P.ν - 1| ^ 2 ≤ Cs * c.P.ε₀ := hp.std.2.1
  have h₂ : c.P.ε₀ ≤ 1 :=
    hp.par.2.2.2.2.1.trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg c.Λ]))
  have h₃ := h₁.trans (mul_le_of_le_one_right hc h₂)
  have h₄ := abs_add_le (c.P.ν - 1) 1
  rw [sub_add_cancel, abs_one] at h₄
  linarith [sq_nonneg (|c.P.ν-1| - 1)]

theorem UnitField.safe (h : UnitField β) (hp : FH.U.SPrior rk (XF X Cs ps) c)
    (hx : X.Ok) (hd : 256 ≤ c.Df) (hs : 1 ≤ s) (hg : FH.U.GraphOk Q G)
    (hr : ∀ e, c.Λ - s ^ (-c.P.δ) ≤ (G.edge e).charge) :
    Safe c G (currentField c.P G β) Q s := by
  have hδ : 0 ≤ c.P.δ := by
    rw [same_δ (show SameP X.X.P₀ c.P from hp.same)]
    exact (del hx).le
  have l₁ := Real.rpow_le_one_of_one_le_of_nonpos hs (neg_nonpos.mpr hδ)
  have l₂ : c.Df ≤ c.Df^4 := by
    simpa using pow_le_pow_right₀ hp.par.1 (show 1 ≤ 4 by decide)
  refine ⟨hg,fun e _ => ?_,hr,fun y _ _ he => h.mv he⟩
  exact (le_abs_self _).trans ((h.flow_bound hg.toGraphOk e).trans
    (le_trans (by linarith [hp.par.2.1]) (hr e)))

def Moments (rk : RankRule) (X : FHG.Fix3) (Cs ps : ℝ) : Prop :=
  ∃ A > 0, ∃ B > 0, ∃ C > 0, ∀ c, FH.U.SPrior rk (XF X Cs ps) c → 256 ≤ c.Df →
    ∀ w s, (mesh 0:ℝ) ≤ w → w ≤ (1-X.X.cgap)*c.D → w ≤ s → FH.F8.Price X w c.H c.Hact →
    ∀ (Q : Box), Large Q w → ∀ (G : Graph) (ι : Type) (t : Boxes ι),
      FH.U.GraphOk Q G → (∀ e, c.Λ - s ^ (-c.P.δ) ≤ (G.edge e).charge) →
    ∀ (Fl : List Flag), FlagsOk c.P c.r₀ s Q Fl → ∀ lam E, Unrestr Q lam → FH.U.ExtOk E Q lam →
    Zw rk c.P c.g t.b c.Φ E Q lam G c.H Fl
      (fun fl => er (Real.exp (t.reads c.P ⟨Q,lam,G,fl,false⟩))) ≤
      er (Real.exp (t.price c.P A B C w Q))

theorem RectPressure.moments (h : RectPressure rk X Cs ps (4 + Cs)) (hx : X.Ok)
    (hc : 0 ≤ Cs) : Moments rk X Cs ps := by
  obtain ⟨A,hA,B,hB,C,hC,h⟩ := h
  refine ⟨A,hA,B,hB,C,hC,?_⟩
  intro c hp hd w s hw hu hs hz Q hq G ι t hg he Fl hf lam E hr hl
  have ht := t.val_unit
  have h₁ := (mesh_one 0).trans hw
  rw [← t.mass_eq rk c E Q (show plain lam from fun a ha => (hr a ha).1)]
  exact h c hp hd w s hw hu hs hz Q hq G _ _ t (t.fits _ _) (ht.addVert _ _)
    (ht.isMeas _ _) (ht.ceiling _ _ (mean_bound hp hc))
    (ht.safe hp hx hd (h₁.trans hs) hg he) Fl hf lam E hr hl

open FH.T.U in
theorem moments [FHGR.U.Item3] {D : FH.HI.Local} (hm : FH.U.MeasOk rk)
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X) (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs)
    (st : StdAt (FH.P.modelP D pref) Cs ps) : Moments rk X Cs ps :=
  (rect_pressure hm hD pref hf ht hc st (V:=4 + Cs) (by positivity)).moments hf.ok hc.le

#print axioms moments
end FH.QG.SH.MF
