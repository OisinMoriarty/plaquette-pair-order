/-
  Constant-field marked pressure with every old flag and all full edges. Constants are uniform in the reference sequence and cut width.
-/
import FH.SH_POptimize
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

theorem Setup.charge (h : Setup rk X Cs ps c Cb C₀ K w)
    (hs : 1 ≤ s) (hr : ∀ e, c.Λ - s ^ (-c.P.δ) ≤ (G.edge e).charge) (e : Fin G.E) :
    24 ≤ (G.edge e).charge := by
  have l₁ := Real.rpow_le_one_of_one_le_of_nonpos hs (neg_nonpos.mpr h.paper.hδ)
  have l₂ : c.Df ≤ c.Df^4 := by
    simpa using pow_le_pow_right₀ h.prior.par.1 (show 1 ≤ 4 by decide)
  exact le_trans (by linarith [h.df,h.prior.par.2.1]) (hr e)

theorem Setup.safe (h : Setup rk X Cs ps c Cb C₀ K w)
    (hs : 1 ≤ s) (hg : FH.U.GraphOk Q G) (hb : n3 b ≤ 1)
    (hr : ∀ e, c.Λ - s ^ (-c.P.δ) ≤ (G.edge e).charge) :
    Safe c G (fixed c.P G b) Q s := by
  refine ⟨hg,fun e _ => ?_,hr,fun y _ _ he => ?_⟩
  · exact (le_abs_self _).trans ((displacement_le hg.toGraphOk hb e).trans (h.charge hs hr e))
  · exact (le_abs_self _).trans ((move_le he b).trans hb)

theorem Setup.zw (h : Setup rk X Cs ps c Cb C₀ K w) (hw : (mesh 0:ℝ) ≤ w)
    (hs : w ≤ s) (hq : Large Q w) (hb : n3 b ≤ 1)
    (hg : FH.U.GraphOk Q G) (hr : ∀ e, c.Λ - s ^ (-c.P.δ) ≤ (G.edge e).charge)
    (hf : FlagsOk c.P c.r₀ s Q Fl) (hl : Unrestr Q lam) (he : FH.U.ExtOk E Q lam) :
    Zw rk c.P c.g b c.Φ E Q lam G c.H Fl (fun _ => 1) ≤
      er (Real.exp (c.P.p*Q.vol + quad X Cb C₀ K * n3 b^2 * Q.vol +
        trim X C₀ K * (Q.vol*w^(-1+X.σ)))) := by
  have h₁ := (mesh_one 0).trans hw
  have t := h.constant hw hs hq hb G (h.safe (h₁.trans hs) hg hb hr) Fl hf lam E hl he
  rw [fixed_mass rk c E Q (show plain lam from fun a ha => (hl a ha).1)] at t
  refine t.trans_eq ?_
  unfold dens main
  rw [show FH.n3 b = FHG.n3 b by rfl,wt (zero_lt_one.trans_le h₁)]
  congr 2; ring

def Window (rk : RankRule) (X : FHG.Fix3) (Cs ps Cb C₀ K : ℝ) : Prop :=
  ∀ c, FH.U.SPrior rk (XF X Cs ps) c → 256 ≤ c.Df → ∀ w, 1 ≤ w →
    w ≤ (1-X.X.cgap)*c.D → FH.F8.Price X w c.H c.Hact → Setup rk X Cs ps c Cb C₀ K w

theorem window_of (hm : FH.U.MeasOk rk) (hX : X.Ok) (hc : 0 ≤ Cs) (ps : ℝ)
    (hp : FH.N8.PureBound X.X.P₀.τ ps) :
    ∃ Cb > 0, ∃ C₀ > 0, ∃ K ≥ 1, Window rk X Cs ps Cb C₀ K := by
  obtain ⟨Cb,hb,C₀,h0,bare⟩ := bare_uniform rk (XF X Cs ps) hc hp
  obtain ⟨K,hK,cap⟩ := price_length hX
  exact ⟨Cb,hb,C₀,h0,K,hK,fun c hc hd w hw hs h =>
    ⟨hc,hX,hm,bare c hc,hd,h0,hK,hs,h,cap w hw c.H c.Hact h⟩⟩

open FH.T.U in
theorem window_model [FHGR.U.Item3] {D : FH.HI.Local} (hm : FH.U.MeasOk rk)
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X) (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs)
    (st : StdAt (FH.P.modelP D pref) Cs ps) :
    ∃ Cb > 0, ∃ C₀ > 0, ∃ K ≥ 1, Window rk X Cs ps Cb C₀ K :=
  window_of hm hf.ok hc.le ps (FH.N8.pure_model hD pref hf ht st)

#print axioms Setup.zw
#print axioms window_model
end FH.QG.SH.MF
