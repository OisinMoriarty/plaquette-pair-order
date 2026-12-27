/- The suppressed-event exponential test in the marked pressure kernel, with no changes to the potential. -/
import FH.I17_Optimize
import FH.I17_Premium
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
open FH.T
variable {Y : Fixd} {β γ L α Df0 CA q R₀ θ Z : ℝ} {W : Wit}
    {md : Mode} {ℓ : ℝ≥0∞} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

def test (Y : Fixd) (ps : ℝ) (t : Boxes ι) (Q : Box) (fl : FreeList) :=
  ps / 8 * inVol (cover t) Q - penalty Y ps * number (cover t) (lst fl.2.1 fl.2.2)

theorem damp_safe (h : Setup rk X Cs ps c Cb C₀ K w) (hs : 1 ≤ s)
    (hb : n3 b ≤ 1) (hg : FH.U.GraphOk Q G)
    (hr : ∀ e, c.Λ - s ^ (-c.P.δ) ≤ (G.edge e).charge)
    (A : Set V3) (p : ℝ) :
    Safe c G (damp c.P G b A p (penalty Y ps)) Q s := by
  have a := h.safe hs hg hb hr
  refine ⟨hg,a.edge,a.price,fun y l u o => ?_⟩
  exact (sub_le_self _ (mul_nonneg (penalty_pos Y ps).le (hit_nn A y))).trans (a.mv y l u o)

theorem nil_ok (P : Params) (r₀ s : ℝ) (Q : Box) : FlagsOk P r₀ s Q [] :=
  ⟨by simp,by simp,by simp,by simp,by simp⟩

theorem upper (h : Window rk X Cs ps Cb C₀ K) (hC : 0 < Cb)
    (hc : 0 ≤ Cs) (hp : 0 < ps) (r : FH.U.SPrior rk (XF X Cs ps) c)
    (df : start (XF X Cs ps) Cs ps ≤ c.Df)
    (hw : (mesh 0:ℝ) ≤ w) (hu : w ≤ (1-X.X.cgap)*c.D) (hs : w ≤ c.D)
    (hz : FH.F8.Price X w c.H c.Hact) (hq : Large Q w)
    (t : Boxes ι) (h0 : ∀ i ∈ t.I, t.z i = 0) (hb : n3 t.b ≤ smallField Cs ps)
    (hg : FH.U.GraphOk Q G) (he : ∀ e, c.Λ - c.D ^ (-c.P.δ) ≤ (G.edge e).charge)
    (hr : Unrestr Q lam) (hl : FH.U.ExtOk E Q lam) :
    Zw rk c.P c.g t.b c.Φ E Q lam G c.H []
      (fun fl => BP.E (test (XF X Cs ps) ps t Q fl)) ≤
      BP.E (t.price c.P (2*FH.QG.SH.MF.quad X Cb C₀ K) (2 * surfaceC X C₀ K)
        (chargesC X Cs ps C₀ K (ps/4) * collar X.σ) w Q) := by
  have a := h _ (prior_unflag r) ((le_max_left ..).trans df) w ((mesh_one 0).trans hw) hu hz
  have hf := damp_safe (Y:=XF X Cs ps) a (((mesh_one 0).trans hw).trans hs)
    t.small hg he (cover t) (ps/8)
  have q := optimize a hc hC t h0 (ceiling (prior_unflag r) hc hp hb) (by positivity)
    (cheap (prior_unflag r) df hp rfl rfl) (unflag_lt hs) hw hq hs hf [] (nil_ok ..) lam E hr hl
  rw [mass_change rk _ E Q (show plain lam from fun a ha => (hr a ha).1) G [] _ t.b] at q
  simp only [damp_change] at q
  exact q

#print axioms upper
end FH.I17
