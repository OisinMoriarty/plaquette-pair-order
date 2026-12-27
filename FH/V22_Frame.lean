/- All prices summed at candidate side D. This pressure result is uniform over walls, graphs, flags and the finite-alphabet field. -/
import FH.V22_Open
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} {H : MHist}
theorem frames (hf : X.Ok) (hy : FixOk (XF X Cs ps)) (hp : ConstantPressure rk X Cs ps)
    (r : FH.U.Sqv rk (XF X Cs ps) Df0 cs) (hd : 256 ≤ Df0)
    (hq : QOk q cq Cq) (mark : MarkedAt rk (XF X Cs ps) cs q) (Z : Finset Vec) :
    ∀ᶠ j in atTop, ∀ ε > 0, ∀ᶠ n in atTop, Frame rk (XF X Cs ps) (cs n) q Z j ε := by
  filter_upwards [interior_eventually r.old mark Z] with j interior ε e
  filter_upwards [unit_eventually hf r.old Z,interior ε e,strip_eventually hf hp r hd hq j e,
    room_eventually r.old j,r.old.top.eventually_ge_atTop 1,vanishing_toll hy r.old e j]
    with n a b c d f g
  exact ⟨a,b,c,d,f,g⟩

def readout (c : Case) (j : ℕ) (a : Ix → Vec) (b : Vec) (H : MHist) : ℝ :=
  ∑ i ∈ cells (last j),
    reading c.P H (cell H.Q (dyadic c j) (last j) i) (scale c (a i) - b)

theorem Frame.applied (h : Frame rk (XF X Cs ps) c q Z j ε)
    (hf : X.Ok) (hm : FH.U.MeasOk rk) (p : FH.U.SPrior rk (XF X Cs ps) c) (hd : 256 ≤ c.Df)
    (v : Valid Z j a) (hb : n3 b ≤ 1) (cube : Q.IsCube) (hl : Q.s = c.D)
    (hg : FH.U.GraphOk Q G) (he : ∀ e, c.Λ - c.D^(-c.P.δ) ≤ (G.edge e).charge)
    (hr : FlagsOk c.P c.r₀ c.D Q Fl) (hw : Unrestr Q lam) (hx : FH.U.ExtOk E Q lam) :
    Zw rk c.P (raised (XF X Cs ps) c).g b c.Φ E Q lam G (raised (XF X Cs ps) c).H Fl
      (fun fl => er (Real.exp (readout c j a b ⟨Q,lam,G,fl,false⟩))) ≤
      er (Real.exp (rate c Q a q j ε)) := by
  have f : Fits Q (dyadic c j) (last j) := ⟨cube,(prod_side c j).trans hl.symm,h.size⟩
  let t := board c a v f h.unit hb
  have r := prior_raised p
  have z := h.bound v f hb (paper hf hm r hd)
    (t.val_unit.safe r hf hd h.one hg he) Fl hr lam E hw hx
  exact (t.mass_eq rk (raised (XF X Cs ps) c) E Q
    (show plain lam from fun y hy => (hw y hy).1) G Fl).symm.trans_le z

#print axioms frames
#print axioms Frame.applied
end FH.V22
