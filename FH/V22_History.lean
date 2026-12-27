/- Apply the fixed-grid estimate to the original admitted witness. Its slope and its cap insertion history are retained. -/
import FH.V22_Vanishing
import FH.V22_Frame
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
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

def incrementRead (Y : Fixd) (c : Case) (w : Wit) (j : ℕ) (a : Ix → Vec) (fl : FreeList) :=
  increment Y c * (w.h fl).M + readout c j a w.b (w.h fl)

theorem strip_read (c : Case) (w : Wit) (j : ℕ) (a : Ix → Vec) (fl : FreeList) :
    readout c j a w.b ⟨w.Q,FH.QG.SH.Gauge.strip w.wall,w.G,fl,false⟩ =
    readout c j a w.b (w.h fl) := by
  simp only [Wit.h,readout,reading,FH.QG.SH.MF.current,FH.QG.SH.MF.logbook,MHist.pres,Bool.false_eq_true,
    if_false,strip_pres]
  rfl

theorem history_bound (hf : X.Ok) (hm : FH.U.MeasOk rk)
    (hp : FH.U.SPrior rk (XF X Cs ps) c) (hD : 8192 ≤ c.Df)
    (hc : Broad c) (hd : 1 < c.D) (ho : B9 c.P c.D c.H c.Hact)
    (hw : FH.U.WitOk rk w c 1) (hl : Admitted c.P c.H w.Q w.wall) (hb : n3 w.b ≤ 1)
    (h : Frame rk (XF X Cs ps) c q Z j ε) (v : Valid Z j a) :
    w.mass rk c (fun fl => er (Real.exp (incrementRead (XF X Cs ps) c w j a fl))) ≤
    er (Real.exp (extra (XF X Cs ps) c w + rate c w.Q a q j ε)) := by
  let Y := XF X Cs ps
  have r : 8192 ≤ c.r₀ := by linarith [bare_limit hp]
  have u := h.applied hf hm hp (by linarith) v hb hw.cube.1 hw.cube.2 hw.graph hw.ch
    (show FlagsOk c.P c.r₀ c.D w.Q (shortList Y c w) from flags_sub hw.flags List.filter_sublist)
    (strip_wall hw) (strip_ext hw.ext)
  simp only [strip_read] at u
  simp only [incrementRead,← FH.QG.SH.Gauge.expo]
  exact (reweight hf hp hc hd r ho hw hl _).trans (mul_le_mul_left' u _)

#print axioms history_bound
end FH.V22
