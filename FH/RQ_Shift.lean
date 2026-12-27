/-
Review note for RiskH.Clip.NeedShift. `s.Φ` is the prefix with hor = true, while
NeedAt is asked for both values of hor. A chart (Turn) keeps hor, so it gives
only NeedAt with hor = true; the other axis needs independence of the axis bit at
zero field, i.e. finite initial masses (`Axis.Ready`), which `Data.Valid` does not
contain. `Turn` itself needs D.Good, which is not in `Data.Valid` either.
`NeedShiftR` is the corrected definition; `need_of_true` proves that one axis suffices.
-/
import FH.Clip_NeedShift
import FH.Axis_Prefix
open FH.PA FH.C
noncomputable section
namespace RQ
open FH FH.R6 FH.RiskH Classical
open FH.R6.CN (Data)

/-- NeedShift with the two hypotheses on the data that the proof uses -/
def NeedShiftR (s : Data) : Prop :=
  s.D.Good → Axis.Ready s.b s.cst s.F s.q s.μ s.m → Clip.NeedShift s

theorem need_axis {s : Data} {k d J : ℕ} [NeZero d] [NeZero J]
    (r : Axis.Ready s.b s.cst s.F s.q s.μ s.m) (ed : Even d) (hd : 4 ≤ d) (a a' : Bool)
    (h : Clip.NeedAt s k d J a) : Clip.NeedAt s k d J a' := by
  intro X l ω x1 x2 x3 x4 x5 x6
  rw [h X l ω x1 x2 x3 x4 x5 x6]
  have e := Axis.same_slice s.b s.q.ε s.P a d J s.c.κ s.g s.c s.q.R₀ k
    (fun u => r u d J ed hd inferInstance inferInstance) a'
    (fun S => hul (d:=d) (J:=J) S = CY.GT.projection d J X) ω ∅
  refine Eq.trans ?_ (e.trans ?_) <;> refine tsum_congr fun i => ?_ <;> congr

/-- one axis suffices -/
theorem need_of_true {s : Data} (h : s.D.Good → Axis.Ready s.b s.cst s.F s.q s.μ s.m →
    ∀ (k d J : ℕ) [NeZero d] [NeZero J], s.Valid → s.Period k d J → Clip.NeedAt s k d J true) :
    NeedShiftR s := by
  intro hD r k d J _ _ hor hv hp
  refine need_axis r hp.ed ?_ true hor (h hD r k d J hv hp)
  have a : (1:ℝ) ≤ s.R k := by
    have := FH.R6.Rj_mon hv.hc hv.h1 (Nat.zero_le k)
    refine le_trans ?_ this
    simpa [Cst.Rj] using hv.h1
  have := hp.hd
  exact_mod_cast (show (4:ℝ) ≤ d by linarith)
end RQ
#print axioms RQ.need_of_true
