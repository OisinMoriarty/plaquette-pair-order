/-
Build the spin inputs using the free-clock subtype and the original
cut measure. No new hypotheses about spin factors or marks.
-/
import FH.Clip_NP_Spin_Pass
open MeasureTheory FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG (er)
open scoped ENNReal NNReal
noncomputable section
namespace FH.RiskH.NP.Spin
open FH.PF FH.HY FH.RiskH.NP.Part FH.RiskH.Part
open FH.R6.CN (LCrS LokS)
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {A C₅ R₀ : ℝ}
  {U : Pot M} {F : Fam M g} {i k N : ℕ}

open FH.RiskH.NP.General FH.RiskH.General
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}

theorem start {F : Fam (pmC d J P hor) g}
    (g0 : 0 ≤ g) (m : Mod6 (pmC d J P hor) (mGB d J) KiB (Spn F) g agB c c5 R₀)
    (p : In5 (mGB d J) agB c (c.lam R₀ 0) 14 F)
    (hc : c.Ok) (l : (lw c A).Ok) (th : Th (lw c A) c5 R₀)
    (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) (m5 : Md5 (pmC d J P hor) (mGB d J) g agB c.ys)
    (pre : Track.Bound (lw c A) c5 14 R₀) (per : 200 * c.Rj R₀ i ≤ (pmC d J P hor).per)
    (lk : ∀ k ≤ i, LCrS (model g d J P hor) (Spn (M:=pmC d J P hor) F) g (c.Rj R₀ k)
      (pot (chosen g d J) (stage c R₀ F k).1) c.r₀ c.K c.Ccl c.ccl A) :
    Book (M:=model g d J P hor) (mGB d J) (moves (pmC d J P hor) (chosen g d J) KiB)
      (Spn (M:=pmC d J P hor) F) (agrees (pmC d J P hor) (chosen g d J) agB)
      A c R₀ (fam (chosen g d J) F) i := by
  have v := cover g d J P hor
  refine ⟨v.mod m (localK _ _ _ false),in5 _ p,
    fun j => lok _ (FH.CN.spn_lokS _ p.flag j),okc _ (spn_ok F (fun j => (p.ok j).conn.1)),
    hc,l,th,h4,Part.md v.ms m5 (General.cut g0),pre,per,?_⟩
  intro k hk
  rw [v.stage]; exact lk k hk

end FH.RiskH.NP.Spin
#print axioms FH.RiskH.NP.Spin.start
