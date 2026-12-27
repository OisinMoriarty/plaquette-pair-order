/-
G.10 step 1. Actual zero-rate unmarked torus slab, cut, reversed, glued and closed.
-/
import FH.P84A_Glue
import FH.P84A_Close
import FH.P84A_Finite
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

variable {B C : ℝ}

theorem bounds (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (hB : 22 ≤ B) (P : Params) :
    O10.Bounds (W P Φ d) (fun u => FHG.Zper P 0 Fld.zero Φ d u) d B where
  dim := dim d
  fin _ hu := fin hΦ.toPotOkM P hu
  pos u _ := whole_pos P Φ d u
  cut _ _ hu hv := cut hd hΦ ch (show 9 ≤ B by linarith) P hu hv
  glue _ _ hu hv := glue hd hΦ ch (show 9 ≤ B by linarith) P hu hv
  flip _ _ := flip hd hΦ.toPotOkM ch P _
  shut _ hu := shut hd hΦ hB P hu
  opn _ hu := opn hd hΦ hB P hu

theorem slab (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (hC : 44 ≤ C) (P : Params) :
    FHGR.Slab (fun u => FHG.Zper P 0 Fld.zero Φ d u) d C (Fu P Φ d) :=
  O10.slab_mono ((bounds hd hΦ ch (B:=22) le_rfl P).slab (by omega) (by norm_num)) (by linarith)

section concrete
variable {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
  {F : Fix3} {q : Par} {μ s : ℝ}

local notation "M₀" => FH.P.modelP D (FH.R6.prefB D base cst)

theorem bounds_model (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε (Pref M₀ F q μ s))
    (hB : 22 ≤ B) (P : Params) :
    O10.Bounds (W P (Pref M₀ F q μ s) d)
      (fun u => FHG.Zper P 0 Fld.zero (Pref M₀ F q μ s) d u) d B :=
  bounds hd hΦ (model D base cst F q μ s) hB P

/-- Direct input to the actual X.Rules10, for any C ≥ 44 and L ≥ 2.
The prefix at L is fixed for all heights, even when the period is short. -/
theorem slab_model (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε (Pref M₀ F q μ d))
    (hC : 44 ≤ C) (m : ℝ) :
    let P := prm M₀ F q μ m
    let Ψ := Pref M₀ F q μ d
    FHGR.Slab (fun u => FHG.Zper P 0 Fld.zero Ψ d u) d C (Fu P Ψ d) :=
  slab hd hΦ (model D base cst F q μ d) hC (prm M₀ F q μ m)

/-- G21 and G22 with explicit uniform losses for the same physical function. -/
theorem pressure_model (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε (Pref M₀ F q μ d)) (m : ℝ) :
    let P := prm M₀ F q μ m
    let Ψ := Pref M₀ F q μ d
    ∃ pL : ℝ,
      (∀ u : ℕ, 1 ≤ u → u*pL - 48*(d:ℝ)^2 ≤ Fu P Ψ d u ∧
        Fu P Ψ d u ≤ u*pL + 48*(d:ℝ)^2) ∧
      ∀ u : ℕ, 1 ≤ u → er (Real.exp ((2*u:ℕ)*pL - 144*(d:ℝ)^2)) ≤
        FHG.Zper P 0 Fld.zero Ψ d (2*u) := by
  have h := FHGR.step1 (C:=44) (by norm_num) (by omega) (slab_model hd hΦ le_rfl m)
  simpa only [show (44:ℝ)+4=48 by norm_num,show 3*(44:ℝ)+12=144 by norm_num] using h

end concrete

#print axioms bounds
#print axioms slab
#print axioms bounds_model
#print axioms slab_model
#print axioms pressure_model
end FH.P84A
