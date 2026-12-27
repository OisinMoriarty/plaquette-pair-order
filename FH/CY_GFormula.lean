/-
Exact one-slice comparison. A zero matrix element forces zero weight on both sides, including at tied prescribed clocks.
-/
import FH.CY_GPartition
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

open FH.PD (taR wR)
open FHG (er)

open FH.AR (Simp simp_meas)
open FHG (THist weightT skewF)
variable {Φ : FHG.MPot} {A : HB d J → ℝ≥0∞} {B : FHG.THist → ℝ≥0∞}

def energy (Φ : FHG.MPot) (H : FHG.THist) := FHG.PhiT Φ H.d H.J H.w H.base H.G.marks

def Fits (G : Finset (MkB d J)) (Γ : FHG.Graph) :=
  (prescribed Γ).Perm ((unB G).map toTimed) ∧ charged Γ = srcs G

theorem tour_fits (h : Fine G l) : Fits G (tour l) :=
  ⟨prescribed_perm h,charged_eq h⟩

omit [NeZero J] in
theorem fits_empty : Fits (d:=d) (J:=J) ∅ .empty := by
  simp [Fits,prescribed,charged,FHG.Graph.empty,srcs,unB]

theorem tor_bill (hp : Fits G Γ) (hd : 2 ≤ d) (k : Can J (hc (unB G) w ev ts))
    (P : Params) (g : ℝ) (f : FHG.Fld) (Φ : FHG.MPot) :
    weightT P g f Φ (trial d J w Γ ts ev) =
      if cls J (hc (unB G) w ev ts) then
        bill P g f J ev ts (ocR J (hc (unB G) w ev ts) fun _ _ => True)
          (energy Φ (trial d J w Γ ts ev))
      else 0 := by
  have hr := (read_hc (ts:=ts) (ev:=ev) (w:=w) hp.1).closes hd k
  unfold weightT
  have e : ((∀ i, FHG.okT d (ev i).1) ∧ Closes d w (raw Γ ts ev)) ↔
      cls J (hc (unB G) w ev ts) := (and_iff_right fun i => evo_mem.mp (ev i).2).trans hr
  split_ifs with r c c
  · rw [occupation_match hp.1 hd k c];rfl
  · exact (c (e.mp r)).elim
  · exact (r (e.mpr c)).elim
  · rfl

theorem formula (hp : Fits G Γ) (hd : 2 ≤ d) (k : Can J (hc (unB G) w ev ts))
    (P : Params) (hg : 0 ≤ g) (hs : |f.s| ≤ 1/2) (Φ : FHG.MPot) (B : FHG.THist → ℝ≥0∞) :
    torTerm P g f Φ d J Γ B w n ev ts =
      let ω := hc (unB G) w ev ts
      let H := trial d J w Γ ts ev
      if cls J ω then density P J g ω * (total P f J ω (energy Φ H) * B H) else 0 := by
  dsimp only [torTerm]
  rw [tor_bill hp hd k,hp.2]
  split_ifs
  · rw [← mul_assoc,← mul_assoc,pay _ hg hs]
  · simp

#print axioms formula
end FH.CY.GT
