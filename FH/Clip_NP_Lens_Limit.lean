/-
Continuity for the actual potential on the prescribed concrete model,
summed over all supports meeting an arbitrary test set, at any history
with simple free clocks. In particular, this gives an exact equality when
the letters differ only on a countable set of instants and the moves agree.
-/
import FH.Clip_NP_Lens_Iter
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret s.g d J} {b : ℕ → Ret s.g d J} {Y : ℕ → Set ℝ}
  {X : Finset (RC d J)} {G : Finset (MkB d J)}

theorem energy (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i < k, General.Good s i) (hc : (Tail Y)ᶜ.Countable)
    (H : Approx Finset.univ Y a b) (X : Finset (RC d J)) (G : Finset (MkB d J)) :
    Tendsto (fun m => (s.S d J hor k).1.on X 0 (b m).1 G) atTop
      (𝓝 ((s.S d J hor k).1.on X 0 a.1 G)) := by
  have p := prior hv hp hor false prev
  have h := all_stages hv hp hor prev
  exact series (CN.thin_ok hv.hc hv.hA) hv.h1 p.c17 (fun i => (p.pot i).1) X G a b
    (fun i _ => h i Y a b hc (H.mono (Finset.subset_univ _)) G)

theorem fixed (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i < k, General.Good s i) {T : Set ℝ} {a' : Ret s.g d J}
    (hc : Tᶜ.Countable) (H : Compare Finset.univ T a.1 a'.1)
    (X : Finset (RC d J)) (G : Finset (MkB d J)) :
    (s.S d J hor k).1.on X 0 a.1 G = (s.S d J hor k).1.on X 0 a'.1 G := by
  have ct : (Tail fun _ => T)ᶜ.Countable :=
    hc.mono (fun _ h u => h (Filter.Eventually.of_forall fun _ => u))
  exact tendsto_nhds_unique (energy (a:=a) (b:=fun _ => a') hv hp hor prev ct
    (Filter.Eventually.of_forall fun _ => H) X G) tendsto_const_nhds

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.energy
#print axioms FH.RiskH.NP.Lens.fixed
