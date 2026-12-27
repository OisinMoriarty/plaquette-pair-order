/-
Remaining local pressure laws at arbitrarily large widths. Horizontal probes count movements and vertical probes integrate the actual centered occupation.
-/
import FH.DT_Tiny
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

variable {α β : Type} {C' D E : ℝ}

variable {r : ℝ}

variable {K H ρ : ℝ}

def volumeDir (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ)
    (u b : Bool) (h : THist) : Grid m L → ℝ :=
  if u then stream m L t h b else fun z => ∫ s in Set.Ico 0 1, phaseN P m L t h z s

def physical (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (c : Colors i)
    (h : THist) (z : boxRoots m L i c) :=
  block m L q (volumeDir P m L t q.1.1.1 q.1.2.1 h) z

def VolumePressure (P : Params) (Φ : ℕ → History → ℝ) (m i : ℕ) [NeZero m] (C K t : ℝ) : Prop :=
  ∀ (q : Prism i) (c : Colors i), Response P Φ m i C K (physical P m (binsT m) t q c)

def ColumnPressure (P : Params) (Φ : ℕ → History → ℝ) (m i : ℕ) [NeZero m] (C ρ t : ℝ) : Prop :=
  ∀ c : Hues i, ∀ g : flatRoots m (binsT m) i c → Bool,
    ZperF P Φ m 0 (fun h =>
      if ∀ x, g x = true → locks m (binsT m) i t c h x = true then 1 else 0) ≤
    er (Real.exp (P.p*(m:ℝ)^3 + C*fee P m i - ρ*((2:ℝ)^i)^2*tally g))

structure Large (P : Params) (Φ : ℕ → History → ℝ) (m N : ℕ) [NeZero m] (C K ρ t : ℝ) : Prop where
  boxes : ∀ i, N ≤ i → i ≤ Nat.log 2 m → VolumePressure P Φ m i C K t
  checks : ∀ i, N ≤ i → i < Nat.log 2 m → ColumnPressure P Φ m i C ρ t

theorem physical_eq (hd : b₀ ∣ m) (reg : RegT m (0,0) h) (a : t ∈ Set.Ico 0 (dt m L))
    (ht : Clear m L t h) (P : Params) (q : Prism i) (c : Colors i) :
    physical P m L t q c h = avgPr P m L t q c h := by
  have hm : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd (NeZero.pos _) hd)
  have e (u b : Bool) : volumeDir P m L t u b h = corrected P m L t u b h := by
    cases u
    · exact funext (true_occupation hm reg a ht P)
    · rfl
  funext z
  rw [physical,avgPr,avgBoxes,e]

theorem VolumePressure.smooth (hd : b₀ ∣ m) (a : t ∈ Set.Ico 0 (dt m (binsT m)))
    (v : VolumePressure P Φ m i C K t) : ContinuousBoxes P Φ m i C K t := by
  intro q c b hb
  refine le_trans (zf_clear hd (NeZero.pos _) (binsT m) t ?_) (v q c b hb)
  intro h reg ht
  rw [physical_eq hd reg a ht]

theorem VolumePressure.moment (hd : b₀ ∣ m) (a : t ∈ Set.Ico 0 (dt m (binsT m)))
    (hσ : 0 < P.σ) (ms : MeasT Φ m) (p : VolumePressure P Φ m i C K t)
    (hr : 0 < r) (u : 2*r ≤ 1) (hk : 4*K*r ≤ 1) (hi : i ≤ Nat.log 2 m)
    (hH : 0 ≤ H) (fuel : Fuel P Φ m H) (x : 8000/r ≤ E) (y : rich C H r +25 ≤ E) :
    Moment0 P Φ m E i (outer P m (binsT m) t i) := by
  refine Budget.moment hσ (seen_outer _ _ _ _ i) outer_nn (by positivity : 0 < 8000/r) ?_ x y
  refine cover ms (prism_entropy hσ hi) (Y:=fun q h => 2*(Net.cost P m (binsT m) t q h/(8000/r)))
    (fun q => (seen_cost _ _ _ _ _).use (fun x => 2*(x/(8000/r))))
    ((p.smooth hd a).cost hσ ms hr u hk hi hH fuel) ?_
  intro h
  obtain ⟨q,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q : Prism i => Net.cost P m (binsT m) t q h)
  refine ⟨q,?_⟩
  rw [outer,e]

theorem ColumnPressure.moment (hσ : 0 < P.σ) (ms : MeasT Φ m) (hr : 0 < ρ)
    (p : ColumnPressure P Φ m i C ρ t) (hi : i ≤ Nat.log 2 m) (u : 200/ρ ≤ E) (v : C+16+20 ≤ E) :
    Moment0 P Φ m E i (ice m (binsT m) t i) := by
  refine Budget.moment hσ (seen_ice _ _ _ i) ice_nn (by positivity : 0 < 200/ρ) ?_ u v
  let Y := fun (c : Hues i) h => ρ*((2:ℝ)^i)^2*tally (locks m (binsT m) i t c h)
  refine cover ms (hue_entropy hσ hi) (Y:=Y) (fun c => ?_) (fun c => ?_)
    (fun h => cheap_ice hr h _ _ _ _)
  · exact (seen_locks _ _ _ _ c).use (fun w => ρ*((2:ℝ)^i)^2*tally w)
  · exact prescribe ms (seen_locks _ _ _ _ c) (subset_entropy hσ hi c) (p c)
end Net
end FH.DT
#print axioms FH.DT.Net.VolumePressure.moment
#print axioms FH.DT.Net.ColumnPressure.moment

