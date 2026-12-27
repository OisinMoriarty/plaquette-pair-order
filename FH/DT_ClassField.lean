/-
Both the box locations and the rectangular shapes can be chosen after seeing a history. Only deterministic piecewise constant pressure bounds enter the result.
-/
import FH.DT_Linear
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

variable {K : ℝ}

def probes (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (c : Colors i)
    (h : THist) (z : boxRoots m L i c) := boxes P m L t q h z

theorem seen_probes (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ)
    (q : Prism i) (c : Colors i) : Seen (probes P m L t q c) :=
  (seen_boxes P m L t q).use (fun f (z : boxRoots m L i c) => f z)

def Piecewise (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) [NeZero m] (C K t : ℝ) : Prop :=
  ∀ i ≤ Nat.log 2 m, ∀ (q : Prism i) (c : Colors i),
    Response P Φ m i C K (probes P m (binsT m) t q c)

theorem cheap_cost (hr : 0 < r) (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ)
    (q : Prism i) (h : THist) :
    ∃ c : Colors i, 2*(cost P m L t q h/(2000/r)) ≤ charge i r (probes P m L t q c h) := by
  let F := boxes P m L t q h
  let g := fun z => hfun (F z / ((2:ℝ)^i)^3)
  obtain ⟨c,hc⟩ := segment_le (color i) g
  have y : ∑ z, g z ≤ 1000 * ((2:ℝ)^i)^3 * ∑ z ∈ boxRoots m L i c, g z :=
    hc.trans (mul_le_mul_of_nonneg_right (color_count i)
      (Finset.sum_nonneg fun x _ => le_min (sq_nonneg _) (abs_nonneg _)))
  refine ⟨c,?_⟩
  rw [← Finset.sum_attach (boxRoots m L i c) g] at y
  change ∑ z, g z ≤ 1000 * ((2:ℝ)^i)^3 * ∑ z : boxRoots m L i c, g z at y
  rw [div_div_eq_mul_div,cost,Mesh.gauge,Nat.cast_pow,Nat.cast_ofNat]
  change 2*((∑ z, g z)*r/2000) ≤ r*((2:ℝ)^i)^3*∑ z : boxRoots m L i c, g z
  linarith [mul_le_mul_of_nonneg_left y hr.le]

theorem Piecewise.cost (hσ : 0 < P.σ) (ms : MeasT Φ m) (p : Piecewise P Φ m C K t)
    (hr : 0 < r) (u : 2*r ≤ 1) (hk : 4*K*r ≤ 1) (hi : i ≤ Nat.log 2 m)
    (q : Prism i) : Budget P Φ m i (C+16*r+64+30)
      (fun h => 2*(Net.cost P m (binsT m) t q h/(2000/r))) := by
  let X := probes P m (binsT m) t q
  refine cover ms (color_entropy hσ hi) (Y:=fun c h => charge i r (X c h)) (fun c => ?_)
    (fun c => ?_) (cheap_cost hr _ _ _ _ q)
  · exact (seen_probes P m (binsT m) t q c).use (charge i r)
  · refine (p i hi q c).charge ms (seen_probes _ _ _ _ _ _) hr u hk ?_ (coat_entropy hσ hi c)
    rw [Fintype.card_coe]
    exact price_roots hσ hi c

theorem Piecewise.large (hσ : 0 < P.σ) (ms : MeasT Φ m) (p : Piecewise P Φ m C K t)
    (hr : 0 < r) (u : 2*r ≤ 1) (hk : 4*K*r ≤ 1) (hi : i ≤ Nat.log 2 m) :
    Budget P Φ m i (C+16*r+64+30+25)
      (fun h => 2*(outer P m (binsT m) t i h/(2000/r))) := by
  refine cover ms (prism_entropy hσ hi) (Y:=fun q h => 2*(Net.cost P m (binsT m) t q h/(2000/r)))
    (fun q => (seen_cost _ _ _ _ _).use (fun x => 2*(x/(2000/r)))) (p.cost hσ ms hr u hk hi) ?_
  intro h
  obtain ⟨q,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q : Prism i => Net.cost P m (binsT m) t q h)
  refine ⟨q,?_⟩
  rw [outer,e]

theorem Piecewise.energy (hσ : 0 < P.σ) (ms : MeasT Φ m) (p : Piecewise P Φ m C K t)
    (hr : 0 < r) (u : 2*r ≤ 1) (hk : 4*K*r ≤ 1) (b : 2000/r ≤ E)
    (x : C+16*r+64+30+25 ≤ E) : Energy P Φ m E t := by
  refine ⟨outer P m (binsT m) t, fun h _ _ => outer_bound _ _ _ _ _ _,fun i hi => ?_⟩
  exact (p.large hσ ms hr u hk hi).moment hσ (seen_outer _ _ _ _ _) outer_nn (by positivity) b x
end Net
end FH.DT
#print axioms FH.DT.Net.Piecewise.energy

