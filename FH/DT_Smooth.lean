/-
The finite profile argument applies to real-valued occupation averages. Measurability is established directly on every simplex of stamps.
-/
import FH.DT_Averaged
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
theorem cover_exp (ms : MeasT Φ m) [Fintype α] (b : Entropy P m i D α)
    {X : THist → ℝ} {Y : α → THist → ℝ}
    (me : ∀ v, HM fun h => er (Real.exp (Y v h)))
    (a : ∀ v, Budget P Φ m i C (Y v)) (u : ∀ h, ∃ v, X h ≤ Y v h) :
    Budget P Φ m i (C+D) X := by
  refine cover_mass ms b (Y:=fun v h => er (Real.exp (Y v h))) me a ?_
  intro h
  obtain ⟨v,hv⟩ := u h
  exact ⟨v,ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hv)⟩

theorem Response.smooth [Fintype α] [DecidableEq α] {X : THist → α → ℝ}
    (p : Response P Φ m i C K X)
    (ms : MeasT Φ m) (me : Readable X) (hr : 0 < r) (u : 2*r ≤ 1) (hk : 4*K*r ≤ 1)
    (l : (Fintype.card α:ℝ) * ((2:ℝ)^i)^2 ≤ 16 * fee P m i)
    (e : Entropy P m i 64 (α → Coat i)) :
    Budget P Φ m i (C+16*r+64) (fun h => Net.charge i r (X h)) := by
  refine cover_exp ms e (Y:=fun b h => directed K r b (X h)) ?_
    (fun b => p.cost hr u b l) (fun h => encode hr hk i (X h))
  intro b w n ev
  exact (Real.measurable_exp.comp (measurable_const.add
    (Finset.measurable_sum _ fun z _ => (me z w n ev).const_mul _))).ennreal_ofReal

theorem Readable.exp_charge [Fintype α] {X : THist → α → ℝ} (me : Readable X) (i : ℕ) (r : ℝ) :
    HM (fun h => er (Real.exp (charge i r (X h)))) := by
  intro w n ev
  exact (Real.measurable_exp.comp ((Finset.measurable_sum _
    (fun z _ => hf_meas ((me z w n ev).div_const _))).const_mul _)).ennreal_ofReal

def avgPr (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (c : Colors i)
    (h : THist) (z : boxRoots m L i c) := avgBoxes P m L t q h z

def avgCost (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (h : THist) :=
  Mesh.gauge (avgBoxes P m L t q h) (((2:ℝ)^i)^3)

def ContinuousBoxes (P : Params) (Φ : ℕ → History → ℝ) (m i : ℕ) [NeZero m] (C K t : ℝ) : Prop :=
  ∀ (q : Prism i) (c : Colors i), Response P Φ m i C K (avgPr P m (binsT m) t q c)

theorem cheap_avg (hr : 0 < r) (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ)
    (q : Prism i) (h : THist) :
    ∃ c : Colors i, r/1000 * avgCost P m L t q h ≤ charge i r (avgPr P m L t q c h) := by
  let F := avgBoxes P m L t q h
  let g := fun z => hfun (F z / ((2:ℝ)^i)^3)
  obtain ⟨c,hc⟩ := segment_le (color i) g
  have y : ∑ z, g z ≤ 1000 * ((2:ℝ)^i)^3 * ∑ z ∈ boxRoots m L i c, g z :=
    hc.trans (mul_le_mul_of_nonneg_right (color_count i)
      (Finset.sum_nonneg fun x _ => le_min (sq_nonneg _) (abs_nonneg _)))
  refine ⟨c,?_⟩
  rw [← Finset.sum_attach (boxRoots m L i c) g] at y
  change ∑ z, g z ≤ 1000 * ((2:ℝ)^i)^3 * ∑ z : boxRoots m L i c, g z at y
  change r/1000 * ∑ z, g z ≤ r*((2:ℝ)^i)^3*∑ z : boxRoots m L i c, g z
  linarith [mul_le_mul_of_nonneg_left y hr.le]

theorem ContinuousBoxes.budget (hσ : 0 < P.σ) (ms : MeasT Φ m)
    (p : ContinuousBoxes P Φ m i C K t) (hr : 0 < r) (u : 2*r ≤ 1) (hk : 4*K*r ≤ 1)
    (hi : i ≤ Nat.log 2 m) (q : Prism i) :
    Budget P Φ m i (C+16*r+64+30)
      (fun h => r/1000 * avgCost P m (binsT m) t q h) := by
  let X := avgPr P m (binsT m) t q
  have me (c : Colors i) : Readable (X c) := fun z => read_avg P m (binsT m) t q z.val
  refine cover_exp ms (color_entropy hσ hi) (Y:=fun c h => charge i r (X c h))
    (fun c => (me c).exp_charge i r) (fun c => ?_) (cheap_avg hr _ _ _ _ q)
  refine (p q c).smooth ms (me c) hr u hk ?_ (coat_entropy hσ hi c)
  rw [Fintype.card_coe]
  exact price_roots hσ hi c

theorem ContinuousBoxes.base (p : ContinuousBoxes P Φ m i C K t) :
    Budget P Φ m i C (fun _ => 0) := by
  have b := p default default (fun _ => 0) (fun _ => by simp)
  simpa only [Budget,zero_mul,Finset.sum_const_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,add_zero] using b
end Net
end FH.DT
#print axioms FH.DT.Net.ContinuousBoxes.budget
#print axioms FH.DT.Net.ContinuousBoxes.base

