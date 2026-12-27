/- The activity estimate applies to a finite family at a volume-to-area ratio absorbing the local boundary losses. -/
import FH.I17_Menu
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
open FH.T
variable {Y : Fixd} {β γ L α Df0 CA q R₀ θ Z : ℝ} {W : Wit}
    {md : Mode} {ℓ : ℝ≥0∞} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.QG.SH.Gauge
variable {r u C L₁ L₂ : ℝ}
open FH.QG.SH.MF.Tr
variable {p M : ℝ} {fl : FreeList} {t : Boxes ι} {μ : Mean}

structure Family (Y : Fixd) (Q : Box) (σ u C : ℝ) (I : Finset ι) (B : ι → Box) : Prop where
  sep : (I : Set ι).PairwiseDisjoint fun i => region (B i)
  sub : ∀ i ∈ I, region (B i) ⊆ region Q
  fee : ∀ i ∈ I, C * (wide (B i) u ^ 2 * u^σ) ≤ Y.pst/16 * (B i).vol

variable {σ : ℝ} {U : Finset ι}

def Family.fields (h : Family Y Q σ u C I B) (hU : U ⊆ I) (hb : n3 b ≤ 1) : Boxes ι where
  I := U
  R := B
  z := fun _ => 0
  b := b
  sep := h.sep.subset hU
  small := hb
  unit := fun _ _ => by simpa using hb

theorem Family.cost (h : Family Y Q σ u C I B) (hU : U ⊆ I) (hb : n3 b ≤ 1) :
    C * ((h.fields hU hb).area u * u^σ) ≤ ∑ i ∈ U, Y.pst/16 * (B i).vol := by
  simp only [Boxes.area,fields,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => h.fee i (hU hi)

theorem family_paid (hh : Family Y Q σ u C I B) (hb : n3 b ≤ 1) (hn : 0 ≤ L)
    (h : ∀ t : Boxes ι, (∀ i ∈ t.I, t.z i = 0) → t.b = b →
      μ.E (fun fl => BP.E (test Y Y.pst t Q fl)) ≤ BP.E (L + C * (t.area u * u^σ))) :
    Paid μ (collect Y I B) (L + I.card + 1) := by
  refine collect_paid hn ?_
  intro U hU
  have hs := Finset.mem_powerset.mp hU
  let t := hh.fields hs hb
  have z := h t (fun _ _ => rfl) rfl
  have mz := subtract (f:=test Y Y.pst t Q) z (C * (t.area u * u^σ))
  rw [add_sub_cancel_right] at mz
  refine (μ.mono ?_).trans mz
  intro fl _
  refine BP.E_le ?_
  rw [earn_test Y t fl (fun i hi => hh.sub i (hs hi))]
  change (∑ i ∈ U, earn Y (B i) fl) ≤
    (∑ i ∈ U, earn Y (B i) fl) + (∑ i ∈ U, Y.pst/16 * (B i).vol) - _
  exact le_sub_iff_add_le.mpr (add_le_add le_rfl (hh.cost hs hb))

theorem Law.paid (h : Law rk Y c W γ α L C) (a : Sample rk c W)
    (hb : n3 W.b ≤ 1) (hm : (mesh 0:ℝ) ≤ u) (hd : u ≤ c.D/2)
    (hh : Family Y W.Q c.P.σ u C I B) (hn : 0 ≤ bill α L c W γ u) :
    Paid a.mean (collect Y I B) (bill α L c W γ u + I.card + 1) := by
  refine family_paid hh hb hn ?_
  intro t hz ht
  rw [a.eq]
  exact h u hm hd ι t hz ht

#print axioms Law.paid
end FH.I17
