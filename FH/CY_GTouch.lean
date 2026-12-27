/-
A lifted free move meeting a trial wall belongs to the finite window, and has a unique address.
-/
import FH.CY_GHalo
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

open FH.RiskH.Translate
open FHG (V3 cand Q3 shV)
variable {a₀ : V3} {v : Cv8} {u r : ℝ}

open FHG (Node pt shNode anchorG liftWindow)
open FHG.Anchor (Inner Copy Index keys ix label)
variable {Q : Box}

open FH.HX.Sh
variable {V : CbB d J} {δ : ℤ} {c c' : Copy} {q₀ : Site} {b : Bool}
  {α β α' β' : Letter} {e : FreeEvent}

attribute [local irreducible] FHG.cps

def atSite (d : ℕ) (c : Copy) (x : Site) : Site :=
  (x.1+c.1*d,x.2+c.2.1*d)

def Touch (Q : Box) (d J : ℕ) (x : Site) (b : Bool) (t : ℝ) (c : Copy) : Prop :=
  t+c.2.2*J ∈ Set.Ioo Q.t0 Q.t1 ∧
    (atSite d c x ∈ Q.sites ∨ nbr (atSite d c x) b ∈ Q.sites)

omit [NeZero d] [NeZero J] in
theorem shift_room {x m : ℤ} (hx : 0 ≤ x ∧ x < (d:ℤ))
    (hc : -(d:ℤ)-1 ≤ x + m*d ∧ x + m*d < 2*d+1) : -2 ≤ m ∧ m ≤ 2 := by
  constructor
  · by_contra! hm
    have := mul_le_mul_of_nonneg_right (show m ≤ -3 by omega) (show 0 ≤ (d:ℤ) by omega)
    linarith
  · by_contra! hm
    have := mul_le_mul_of_nonneg_right (show 3 ≤ m by omega) (show 0 ≤ (d:ℤ) by omega)
    linarith

omit [NeZero d] [NeZero J] in
theorem Touch.mem (h : Touch Q d J q₀ b t c) (hw : Inner d J Q)
    (hx : q₀ ∈ (tbox d 1).sites) (ht : t ∈ Set.Ioo 0 (J:ℝ)) : c ∈ keys := by
  rw [mem_dom] at hx
  have hz : ∃ y ∈ Q.sites, |y.1-(atSite d c q₀).1| ≤ 1 ∧ |y.2-(atSite d c q₀).2| ≤ 1 := by
    rcases h.2 with h|h
    · exact ⟨_,h,by simp,by simp⟩
    exact ⟨_,h,by cases b <;> simp [nbr],by cases b <;> simp [nbr]⟩
  obtain ⟨y,hy,hy₁,hy₂⟩ := hz
  obtain ⟨p,q,r⟩ := hw (.phys y (t+c.2.2*J) .e .e 0 none) ⟨hy,h.1⟩
  change -(J:ℝ) ≤ t+c.2.2*J ∧ t+c.2.2*J < 2*J at r
  have ht' := FHG.Anchor.shift_tm ⟨ht.1.le,ht.2⟩ r
  simp only [FHG.Node.site,abs_le,atSite] at p q hy₁ hy₂
  rw [FH.R4.mem_cps (by norm_num)]
  exact ⟨shift_room hx.1 (by omega),shift_room hx.2 (by omega),by omega⟩

omit [NeZero d] [NeZero J] in
theorem Touch.foot (h : Touch Q d J q₀ b t c) (hn : Nest V.1 Q) :
    atSite d c q₀ ∈ V.1.sites ∧ nbr (atSite d c q₀) b ∈ V.1.sites := by
  rcases h.2 with h|h
  · exact ⟨hn.sub h, hn.nbr _ h _ (by cases b <;> simp [nbr]) (by cases b <;> simp [nbr])⟩
  exact ⟨hn.nbr _ h _ (by rw [abs_sub_comm];cases b <;> simp [nbr])
    (by rw [abs_sub_comm];cases b <;> simp [nbr]),hn.sub h⟩

omit [NeZero d] [NeZero J] in
theorem site_red (d : ℕ) (c : Copy) (x : Site) : redT d (atSite d c x) = redT d x := by
  simp [redT,atSite]

theorem Touch.unique (h : Touch Q d J q₀ b t c) (h' : Touch Q d J q₀ b t c')
    (hn : Nest V.1 Q) (ht : t ∈ Set.Ioo 0 (J:ℝ)) : c = c' := by
  have he := tp_injOn V.1 (width V).1.le (width V).2.1.le
    (h.foot hn).1 (h'.foot hn).1 (tp_red.mpr ((site_red _ _ _).trans (site_red _ _ _).symm))
  have he' := (own_clock hn ht h.1).trans (own_clock hn ht h'.1).symm
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hj : (J:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne J
  simp only [atSite,Prod.mk.injEq,add_right_inj,mul_left_inj' hd] at he
  rw [add_right_inj,mul_left_inj' hj,Int.cast_inj] at he'
  exact Prod.ext he.1 (Prod.ext he.2 he')

#print axioms Touch.unique
end FH.CY.GT
