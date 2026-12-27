/-
Pointwise sorted word tracks for lifted histories, with complete runs at every site.
-/
import FH.CY_GMulti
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
omit [NeZero d] [NeZero J]

open FHG (winS shU liftH)
open FH.R4 (En UV Nice shE)
variable {A₀ A₁ : Timed} {p₀ p₁ : Unit1}

variable {T : List En} {K : List ℤ} {m₁ : ℤ}

def Within (J : ℕ) (T : List En) := ∀ p ∈ T, 0 < p.1 ∧ p.1 < J

theorem GoodList.range (h : GoodList d J L) (z : Site) :
    Within J (TV (chron (reduced d L)) z) := by
  intro p hp
  obtain ⟨a,ha,_,_,_,rfl⟩ := mem_reduced.mp hp
  exact h.time _ ha

theorem laps_sort : laps.Pairwise (· < ·) := by decide

theorem Within.passes (h : Within J T) (hs : Srt T) : Srt (passes J T) := by
  rw [Srt,FH.CY.GT.passes,List.pairwise_flatMap]
  constructor
  · intro k _
    rw [List.pairwise_map]
    exact hs.imp fun e => by simpa only [shE,add_lt_add_iff_right] using e
  refine laps_sort.imp fun {k j} hkj p hp q hq => ?_
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hq
  have hk : (k:ℝ)+1 ≤ j := by exact_mod_cast hkj
  have hm := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg J : 0 ≤ (J:ℝ))
  simp only [shE]
  linarith [(h p hp').2,(h q hq').1]

theorem GoodList.exact_track (h : GoodList d J L) (hd : 0 < d) (hw : winS d z) :
    TV (chron (spread d J L)) z = passes J (TV (chron (reduced d L)) (redT d z)) := by
  refine (h.sort_spread hd _).eq ((h.range _).passes
    (FH.R4.srt_chron (h.one _) (h.dst _))) fun p => ?_
  rw [h.mem hd,and_iff_right hw]

theorem periodic_word (hd : 0 < d) (w : PA.KT d) (z : Site) :
    FHG.perW w (redT d z) = FHG.perW w z := by
  simp [FHG.perW,redT,hd]

theorem GoodList.nice (h : GoodList d J L) (hd : 0 < d)
    (hc : ∀ z, chain (TV (chron (reduced d L)) z) (FHG.perW w z) =
      some (FHG.perW w z)) : Nice (liftH d J (FHG.perW w) L) := by
  change Nice ⟨_,chron (spread d J L)⟩
  refine ⟨fun x a ha => h.one_spread x a ((FH.R4.chron_perm _).mem_iff.mp ha),
    fun x => (FH.R4.chron_perm _).symm.pairwise (h.dst_spread hd x)
      (fun h u v => (h v u).symm),h.sort_spread hd,?_⟩
  intro x
  refine ⟨FHG.perW w x,?_⟩
  dsimp only
  by_cases hx : winS d x
  · rw [h.exact_track hd hx]
    have he := hc (redT d x)
    rw [periodic_word hd] at he
    exact FH.R4.chain_rep he _
  have hz : TV (chron (spread d J L)) x = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun p hp => hx ((h.mem hd x p).mp hp).1
  rw [hz];rfl

#print axioms GoodList.nice
end FH.CY.GT
