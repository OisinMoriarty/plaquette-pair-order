/-
Evaluation at arbitrary cover times, including seams, uses only the prefix of one period.
-/
import FH.CY_GTape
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

def untilE (t : ℝ) (T : List En) := T.filter fun q => decide (q.1 ≤ t)

theorem until_append (t : ℝ) (l r : List En) :
    untilE t (l ++ r) = untilE t l ++ untilE t r := List.filter_append l r

theorem until_self (t : ℝ) (k : ℤ) (J : ℕ) (T : List En) :
    untilE (t+k*J) (T.map (shE J k)) = (untilE t T).map (shE J k) := by
  simp only [untilE,List.filter_map,Function.comp_def,shE,add_le_add_iff_right]

theorem Within.before (h : Within J T) (ht : 0 ≤ t) {k j : ℤ} (hj : j < k) :
    untilE (t+k*J) (T.map (shE J j)) = T.map (shE J j) := by
  apply List.filter_eq_self.mpr
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have hk : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
  have hm := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg J : 0 ≤ (J:ℝ))
  simp only [shE,decide_eq_true_eq]
  linarith [(h p hp).2]

theorem Within.after (h : Within J T) (ht : t < J) (hj : ∀ j ∈ K, m₁ < j) :
    untilE (t+m₁*J) (K.flatMap fun j => T.map (shE J j)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hq',hs⟩ := List.mem_filter.mp hq
  obtain ⟨j,hj',hp⟩ := List.mem_flatMap.mp hq'
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  have hk : (m₁:ℝ)+1 ≤ j := by exact_mod_cast hj j hj'
  have hm := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg J : 0 ≤ (J:ℝ))
  simp only [shE,decide_eq_true_eq] at hs
  linarith [(h p hp').1]

theorem Within.upto (h : Within J T) (ht : 0 ≤ t ∧ t < J)
    (hc : chain T α = some α) (hk : K.Pairwise (· < ·)) (hm : m₁ ∈ K) :
    chain (untilE (t+m₁*J) (K.flatMap fun j => T.map (shE J j))) α =
      chain (untilE t T) α := by
  induction K with
  | nil => contradiction
  | cons j l ih =>
    rw [List.flatMap_cons,until_append]
    obtain ⟨hj,hl⟩ := List.pairwise_cons.mp hk
    rcases List.mem_cons.mp hm with rfl|hm
    · rw [until_self,h.after ht.2 hj,List.append_nil,FH.R4.chain_sh]
    rw [h.before ht.1 (hj m₁ hm),FH.R4.chain_append,FH.R4.chain_sh,hc,Option.bind_some]
    exact ih hl hm

theorem Within.cover [NeZero J] (h : Within J T) (hc : chain T α = some α)
    (ht : -(J:ℝ) ≤ t ∧ t ≤ 2*J) :
    chain (untilE t (FH.CY.GT.passes J T)) α = chain (untilE (md J t) T) α := by
  obtain ⟨k,he⟩ := md_ex (J:=J) t
  have hs := md_pos (J:=J) t
  have hp : 0 < (J:ℝ) := dpos
  have hk : -k ∈ laps := by
    rw [mem_laps]
    constructor
    · by_contra! a
      have : 3 ≤ (k:ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
      nlinarith [ht.1,hs.2]
    by_contra! a
    have : (k:ℝ) ≤ -3 := by exact_mod_cast (show k ≤ -3 by omega)
    nlinarith [ht.2,hs.1]
  have hh := h.upto hs hc laps_sort hk
  rw [show md J t + ((-k:ℤ):ℝ)*J = t by rw [he,Int.cast_neg];ring] at hh
  exact hh

#print axioms Within.cover
end FH.CY.GT
