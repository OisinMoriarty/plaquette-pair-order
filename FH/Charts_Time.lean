/-
Time identities for spoke and vertical edge ends. Compare congruent
locations in the parent interval plus one unit. This argument does not
require the parent to use the original time chart of the primitive.
-/
import FH.Charts_Depth
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Charts
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Wire Classical
open FHG (V3)
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {V : CbB d J}
variable {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
variable {x y : Pl d} {t : ℝ} {j : Fin J}

omit [NeZero d] [NeZero J] in
theorem span (V : CbB d J) : V.1.len + 1 < J := by
  rw [V.2.1.2.2.2]
  linarith [V.2.2.1,V.2.2.2.2.1]

omit [NeZero J] in
theorem loc_rep (Q : Box) (J : ℕ) (t : ℝ) :
    ∃ i : ℤ, locClock Q J t = t + J*i := by
  refine ⟨-round ((t - (Q.t0 + Q.len/2))/J),?_⟩
  unfold locClock cdf; push_cast; ring

theorem tick_rep (Q : Box) (J : ℕ) [NeZero J] (i : ℤ) :
    ∃ k : ℤ, (tick Q (tj J i) : ℝ) = i + J*k := by
  obtain ⟨k,hk⟩ := emod_lift J i
  obtain ⟨l,hl⟩ := loc_rep Q J (tj J i).val
  change (((tj J i).val):ℝ) = _ at hk
  rw [tick_eq,hl,hk]
  exact ⟨k+l, by push_cast;ring⟩

omit [NeZero d] in
theorem tick_match {i k : ℤ} {u : ℝ}
    (ht : (tick V.1 (tj J i) : ℝ) ∈ Set.Ioo V.1.t0 V.1.t1)
    (hu : u ∈ Set.Ioo V.1.t0 V.1.t1) (h : |((i:ℝ)+J*k)-u| ≤ 1) :
    (tick V.1 (tj J i) : ℝ) = i + J*k := by
  obtain ⟨l,hl⟩ := tick_rep V.1 J i
  have hv : V.1.t1 + 1 < V.1.t0 + J := by unfold Box.t1;linarith [span V]
  exact period_unique hl rfl (by linarith [ht.2,hu.1,abs_le.mp h])
    (by linarith [ht.1,hu.2,abs_le.mp h])

omit [NeZero d] in
theorem step_time (hp : (tick V.1 j : ℝ) ∈ Set.Ioo V.1.t0 V.1.t1)
    (hq : (tick V.1 (tj J ((j:ℕ)+1)) : ℝ) ∈ Set.Ioo V.1.t0 V.1.t1) :
    (tick V.1 (tj J ((j:ℕ)+1)) : ℝ) = tick V.1 j + 1 := by
  obtain ⟨l,hl⟩ := tick_rep V.1 J (j:ℕ)
  rw [Prim.tj_id] at hl
  rw [tick_match (k:=l) hq hp (by rw [hl];push_cast;rw [abs_le];constructor <;> linarith),hl]
  push_cast;ring

omit [NeZero d] in
theorem spoke_time (χ : Bool)
    (hp : (tick V.1 (tj J (lvl χ t)) : ℝ) ∈ Set.Ioo V.1.t0 V.1.t1)
    (hq : locClock V.1 J t ∈ Set.Ioo V.1.t0 V.1.t1) :
    tick V.1 (tj J (lvl χ t)) = ⌊locClock V.1 J t⌋ ∨
    tick V.1 (tj J (lvl χ t)) = ⌈locClock V.1 J t⌉ := by
  obtain ⟨k,hk⟩ := loc_rep V.1 J t
  have h : |(lvl χ t : ℝ)-t| ≤ 1 := by
    unfold lvl
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [Int.floor_le t,Int.lt_floor_add_one t,Int.le_ceil t,Int.ceil_lt_add_one t]
  have h' := tick_match (k:=k) hp hq (by rw [hk,add_sub_add_right_eq_sub];exact h)
  have hl : tick V.1 (tj J (lvl χ t)) = lvl χ t + (J:ℤ)*k := by exact_mod_cast h'
  rw [hl,hk,show (J:ℝ)*k = ((↑((J:ℤ)*k)):ℝ) by push_cast;rfl,
    Int.floor_add_intCast,Int.ceil_add_intCast]
  cases χ
  · exact .inl rfl
  · exact .inr rfl
end FH.RiskH.Charts
#print axioms FH.RiskH.Charts.spoke_time

