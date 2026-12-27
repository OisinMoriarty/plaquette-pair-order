/-
A node inside a trial box lies within 2r of its centre. Conversely a
node less than r/10 away is strictly inside, including in time.
-/
import FH.Trials_Actions
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}

variable {u v : FHG.Node}

theorem outer_axis {x p : ℤ} {n : ℕ} {s t : ℝ}
    (hr : 3000 ≤ r) (hs : s ≤ 2*r) (hL : |(n:ℝ)-s| ≤ 128)
    (hc : |(p:ℝ)+((n:ℝ)-1)/2-t| ≤ s/8+257)
    (hx : p ≤ x ∧ x < p + (n:ℤ)) : |(x:ℝ)-t| ≤ 2*r := by
  have hl : (p:ℝ) ≤ x := by exact_mod_cast hx.1
  have hu : (x:ℝ) < p + (n:ℝ) := by exact_mod_cast hx.2
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hL,abs_le.mp hc]

theorem inner_axis {x p : ℤ} {n : ℕ} {s t : ℝ}
    (hr : 3000 ≤ r) (hs : r ≤ s) (hL : |(n:ℝ)-s| ≤ 128)
    (hc : |(p:ℝ)+((n:ℝ)-1)/2-t| ≤ s/8+257)
    (hx : |(x:ℝ)-t| ≤ r/10) : p ≤ x ∧ x < p + (n:ℤ) := by
  have hl : (p:ℝ) ≤ x := by linarith [abs_le.mp hL,abs_le.mp hc,abs_le.mp hx]
  have hu : (x:ℝ) < p + (n:ℝ) := by linarith [abs_le.mp hL,abs_le.mp hc,abs_le.mp hx]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem outer_node (hr : 3000 ≤ r) (ht : Tb a r Q) (hu : u.In Q) :
    FHG.pt u ∈ FHG.Q3 a (2*r) := by
  obtain ⟨hs,hl,hh⟩ := hu
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at hs
  refine ⟨outer_axis hr ht.s1.2 ht.L.2 ht.x1 hs.1,
    outer_axis hr ht.s1.2 (by rw [← ht.L.1];exact ht.L.2) ht.x2 hs.2,?_⟩
  change |u.time-a.2.2| ≤ _
  unfold Box.t1 at hh
  rw [abs_le]
  constructor <;> linarith [ht.len,abs_le.mp ht.t,ht.s1]

theorem inner_node (hr : 3000 ≤ r) (ht : Tb a r Q)
    (hu : FHG.pt u ∈ FHG.Q3 a (r/10)) : u.In Q := by
  obtain ⟨ha,hb,hc⟩ := hu
  refine ⟨?_,?_⟩
  · simp only [Box.sites,Finset.mem_product,Finset.mem_Ico]
    exact ⟨inner_axis hr ht.s1.1 ht.L.2 ht.x1 ha,
      inner_axis hr ht.s1.1 (by rw [← ht.L.1];exact ht.L.2) ht.x2 hb⟩
  · change |u.time-a.2.2| ≤ _ at hc
    unfold Box.t1
    constructor <;> linarith [ht.len,abs_le.mp ht.t,abs_le.mp hc,ht.s1]

theorem step_axis {x y t : ℝ} {p : ℕ} [NeZero p] (hr : 3000 ≤ r)
    (hp : 200*r ≤ p) (hx : |x-t| ≤ 2*r) (he : |x-y| ≤ 4)
    (hy : |cdf p (x-t)| ≤ r/20+10) : |y-t| ≤ r/10 := by
  have hm : x-t = cdf p (x-t) := by
    refine period_unique (J:=p) (x:=x-t) (i:=0) (j:=-round ((x-t)/p)) ?_ ?_ ?_ ?_
    · simp
    · unfold cdf;push_cast;ring
    all_goals linarith [abs_le.mp hx,abs_le.mp hy]
  rw [← hm] at hy
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hy,abs_le.mp he]
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.inner_node
#print axioms FH.RiskH.Tests.outer_node

