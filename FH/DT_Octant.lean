/-
Maximal dyadic cubes on the integer lattice under an arbitrary local stopping test. Level zero is always available inside the domain, levels one to seven are skipped so that nontrivial cubes are aligned with b₀.
-/
import FH.DT_DivField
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

namespace Oct
open Classical
open Partition
abbrev Spot := ℕ × ℕ × ℕ

structure Pad where
  j : ℕ
  x : ℕ
  y : ℕ
  t : ℕ
  deriving DecidableEq

variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

def Pad.side (p : Pad) := 2 ^ p.j
def Pad.X (p : Pad) := p.x * p.side
def Pad.Y (p : Pad) := p.y * p.side
def Pad.T (p : Pad) := p.t * p.side

def Pad.Fits (p : Pad) (m : ℕ) : Prop :=
  p.X + p.side ≤ m ∧ p.Y + p.side ≤ m ∧ p.T + p.side ≤ m

def cell (u : Spot) (j : ℕ) : Pad :=
  ⟨j,u.1/2^j,u.2.1/2^j,u.2.2/2^j⟩

def space (m : ℕ) : Finset Spot :=
  Finset.range m ×ˢ (Finset.range m ×ˢ Finset.range m)

def region (p : Pad) : Finset Spot :=
  Finset.Ico p.X (p.X+p.side) ×ˢ (Finset.Ico p.Y (p.Y+p.side) ×ˢ Finset.Ico p.T (p.T+p.side))

theorem Pad.pos (p : Pad) : 0 < p.side := by unfold side; positivity

theorem space_mem : u ∈ space m ↔ u.1 < m ∧ u.2.1 < m ∧ u.2.2 < m := by
  simp only [space,Finset.mem_product,Finset.mem_range]

theorem region_mem : u ∈ region p ↔
    p.X ≤ u.1 ∧ u.1 < p.X+p.side ∧ p.Y ≤ u.2.1 ∧ u.2.1 < p.Y+p.side ∧
      p.T ≤ u.2.2 ∧ u.2.2 < p.T+p.side := by
  simp only [region,Finset.mem_product,Finset.mem_Ico,and_assoc]

theorem card_region (p : Pad) : (region p).card = p.side^3 := by
  simp only [region,Finset.card_product,Nat.card_Ico,Nat.add_sub_cancel_left]
  ring

theorem card_space (m : ℕ) : (space m).card = m^3 := by
  simp only [space,Finset.card_product,Finset.card_range]
  ring

theorem Pad.Fits.sub (a : p.Fits m) : region p ⊆ space m := by
  intro v hv
  rw [region_mem] at hv
  rw [space_mem]
  unfold Pad.Fits at a
  omega

theorem div_iff {x : ℕ} (hn : 0 < n) :
    x/n = a ↔ a*n ≤ x ∧ x < a*n+n := by
  rw [← Nat.le_div_iff_mul_le hn,← Nat.succ_mul,← Nat.div_lt_iff_lt_mul hn]
  omega

theorem in_region : u ∈ region p ↔ cell u p.j = p := by
  rcases p with ⟨j,x,y,t⟩
  simp only [region,Finset.mem_product,Finset.mem_Ico,cell,Pad.mk.injEq,true_and,
    Pad.X,Pad.Y,Pad.T,Pad.side,div_iff (by positivity : 0 < 2^j)]

theorem self_region (u : Spot) (j : ℕ) : u ∈ region (cell u j) := in_region.2 rfl

theorem nest (e : cell u j = cell v j) (le : j ≤ k) : cell u k = cell v k := by
  unfold cell at e ⊢
  simp only [Pad.mk.injEq,true_and] at e ⊢
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [pow_add,← Nat.div_div_eq_div_mul,e.1,e.2.1,e.2.2,true_and]

def Allow (m : ℕ) (G : Pad → Prop) (p : Pad) : Prop :=
  p.Fits m ∧ (p.j = 0 ∨ (8 ≤ p.j ∧ G p))

def level (m i : ℕ) (G : Pad → Prop) (u : Spot) :=
  Nat.findGreatest (fun j => Allow m G (cell u j)) i
def pick (m i : ℕ) (G : Pad → Prop) (u : Spot) := cell u (level m i G u)
def leaves (m i : ℕ) (G : Pad → Prop) := (space m).image (pick m i G)

theorem level_le : level m i G u ≤ i := Nat.findGreatest_le _
theorem allow_pick (hu : u ∈ space m) : Allow m G (pick m i G u) := by
  refine Nat.findGreatest_spec (P:=fun j => Allow m G (cell u j)) (Nat.zero_le i) ?_
  refine ⟨?_,Or.inl rfl⟩
  rw [space_mem] at hu
  simpa only [cell,Pad.Fits,Pad.X,Pad.Y,Pad.T,Pad.side,pow_zero,Nat.div_one,mul_one] using hu

theorem pick_max (le : j ≤ i) (a : Allow m G (cell u j)) : j ≤ level m i G u :=
  Nat.le_findGreatest (P:=fun k => Allow m G (cell u k)) le a

theorem pick_level (hu : u ∈ space m) (hv : v ∈ space m)
    (h : v ∈ region (pick m i G u)) : level m i G v = level m i G u := by
  have e : cell v (level m i G u) = cell u (level m i G u) := in_region.1 h
  have k : level m i G u ≤ level m i G v := pick_max level_le (e.symm ▸ allow_pick hu)
  have b := nest e k
  exact le_antisymm (pick_max level_le (b ▸ allow_pick hv)) k

theorem leaf_allow (hp : p ∈ leaves m i G) : Allow m G p := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.1 hp
  exact allow_pick hu

theorem pick_leaf (hu : u ∈ space m) : pick m i G u ∈ leaves m i G :=
  Finset.mem_image_of_mem _ hu

theorem leaf_point (hp : p ∈ leaves m i G) (hv : v ∈ region p) :
    pick m i G v = p := by
  have h := (leaf_allow hp).1.sub hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.1 hp
  unfold pick
  rw [pick_level hu h hv]
  exact in_region.1 hv

theorem fiber (hp : p ∈ leaves m i G) :
    (space m).filter (fun v => pick m i G v = p) = region p := by
  ext v
  rw [Finset.mem_filter]
  exact ⟨fun ⟨_,h⟩ => h ▸ self_region _ _, fun hv => ⟨(leaf_allow hp).1.sub hv,leaf_point hp hv⟩⟩

theorem transfer (m i : ℕ) (G : Pad → Prop) (f : Pad → ℝ) :
    ∑ p ∈ leaves m i G, (p.side:ℝ)^3 * f p =
      ∑ u ∈ space m, f (pick m i G u) := by
  rw [← Finset.sum_fiberwise_of_maps_to (t:=leaves m i G) (g:=pick m i G) (fun _ h => pick_leaf h)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_congr rfl (g:=fun _ => f p) (fun u h => congrArg f (Finset.mem_filter.1 h).2),
    fiber hp,Finset.sum_const,card_region,nsmul_eq_mul,Nat.cast_pow]

end Oct
end FH.DT
#print axioms FH.DT.Oct.transfer

