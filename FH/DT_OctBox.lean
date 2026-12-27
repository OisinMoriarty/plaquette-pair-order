/-
The maximal cubes give a Dv of the periodic fundamental box. Each positive level is a GCube in the KQ pressure convention.
-/
import FH.DT_Octant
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
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

def Pad.box (p : Pad) : Box :=
  ⟨p.X,p.Y,p.side,p.side,p.T,p.side,p.side,⟨(0,0),false,false,false⟩,by exact_mod_cast p.pos⟩

def walls (m : ℕ) : Set ℝ := (fun k : ℕ => (k:ℝ)) '' (↑(Finset.range (m+1)) : Set ℕ)
def place (x : Site) (t : ℝ) : Spot := (x.1.toNat,x.2.toNat,⌊t⌋₊)

theorem Pad.vol (p : Pad) : p.box.vol = (p.side:ℝ)^3 := by
  unfold Box.vol Pad.box
  dsimp only
  ring
theorem Pad.width (p : Pad) : p.box.s = p.side := rfl
theorem Pad.fin (p : Pad) : p.box.t1 = (↑(p.T + p.side) : ℝ) := by
  rw [Nat.cast_add]
  rfl

theorem Pad.gc (p : Pad) (b : 8 ≤ p.j) : FH.KQ.GCube (2^(p.j-8)) p.box := by
  let w := 2^(p.j-8)
  have d : p.side = b₀*w := by
    change 2^p.j = 2^8 * 2^(p.j-8)
    rw [← pow_add,Nat.add_sub_of_le b]
  have ex (x : ℕ) : (↑(x*p.side):ℤ) = b₀ * (↑(x*w):ℤ) := by rw [d]; push_cast; ring
  have ey : (↑(p.T):ℝ) = (b₀:ℝ) * ((↑(p.t*w):ℤ):ℝ) := by
    rw [Pad.T,d]; push_cast; ring
  have lat : p.box.OnLattice := by
    change ((b₀:ℤ) ∣ (↑p.X:ℤ) - 0) ∧ ((b₀:ℤ) ∣ (↑p.Y:ℤ) - 0) ∧ b₀ ∣ p.side ∧ b₀ ∣ p.side
    rw [sub_zero,sub_zero]
    exact ⟨⟨_,ex _⟩,⟨_,ex _⟩,⟨_,d⟩,⟨_,d⟩⟩
  have d' : (p.side:ℝ) = (b₀:ℝ)*w := by exact_mod_cast d
  exact ⟨⟨lat,rfl,by rw [show (p.box.L1:ℝ) = p.box.s by rfl,sub_self,abs_zero]; positivity,rfl⟩,
    d',d',↑(p.x*w),↑(p.y*w),↑(p.t*w),ex _,ex _,ey⟩

theorem domains (hp : p ∈ leaves m i G) : PieceDomain m p.box := by
  obtain ⟨u,a|⟨b,_⟩⟩ := leaf_allow hp
  · left
    have s : p.side = 1 := by rw [Pad.side,a,pow_zero]
    simp only [Pad.vol,Pad.width,show p.box.len = (p.side:ℝ) by rfl,s,Nat.cast_one,one_pow,and_self]
  · right
    refine ⟨_,Nat.one_le_pow _ _ (by decide),p.gc b,?_⟩
    rw [Pad.width]
    have : p.side ≤ m := le_trans (Nat.le_add_left _ _) u.2.2
    exact_mod_cast this

theorem pt_box {x : Site} {t : ℝ} (hx : x ∈ p.box.sites)
    (ht : p.box.t0 < t ∧ t < p.box.t1) : place x t ∈ region p := by
  have a : (p.X:ℤ) ≤ x.1 ∧ x.1 < (p.X:ℤ) + p.side ∧
      (p.Y:ℤ) ≤ x.2 ∧ x.2 < (p.Y:ℤ) + p.side := by
    obtain ⟨⟨a,b⟩,c,d⟩ := mem_s.1 hx
    exact ⟨a,b,c,d⟩
  have u : (p.T:ℝ) < t := ht.1
  have v := ht.2
  rw [Pad.fin] at v
  have t0 := lt_of_le_of_lt (Nat.cast_nonneg _) u
  rw [region_mem]
  exact ⟨by dsimp [place]; omega,by dsimp [place]; omega,by dsimp [place]; omega,
    by dsimp [place]; omega,Nat.le_floor u.le,(Nat.floor_lt t0.le).2 v⟩

theorem pt_space {x : Site} {t : ℝ} (hx : x ∈ (FHG.tbox m m).sites) (a : 0 < t) (b : t < m) :
    place x t ∈ space m := by
  have e : (0 ≤ x.1 ∧ x.1 < m) ∧ 0 ≤ x.2 ∧ x.2 < m := (mem_bx x).1 hx
  rw [space_mem]
  exact ⟨by dsimp [place]; omega,by dsimp [place]; omega,(Nat.floor_lt a.le).2 b⟩

theorem box_pt {x : Site} {t : ℝ} (hx : x ∈ (FHG.tbox m m).sites) (a : 0 < t)
    (b : t < m) (tne : t ∉ walls m) (h : place x t ∈ region p) :
    x ∈ p.box.sites ∧ p.box.t0 < t ∧ t < p.box.t1 := by
  have e : (0 ≤ x.1 ∧ x.1 < m) ∧ 0 ≤ x.2 ∧ x.2 < m := (mem_bx x).1 hx
  rw [region_mem] at h
  dsimp [place] at h
  have t0 : (p.T:ℝ) ≤ t := (Nat.cast_le.2 h.2.2.2.2.1).trans (Nat.floor_le a.le)
  have t1 := (Nat.floor_lt a.le).1 h.2.2.2.2.2
  have lt : (p.T:ℝ) < t := lt_of_le_of_ne t0 fun r => tne
    ⟨p.T,Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.cast_le.1 (t0.trans b.le))),r⟩
  rw [Pad.fin]
  refine ⟨mem_s.2 ?_,lt,t1⟩
  dsimp [Pad.box]
  omega

theorem Pad.Fits.sub_box (h : p.Fits m) (hm : 2 ≤ m) :
    p.box.sites ⊆ (FHG.tbox m m).sites ∧ (FHG.tbox m m).t0 ≤ p.box.t0 ∧
    p.box.t1 ≤ (FHG.tbox m m).t1 := by
  rw [Pad.fin,tlen hm]
  refine ⟨?_,Nat.cast_nonneg _,by exact_mod_cast h.2.2⟩
  intro x hx
  rw [mem_s] at hx ⊢
  dsimp [Pad.box,FHG.tbox] at hx ⊢
  unfold Pad.Fits at h
  omega

theorem divide (hm : 2 ≤ m) (i : ℕ) (G : Pad → Prop) {S : Set ℝ}
    (hS : S.Finite) (sub : walls m ⊆ S) :
    Dv (leaves m i G) Pad.box (FHG.tbox m m) S where
  sub p hp := (leaf_allow hp).1.sub_box hm
  cov := by
    intro x hx t a b tne
    rw [tlen hm] at b
    have h := pt_space hx a b
    exact ⟨_,pick_leaf (G:=G) (i:=i) h,box_pt hx a b (fun y => tne (sub y)) (self_region _ _)⟩
  dis := by
    intro p hp r hr x t ax atp bx btp
    exact (leaf_point hp (pt_box ax atp)).symm.trans (leaf_point hr (pt_box bx btp))
  vol := by
    have h := transfer m i G (fun _ => 1)
    simp only [mul_one,Finset.sum_const,nsmul_eq_mul,card_space,Nat.cast_pow] at h
    simp only [Pad.vol,box_volume hm]
    exact h
  cnt := hS

end Oct
end FH.DT
#print axioms FH.DT.Oct.divide
#print axioms FH.DT.Oct.domains

