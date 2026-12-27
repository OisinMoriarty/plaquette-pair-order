/-
A finite set of shifts is enough. Bin the two spatial coordinates and
the time residue of each retained centre in intervals of width ρ.
The same triple of bins picks at most one centre in each time period L.
-/
import FH.P84R_Cubes
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {F : FHG.Fix3} {q : FHG.Par} {b L J k : ℕ} {s ρ t : ℝ}
    {R : List FHG.Flag} {x : V3}

structure Grid (L J k : ℕ) (s ρ : ℝ) : Prop where
  Lpos : 128 ≤ L
  Jpos : 0 < J
  cyc : J/L * L = J
  big : 256 ≤ (k:ℝ)
  long : 1024 ≤ ρ
  scale : 2*(k:ℝ)*ρ = s
  low : (L:ℝ)/4 ≤ s
  high : s ≤ (L:ℝ)/2

theorem Room.grid (h : Room F q b L) (a : F.Ok)
    (p : 2*L ∣ J) (j : 0 < J) :
    Grid L J F.X.P₀.K (side b L) (radius b L F.X.P₀.K) := by
  have r := (max_le_iff.mp (max_le_iff.mp h.room).2).2.trans (h.bounds a).2.1
  have k : 256 ≤ (F.X.P₀.K:ℝ) := by exact_mod_cast a.x.kk.2.1
  have m : L ∣ J := dvd_trans (dvd_mul_left L 2) p
  refine ⟨by have := h.width;have := h.bpos;omega,j,Nat.div_mul_cancel m,k,r,?_,h.low,h.high⟩
  exact mul_div_cancel₀ _ (by linarith : 2*(F.X.P₀.K:ℝ) ≠ 0)

abbrev Tag (k : ℕ) := Fin (8*k) × Fin (8*k) × Fin (8*k)

def level (L : ℕ) (t : ℝ) := ⌊t/L⌋₊
def offset (L : ℕ) (t : ℝ) := t - level L t*(L:ℝ)

def Bin (ρ : ℝ) (i : ℕ) (z : ℝ) : Prop :=
  i*ρ ≤ z ∧ z < (i+1)*ρ

theorem Bin.close {i : ℕ} {x y : ℝ} (h : Bin ρ i x) (g : Bin ρ i y) :
    |x-y| ≤ ρ := by
  rw [abs_le]
  unfold Bin at *
  constructor <;> linarith [h.1,h.2,g.1,g.2]

namespace Grid
variable (p : Grid L J k s ρ)
include p

theorem size : 0 < (L:ℝ) := by exact_mod_cast (by have := p.Lpos;omega : 0 < L)

theorem times : 0 < J/L := by
  apply Nat.pos_of_ne_zero
  intro h
  have r := p.cyc
  rw [h,zero_mul] at r
  exact p.Jpos.ne r

theorem level_lt (a : 0 ≤ t) (d : t < J) : level L t < J/L := by
  refine (Nat.floor_lt (div_nonneg a p.size.le)).mpr ((div_lt_iff₀ p.size).mpr ?_)
  rwa [← Nat.cast_mul,p.cyc]

theorem offset_mem (a : 0 ≤ t) : 0 ≤ offset L t ∧ offset L t < (L:ℝ) := by
  have y := (le_div_iff₀ p.size).mp (Nat.floor_le (div_nonneg a p.size.le))
  have z := (div_lt_iff₀ p.size).mp (Nat.lt_floor_add_one (t/L))
  unfold offset level
  constructor <;> linarith

theorem range : (L:ℝ) ≤ 8*k*ρ := by linarith [p.low,p.scale]
theorem slot_exists (a : 0 ≤ t) (d : t < (L:ℝ)) : ⌊t/ρ⌋₊ < 8*k := by
  have r : 0 < ρ := by linarith [p.long]
  refine (Nat.floor_lt (div_nonneg a r.le)).mpr ((div_lt_iff₀ r).mpr ?_)
  push_cast
  exact d.trans_le p.range

def slot (a : 0 ≤ t) (d : t < (L:ℝ)) : Fin (8*k) := ⟨_,p.slot_exists a d⟩

theorem slot_bin (a : 0 ≤ t) (d : t < (L:ℝ)) : Bin ρ (p.slot a d) t := by
  have r : 0 < ρ := by linarith [p.long]
  exact ⟨(le_div_iff₀ r).mp (Nat.floor_le (div_nonneg a r.le)),
    (div_lt_iff₀ r).mp (Nat.lt_floor_add_one _)⟩

def key (h : Dom L J x) : Tag k :=
  (p.slot h.1 h.2.1,p.slot h.2.2.1 h.2.2.2.1,
    p.slot (p.offset_mem h.2.2.2.2.1).1 (p.offset_mem h.2.2.2.2.1).2)

def code (a : Retained L J ρ k R) (i : Fin R.length) := p.key (a.dom _ (List.get_mem _ i))

theorem key_bins (h : Dom L J x) :
    Bin ρ (p.key h).1 x.1 ∧ Bin ρ (p.key h).2.1 x.2.1 ∧
      Bin ρ (p.key h).2.2 (offset L x.2.2) :=
  ⟨p.slot_bin h.1 h.2.1,p.slot_bin h.2.2.1 h.2.2.2.1,
    p.slot_bin (p.offset_mem h.2.2.2.2.1).1 (p.offset_mem h.2.2.2.2.1).2⟩

end Grid

def timeslot (L : ℕ) (R : List FHG.Flag) (i : Fin R.length) :=
  level L (R.get i).x.2.2

namespace Grid
variable (p : Grid L J k s ρ) (a : Retained L J ρ k R)
include p a

theorem time_bound (i : Fin R.length) : timeslot L R i < J/L := by
  have z := (a.dom _ (List.get_mem _ i)).2.2.2.2
  exact p.level_lt z.1 z.2

theorem close {i j : Fin R.length} (c : p.code a i = p.code a j)
    (t : timeslot L R i = timeslot L R j) :
    Near L J (R.get i).x (R.get j).x (30*ρ) := by
  have x := p.key_bins (a.dom _ (List.get_mem _ i))
  have y := p.key_bins (a.dom _ (List.get_mem _ j))
  unfold code at c
  rw [c] at x
  have b := x.2.2.close y.2.2
  unfold offset at b
  unfold timeslot at t
  rw [t,sub_sub_sub_cancel_right] at b
  exact Near.zero (RiskF.spot_mono (by linarith [p.long] : ρ ≤ 30*ρ)
    ⟨x.1.close y.1,x.2.1.close y.2.1,b⟩)

theorem unique {i j : Fin R.length} (c : p.code a i = p.code a j)
    (t : timeslot L R i = timeslot L R j) : i = j := by
  have w := List.pairwise_iff_get.mp a.apart
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (w i j h (p.close a c t))
  · exact h
  exact False.elim (w j i h (p.close a c.symm t.symm))

def fiber (m : Tag k) := Finset.univ.filter fun i => p.code a i = m

theorem popular :
    ∃ m : Tag k, R.length ≤ (8*k)^3 * (p.fiber a m).card := by
  have kp : 256 ≤ k := by exact_mod_cast p.big
  have w : 0 < 8*k := by omega
  let z : Fin (8*k) := ⟨0,w⟩
  let h : (Finset.univ : Finset (Tag k)).Nonempty := ⟨(z,z,z),Finset.mem_univ _⟩
  obtain ⟨m,_,maxm⟩ := Finset.univ.exists_max_image (fun b => (p.fiber a b).card) h
  refine ⟨m,?_⟩
  calc
    R.length = ∑ b, (p.fiber a b).card := by
      unfold fiber
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    _ ≤ ∑ _b : Tag k, (p.fiber a m).card := Finset.sum_le_sum maxm
    _ = _ := by simp [Tag,pow_succ,mul_assoc]

end Grid

#print axioms Room.grid
#print axioms Grid.unique
#print axioms Grid.popular
end FH.P84R
