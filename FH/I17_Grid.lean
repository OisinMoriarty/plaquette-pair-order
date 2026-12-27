/- A fixed lattice of nonoverlapping slabs. The time height is the square of the short-clock block size. -/
import FH.I17_Uniform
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
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}

structure Grid where
  n : ℕ
  d : ℕ
  hn : 0 < n
  hd : 0 < d

namespace Grid
variable (g : Grid) {p q : Cell} {a b : ℤ} {s₀ : ℝ}

def ht := (g.n:ℝ)^2

theorem ht_pos : 0 < g.ht := by
  have := g.hn
  unfold ht
  positivity

def slab (p : Cell) : Box :=
  ⟨p.1.1*g.d,p.1.2*g.d,g.d,g.d,(p.2:ℝ)*g.ht,g.ht,g.d,⟨(0,0),true,true,false⟩,g.ht_pos⟩

theorem vol (p : Cell) : (g.slab p).vol = (g.d:ℝ)^2*g.ht := by
  simp only [Box.vol,slab,sq]

theorem vol_pos : 0 < (g.d:ℝ)^2*g.ht := by
  have := g.hd
  have := g.ht_pos
  positivity

theorem wide (p : Cell) : FH.QG.SH.MF.wide (g.slab p) g.d = 3*g.d + g.ht := by
  unfold FH.QG.SH.MF.wide
  simp only [slab]
  ring

theorem cell_coord (h : a ∈ Finset.Ico (b*g.d) (b*g.d+g.d)) : a / (g.d:ℤ) = b := by
  have t : (0:ℤ) < g.d := by exact_mod_cast g.hd
  obtain ⟨l,u⟩ := Finset.mem_Ico.mp h
  refine le_antisymm (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul t).mpr ?_))
    ((Int.le_ediv_iff_mul_le t).mpr l)
  linarith only [u]

theorem cell_time (h : (a:ℝ)*g.ht ≤ s₀) (k : s₀ < (a:ℝ)*g.ht + g.ht) :
    ⌊s₀/g.ht⌋ = a := by
  rw [Int.floor_eq_iff,le_div_iff₀ g.ht_pos,div_lt_iff₀ g.ht_pos]
  exact ⟨h,by linarith⟩

def owner (v : V3) : Cell :=
  (((project v).1 / g.d, (project v).2 / g.d),⌊v.2.2/g.ht⌋)

theorem owner_eq (h : v ∈ region (g.slab p)) : g.owner v = p := by
  obtain ⟨hm,lo,hi⟩ := region_iff.mp h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  unfold owner
  rw [g.cell_coord (b:=p.1.1) hx,g.cell_coord (b:=p.1.2) hy,g.cell_time (a:=p.2) lo hi]

theorem sep (I : Finset Cell) :
    (I : Set Cell).PairwiseDisjoint fun p => region (g.slab p) := by
  intro p _ q _ h
  exact Set.disjoint_left.mpr fun _ hv hw => h ((g.owner_eq hv).symm.trans (g.owner_eq hw))

#print axioms sep

theorem bound (I : Finset Cell) (h : ∀ p ∈ I, region (g.slab p) ⊆ region Q) :
    (I.card:ℝ) * ((g.d:ℝ)^2*g.ht) ≤ Q.vol := by
  let t : Boxes Cell := ⟨I,g.slab,fun _ => 0,0,g.sep I,by simp [n3],fun _ _ => by simp [n3]⟩
  have a := inside_le (cover t) Q
  rw [cover_vol t h] at a
  simpa only [t,vol,Finset.sum_const,nsmul_eq_mul] using a

theorem finite (Q : Box) : {p | region (g.slab p) ⊆ region Q}.Finite := by
  by_contra hn
  let H : Set Cell := {p | region (g.slab p) ⊆ region Q}
  have big (n : ℕ) : ∃ I : Finset Cell, (I:Set Cell) ⊆ H ∧ I.card = n := by
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨I,hI,k⟩ := ih
      have hh : ¬H ⊆ (I:Set Cell) := fun h => hn (I.finite_toSet.subset h)
      obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hh
      exact ⟨insert x I,by rw [Finset.coe_insert]; exact Set.insert_subset hx hI,by rw [Finset.card_insert_of_notMem hx',k]⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (Q.vol/((g.d:ℝ)^2*g.ht))
  obtain ⟨I,hI,rfl⟩ := big n
  exact (not_lt_of_ge (g.bound I (Q:=Q) fun _ hp => hI hp)) ((div_lt_iff₀ g.vol_pos).mp hn)

def cells (Q : Box) := (g.finite Q).toFinset

theorem mem : p ∈ g.cells Q ↔ region (g.slab p) ⊆ region Q :=
  Set.Finite.mem_toFinset (g.finite Q)

#print axioms mem
end Grid
end FH.I17
