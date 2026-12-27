/- Fixed indices for the tiles under rigid translations. The image can
   have duplicates, so summation only needs a nonnegative upper bound. -/
import FH.J22_Flux
import FH.J22_AE
import FH.J21_Multiplicity
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}


abbrev Slot := ℕ × ℕ × ℕ × Tile

def slots (k j : ℕ) : Finset Slot :=
  ((Finset.range (2^k) ×ˢ Finset.range (2^k) ×ˢ Finset.range (2^k) ×ˢ tilesAt j)).filter
    fun q => (q.1,q.2.1,q.2.2.1,q.2.2.2.f) ∈ corePatch k

def cell (V : Box) (k : ℕ) (q : Slot) := subBox V k q.1 q.2.1 q.2.2.1
def tile (q : Slot) := q.2.2.2
def addr (V : Box) (k : ℕ) (q : Slot) := (cell V k q,tile q)
def radius (d : ℝ) (k j : ℕ) := d / 2^k / 2^j
def pin (Q : Box) (k : ℕ) (q : Slot) := pinned Q k q.1 q.2.1 q.2.2.1 (tile q)

variable {q : Slot}

lemma count_slots (k j : ℕ) : ((slots k j).card:ℝ) ≤ 6 * (2:ℝ)^(3*k) * 4^j := by
  unfold slots
  refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans ?_
  simp only [Finset.card_product,Finset.card_range,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (b := (2:ℝ)^k * (2^k * (2^k * (6 * 4^j)))) ?_ ?_
  · gcongr
    exact card_tilesAt j
  · rw [mul_comm 3 k,pow_mul]
    exact le_of_eq (by ring)

lemma mem (h : q ∈ slots k j) : tile q ∈ tilesAt j :=
  (Finset.mem_product.mp (Finset.mem_product.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2).2).2

lemma width (h : q ∈ slots k j) (V : Box) :
    (tile q).width (cell V k q) = radius V.s k j := by
  rw [Tile.width,(mem_tilesAt_D.mp (mem h)).1];rfl

lemma core (h : q ∈ slots k j) (l : j < levels P V.s k)
    (g : Grid P V k) (hk : 5 ≤ k) :
    Contact (coreBox V k hk) (cell V k q) (tile q) :=
  contact g hk (Finset.mem_filter.mp h).2
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr l,mem h⟩)

lemma cover (P : Params) (V : Box) (k : ℕ) :
    coreTiles P V k ⊆
      ((Finset.range (levels P V.s k)).sigma (fun j => slots k j)).image
        (fun z => addr V k z.2) := by
  intro p hp
  obtain ⟨q,u,v⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨T,g,rfl⟩ := Finset.mem_image.mp v
  obtain ⟨w,r⟩ := Finset.mem_filter.mp g
  obtain ⟨j,t⟩ := mem_allTiles w
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at u
  refine Finset.mem_image.mpr ⟨⟨T.j,(q.1,q.2.1,q.2.2.1,T)⟩,
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le j),?_⟩,rfl⟩
  simp only [slots,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  exact ⟨⟨u.1.1,u.1.2.1,u.1.2.2.1,t⟩,by rw [r];exact u.2⟩

end FH.J23
#print axioms FH.J23.count_slots
#print axioms FH.J23.cover
