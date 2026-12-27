/- Every spatial tile of a virtual sub-box is a lattice tile. -/
import FH.J15_Shift
import FH.D_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J15
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f)
variable {L : ℕ} {x : ℤ} {e : FreeEvent}

open FH.Fin (tile_partition tile_sub)

lemma sub_plane {lo o : ℤ} {up : Bool}
    (h₁ : (b₀:ℤ) ∣ lo-o) (h₂ : b₀ ∣ L) (j i : ℕ) :
    (b₀:ℤ) ∣ xplane o up lo (lo+L) j i - o := by
  induction j generalizing i with
  | zero =>
    rw [xplane]
    split
    · exact h₁
    rw [add_sub_right_comm]
    exact dvd_add h₁ (Int.natCast_dvd_natCast.2 h₂)
  | succ j ih =>
    rw [xplane]
    split
    · exact ih _
    simp [roundTo]
    split <;> simp

lemma sub_width {lo o : ℤ} {up : Bool}
    (h₁ : (b₀:ℤ) ∣ lo-o) (h₂ : b₀ ∣ L) (j i : ℕ) :
    b₀ ∣ (xplane o up lo (lo+L) j (i+1) - xplane o up lo (lo+L) j i).toNat := by
  let p := xplane o up lo (lo+L) j
  have dx : (b₀:ℤ) ∣ p (i+1) - p i := by
    simpa [p] using dvd_sub (sub_plane (up:=up) h₁ h₂ j (i+1)) (sub_plane h₁ h₂ j i)
  change b₀ ∣ (p (i+1) - p i).toNat
  rcases le_total 0 (p (i+1) - p i) with h|h
  · rwa [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg h]
  rw [Int.toNat_of_nonpos h];simp

lemma sub_lat (h : V.OnLattice) (j i m n : ℕ) :
    (subBox V j i m n).OnLattice :=
  ⟨sub_plane h.1 h.2.2.1 j i,sub_plane h.2.1 h.2.2.2 j m,
    sub_width h.1 h.2.2.1 j i,sub_width h.2.1 h.2.2.2 j m⟩

lemma uniq {T U : Tile} (h : V.OnLattice) (t : T ∈ allTiles P.B V)
    (hf : T.f = U.f) (hj : T.j = U.j)
    {x : ℝ × ℝ} (ht : x ∈ T.region V) (hu : x ∈ U.region V) : T = U := by
  obtain ⟨-,p,q⟩ := mem_tilesAt_D.1 (mem_allTiles t).2
  have hs := tile_sub h T.f T.j T.k1 T.k2 p q ht
  obtain ⟨i,-,l,-,-,e⟩ := tile_partition h T.f T.j x hs
  have a := e T.k1 T.k2 ht
  have b := e U.k1 U.k2 (by rw [hf,hj]; exact hu)
  cases T; cases U
  simp only at a b hf hj
  congr <;> first | assumption | omega

end FH.J15
#print axioms FH.J15.uniq
