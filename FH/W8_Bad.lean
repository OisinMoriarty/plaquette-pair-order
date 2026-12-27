/-
FH.W8_Bad. None of the tiles of the chosen temporal word is bad.
-/
import FH.W8_Rect
import FH.D_Pins
open scoped ENNReal
noncomputable section
namespace FH.W8
open FH
variable {P : Params} {Q : Box} {T : Tile}

def tol (B : ℕ) : ℝ := 4 * (B:ℝ) + 4 * b₀

def ends (P : Params) (Q : Box) := bare (word P.ν Q.ph.o.2) (word P.ν Q.ph.o.2)

structure Setup (P : Params) (Q : Box) : Prop where
  ν : |P.ν-1| ≤ 1/2
  B : 8192 ≤ (P.B:ℝ)
  h : 4 ≤ P.h₀ * (P.B:ℝ)^2
  s : 4 * tol P.B ≤ Q.s
  near : Q.IsNearCube (tol P.B)

theorem Setup.bs (h : Setup P Q) : (P.B:ℝ) ≤ Q.s := by
  have t := h.s
  unfold tol at t
  linarith [h.B, Nat.cast_nonneg (α := ℝ) b₀]

theorem Setup.width (h : Setup P Q) (ht : T ∈ allTiles P.B Q) : (P.B:ℝ) ≤ T.width Q :=
  width_ge (by exact_mod_cast (by linarith [h.B] : 0 < (P.B:ℝ))) h.bs ht

theorem piece_strict (h : Setup P Q) (o a : ℤ) (W : ℕ) (u : Bool)
    (ha : (b₀:ℤ) ∣ a-o) (hw : b₀ ∣ W) (hd : |(W:ℝ)-Q.s| ≤ tol P.B)
    (j k : ℕ) (hk : k < 2^j) (r : (P.B:ℝ) ≤ Q.s/2^j) :
    xplane o u a (a+W) j k < xplane o u a (a+W) j (k+1) := by
  have d := (abs_lt.mp (FH.Fin.tile_width o u a W ha hw _ _ hd _ _ hk)).1
  have s : 4 * (tol P.B / 2^j) ≤ Q.s / 2^j := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.s (by positivity)
  have g : 0 < ((xplane o u a (a+W) j (k+1)-xplane o u a (a+W) j k : ℤ):ℝ) := by
    linarith [h.B]
  exact sub_pos.mp (Int.cast_pos.mp g)

theorem mobile (h : Setup P Q) (ht : T ∈ allTiles P.B Q) (hf : T.f.temporal = true) :
    Mobile (T.sites Q) (word P.ν Q.ph.o.2) := by
  have hQ := h.near.1
  have k := (mem_tilesAt_D.mp (mem_allTiles ht).2).2
  have a := piece_strict h _ _ _ Q.ph.up1 hQ.1 hQ.2.2.1 h.near.2.1 _ _ k.1 (h.width ht)
  have b := piece_strict h _ _ _ Q.ph.up2 hQ.2.1 hQ.2.2.2 h.near.2.2.1 _ _ k.2 (h.width ht)
  rw [trect hQ hf k.1 k.2]
  exact Or.inl ⟨(_, _), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,a⟩,
    Finset.mem_Ico.mpr ⟨le_rfl,b⟩⟩, blank _ _ _⟩

theorem flux_err (hν : |P.ν-1| ≤ 1/2) (hQ : Q.OnLattice)
    (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    |flux P Q (ends P Q) T| ≤ 4 := by
  obtain ⟨f,j,k,l⟩ := T
  cases f <;> simp [flux, ends, bare, onTile, sumDn]
  · rw [abs_sub_comm]; exact tile_err hν hQ (T := ⟨.tlo,j,k,l⟩) rfl h1 h2
  all_goals exact tile_err hν hQ (T := ⟨_,j,k,l⟩) (by rfl) h1 h2

theorem not_bad (h : Setup P Q) (ht : T ∈ allTiles P.B Q) :
    ¬ Bad P (2*P.h₀) Q (ends P Q) T := by
  have b := h.width ht
  have p : 0 ≤ P.h₀ := nonneg_of_mul_nonneg_left (by linarith [h.h] : 0 ≤ P.h₀ * (P.B:ℝ)^2)
    (by have := h.B; positivity)
  have g : 4 ≤ 2 * P.h₀ * T.width Q ^ 2 := h.h.trans (by gcongr; linarith)
  have k := (mem_tilesAt_D.mp (mem_allTiles ht).2).2
  unfold Bad
  split
  · rename_i hf
    have a := (tile_err h.ν h.near.1 hf k.1 k.2).trans g
    have t := (flux_err h.ν h.near.1 k.1 k.2).trans g
    have m := mobile h ht hf
    simpa only [ends,bare,ite_self,not_or,not_lt,not_not] using And.intro a (And.intro t m)
  · simp [ends,bare,onTile,sumDn]
    all_goals linarith

#print axioms not_bad
end FH.W8
