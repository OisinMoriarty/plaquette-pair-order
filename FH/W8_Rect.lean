/-
FH.W8_Rect. The temporal word has discrepancy at most four on every
temporal tile of the prescribed phase, regardless of the depth.
-/
import FH.W8_Word
noncomputable section
namespace FH.W8
open FH
variable {ν : ℝ} {o a b c d : ℤ}

theorem rect_count (hν : |ν-1| ≤ 1/2) (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 8 ∣ c-o) (hd : 8 ∣ d-o) :
    count (Finset.Ico a b ×ˢ Finset.Ico c d) (word ν o) =
      2 * ((pairs ν b d - pairs ν a d) - (pairs ν b c - pairs ν a c)) := by
  unfold count
  rw [Finset.sum_product]
  have t : ∀ x, ∑ y ∈ Finset.Ico c d, (word ν o (x,y)).n = 2 * (col ν x d - col ν x c) := by
    intro x
    simp only [jump hν, ← Finset.mul_sum, telesc (along ν o x) hcd, along_aligned hν o x c hc,
      along_aligned hν o x d hd]
  simp_rw [t]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  unfold col
  rw [telesc (fun x => pairs ν x d) hab, telesc (fun x => pairs ν x c) hab]

theorem rect_err (hν : |ν-1| ≤ 1/2) (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 8 ∣ c-o) (hd : 8 ∣ d-o) :
    |(count (Finset.Ico a b ×ˢ Finset.Ico c d) (word ν o) : ℝ) -
        ν * (Finset.Ico a b ×ˢ Finset.Ico c d).card| ≤ 4 := by
  have cx : ((Finset.Ico a b).card : ℝ) = b - (a:ℝ) := by exact_mod_cast Int.card_Ico_of_le a b hab
  have cy : ((Finset.Ico c d).card : ℝ) = d - (c:ℝ) := by exact_mod_cast Int.card_Ico_of_le c d hcd
  rw [rect_count hν hab hcd hc hd,Finset.card_product,Nat.cast_mul,cx,cy]
  unfold pairs
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (ν*b*d/2),Int.lt_floor_add_one (ν*b*d/2),
    Int.floor_le (ν*a*d/2),Int.lt_floor_add_one (ν*a*d/2),
    Int.floor_le (ν*b*c/2),Int.lt_floor_add_one (ν*b*c/2),
    Int.floor_le (ν*a*c/2),Int.lt_floor_add_one (ν*a*c/2)]

variable {Q : Box} {T : Tile}

def X (Q : Box) := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1+Q.L1)
def Y (Q : Box) := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2+Q.L2)

theorem trect (hQ : Q.OnLattice) (hf : T.f.temporal = true)
    (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    T.sites Q = Finset.Ico (X Q T.j T.k1) (X Q T.j (T.k1+1)) ×ˢ
      Finset.Ico (Y Q T.j T.k2) (Y Q T.j (T.k2+1)) := by
  classical
  obtain ⟨f,j,k,l⟩ := T
  have sub := FH.Fin.tile_sub hQ f j k l h1 h2
  simp only at hf
  ext ⟨x,y⟩
  unfold Tile.sites X Y
  rw [Finset.mem_filter]
  cases f <;> simp [Face.temporal] at hf
  all_goals
    simp only [Tile.region, ivl1, ivl2, Set.mem_prod, Set.mem_Ico, Int.cast_le, Int.cast_lt,
      Finset.mem_product, Finset.mem_Ico]
    refine and_iff_right_of_imp fun h => ?_
    have key := @sub ((x:ℝ),(y:ℝ)) (by simpa [Tile.region,ivl1,ivl2] using h)
    simpa only [Box.sites,Tile.region,ivl1,ivl2,xplane, Set.mem_prod, Set.mem_Ico, Int.cast_le, Int.cast_lt, Finset.mem_product, Finset.mem_Ico, if_pos, if_neg, zero_add, zero_ne_one, one_ne_zero] using key

theorem piece (o a : ℤ) (W : ℕ) (u : Bool) (ha : (b₀:ℤ) ∣ a-o) (hw : b₀ ∣ W)
    (j k : ℕ) (hk : k < 2^j) :
    xplane o u a (a+W) j k ≤ xplane o u a (a+W) j (k+1) ∧
    (b₀:ℤ) ∣ xplane o u a (a+W) j k - o ∧
    (b₀:ℤ) ∣ xplane o u a (a+W) j (k+1) - o := by
  have h : (b₀:ℤ) ∣ a + W - o := by
    rw [show a+W-o = a-o + (W:ℤ) by ring]
    exact dvd_add ha (by exact_mod_cast hw)
  exact xplane_mono o u a (a+W) ha h (by omega) j k hk

theorem tile_err (hν : |ν-1| ≤ 1/2) (hQ : Q.OnLattice) (hf : T.f.temporal = true)
    (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    |(NP Q (word ν Q.ph.o.2) T:ℝ) - ν * (T.sites Q).card| ≤ 4 := by
  have p := piece _ _ _ Q.ph.up1 hQ.1 hQ.2.2.1 _ _ h1
  have q := piece _ _ _ Q.ph.up2 hQ.2.1 hQ.2.2.2 _ _ h2
  have e : (8:ℤ) ∣ (b₀:ℤ) := by decide
  unfold NP
  rw [trect hQ hf h1 h2]
  exact rect_err hν p.1 q.1 (dvd_trans e q.2.1) (dvd_trans e q.2.2)

#print axioms tile_err
end FH.W8
