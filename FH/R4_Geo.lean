/-
FH.R4_Geo: the division of the cube `exBox (h·2^e)`, `h = B·2^n`, `B = 256·2^i`, into `8^e` congruent dyadic cells of side `h`: planes, tiles, the map `emb` from the tiles of a cell to those of the cube.
No axioms, no `sorry`.
-/
import FH.X_Grid17
import FH.X_Fill
import FH.X_Sat
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R4
open FH FH.DR FH.X

/-- planes without rounding -/
theorem xpl (lo : ℤ) (hlo : (256 : ℤ) ∣ lo) (M J : ℕ) : ∀ j k : ℕ, j ≤ J → k ≤ 2 ^ j → xplane 0 false lo (lo + (256 * M * 2 ^ J : ℕ)) j k = lo + (256 * M * 2 ^ (J - j) : ℕ) * k := by
  intro j
  induction j with
  | zero =>
    intro k _ hk
    have : k = 0 ∨ k = 1 := by rw [pow_zero] at hk; omega
    rcases this with rfl | rfl <;> simp [xplane]
  | succ j ih =>
    intro k hj hk
    have e : J - j = (J - (j + 1)) + 1 := by omega
    set R : ℕ := 256 * M * 2 ^ (J - (j + 1)) with hR
    have e2 : (256 * M * 2 ^ (J - j) : ℕ) = 2 * R := by rw [e, pow_succ, hR]; ring
    rw [pow_succ] at hk
    unfold xplane
    split_ifs with h
    · rw [ih _ (by omega) (by omega), e2]
      obtain ⟨q, hq⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
      rw [show k / 2 = q by omega, hq]; push_cast; ring
    · rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega), e2]
      obtain ⟨q, hq⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
      have h2 : k / 2 = q := by omega
      rw [h2]
      obtain ⟨u, hu⟩ := hlo
      have e3 : (((lo + ((2 * R : ℕ) : ℤ) * (q : ℕ) + (lo + ((2 * R : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ)) : ℤ) : ℚ) / 2 - ((0 : ℤ) : ℚ)) / b₀ = ((u + M * 2 ^ (J - (j + 1)) * k : ℤ) : ℚ) := by
        rw [hu, hR, hq]; push_cast; norm_num [b₀]; ring
      unfold roundTo
      rw [if_neg (by simp), e3, Int.floor_intCast, hu, hR]; push_cast [b₀]; ring

variable (i n e : ℕ)
/-- grain, side of a cell, side of the cube -/
def gB : ℕ := 256 * 2 ^ i
def hh : ℕ := gB i * 2 ^ n
def LL : ℕ := gB i * 2 ^ (n + e)
theorem gB_pos : 0 < gB i := by unfold gB; positivity
theorem hh_pos : 0 < hh i n := Nat.mul_pos (gB_pos i) (by positivity)
theorem LL_pos : 0 < LL i n e := Nat.mul_pos (gB_pos i) (by positivity)
theorem LL_eq : LL i n e = hh i n * 2 ^ e := by unfold LL hh; rw [pow_add]; ring
abbrev QQ : Box := Fin.exBox (LL i n e) (LL_pos i n e)
/-- index of a cell -/
structure Ix where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq
def Ix.Ok (k : Ix) : Prop := k.a < 2 ^ e ∧ k.b < 2 ^ e ∧ k.c < 2 ^ e
/-- the cell -/
def cel (k : Ix) : Box := ⟨k.a * hh i n, k.b * hh i n, hh i n, hh i n, 1 / 2 + k.c * hh i n, hh i n, hh i n, ⟨(0, 0), false, false, false⟩, by exact_mod_cast hh_pos i n⟩

theorem cel_dvd (k : ℕ) : (256 : ℤ) ∣ (k * hh i n : ℤ) := by unfold hh gB; push_cast; exact ⟨k * (2 ^ i * 2 ^ n), by ring⟩
theorem cel_pl (a : ℕ) {j k : ℕ} (hj : j ≤ n) (hk : k ≤ 2 ^ j) :
    ((xplane 0 false (a * hh i n) (a * hh i n + (hh i n : ℕ)) j k : ℤ) : ℝ) = a * hh i n + (gB i * 2 ^ (n - j) : ℕ) * k := by
  have := xpl (a * hh i n) (cel_dvd i n a) (2 ^ i) n j k hj hk
  rw [show (256 * 2 ^ i * 2 ^ n : ℕ) = hh i n from rfl, show (256 * 2 ^ i * 2 ^ (n - j) : ℕ) = gB i * 2 ^ (n - j) from rfl] at this
  rw [this]; push_cast; ring
theorem Q_pl (a : ℕ) {j k : ℕ} (hj : j ≤ n) (hk : a * 2 ^ j + k ≤ 2 ^ (j + e)) :
    ((xplane 0 false 0 (0 + (LL i n e : ℕ)) (j + e) (a * 2 ^ j + k) : ℤ) : ℝ) = a * hh i n + (gB i * 2 ^ (n - j) : ℕ) * k := by
  have := xpl 0 (dvd_zero _) (2 ^ i) (n + e) (j + e) (a * 2 ^ j + k) (by omega) hk
  rw [show (256 * 2 ^ i * 2 ^ (n + e) : ℕ) = LL i n e from rfl, show n + e - (j + e) = n - j by omega, show (256 * 2 ^ i * 2 ^ (n - j) : ℕ) = gB i * 2 ^ (n - j) from rfl] at this
  rw [this]
  have h2 : (2 : ℝ) ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
  unfold hh; push_cast; rw [h2]; ring
theorem cel_tp (k : Ix) (j m : ℕ) (hj : j ≤ n) : tplane (cel i n k) j m = 1 / 2 + (k.c * hh i n + (gB i * 2 ^ (n - j) : ℕ) * m) := by
  have h2 : (2 : ℝ) ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
  have : (2 : ℝ) ^ j ≠ 0 := by positivity
  unfold tplane cel hh; dsimp only; push_cast; rw [h2]; field_simp; ring
theorem Q_tp (a j m : ℕ) (hj : j ≤ n) : tplane (QQ i n e) (j + e) (a * 2 ^ j + m) = 1 / 2 + (a * hh i n + (gB i * 2 ^ (n - j) : ℕ) * m) := by
  have h2 : (2 : ℝ) ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
  have : (2 : ℝ) ^ j ≠ 0 := by positivity
  have : (2 : ℝ) ^ e ≠ 0 := by positivity
  unfold tplane QQ Fin.exBox LL hh; dsimp only; push_cast; rw [pow_add, pow_add, h2]; field_simp

/-- the two indices of a cell on a face -/
def Ix.k1 (k : Ix) : Face → ℕ | .x1lo | .x1hi => k.b | _ => k.a
def Ix.k2 (k : Ix) : Face → ℕ | .tlo | .thi => k.b | _ => k.c
/-- the tile of the cube that is the tile `T` of the cell `k` -/
def em (k : Ix) (T : Tile) : Tile := ⟨T.f, T.j + e, k.k1 T.f * 2 ^ T.j + T.k1, k.k2 T.f * 2 ^ T.j + T.k2⟩
/-- the cell touches the face -/
def onF (k : Ix) : Face → Prop
  | .x1lo => k.a = 0 | .x1hi => k.a + 1 = 2 ^ e | .x2lo => k.b = 0 | .x2hi => k.b + 1 = 2 ^ e | .tlo => k.c = 0 | .thi => k.c + 1 = 2 ^ e
instance (k : Ix) (f : Face) : Decidable (onF e k f) := by cases f <;> unfold onF <;> infer_instance
/-- the raw faces of the cell: those on the boundary of the cube -/
def II (k : Ix) : Finset Face := Finset.univ.filter (onF e k)
variable {i n e}
theorem mem_II {k : Ix} {f : Face} : f ∈ II e k ↔ onF e k f := by simp [II]

theorem ll_log {B m : ℕ} (hB : 0 < B) : lastLevel B ((B * 2 ^ m : ℕ) : ℝ) = m := by
  unfold lastLevel
  have : (B : ℝ) ≠ 0 := by positivity
  rw [show ((B * 2 ^ m : ℕ) : ℝ) / B = ((2 ^ m : ℕ) : ℝ) by push_cast; field_simp, Nat.floor_natCast, Nat.log_pow (by norm_num)]
theorem ll_c (k : Ix) : lastLevel (gB i) (cel i n k).s = n := ll_log (gB_pos i)
theorem ll_Q : lastLevel (gB i) (QQ i n e).s = n + e := ll_log (gB_pos i)
theorem Ix.Ok.k12 {k : Ix} (hk : k.Ok e) (f : Face) : k.k1 f < 2 ^ e ∧ k.k2 f < 2 ^ e := by
  obtain ⟨a, b, c⟩ := hk; cases f <;> exact ⟨by assumption, by assumption⟩
theorem idx_lt {a j k : ℕ} (ha : a < 2 ^ e) (hk : k < 2 ^ j) : a * 2 ^ j + k < 2 ^ (j + e) := by
  rw [pow_add]; calc a * 2 ^ j + k < (a + 1) * 2 ^ j := by rw [add_mul]; omega
    _ ≤ 2 ^ e * 2 ^ j := Nat.mul_le_mul_right _ ha
    _ = _ := mul_comm _ _
theorem tl {k : Ix} {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) : T.j ≤ n ∧ T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j := by
  obtain ⟨h1, h2⟩ := mem_allTiles hT
  rw [ll_c] at h1; exact ⟨h1, (mem_tilesAt_D.1 h2).2⟩
theorem em_mem {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) : em e k T ∈ allTiles (gB i) (QQ i n e) := by
  obtain ⟨h1, h2, h3⟩ := tl hT
  refine Finset.mem_biUnion.2 ⟨T.j + e, by rw [ll_Q]; exact Finset.mem_range.2 (by omega), mem_tilesAt_D.2 ⟨rfl, idx_lt (hk.k12 _).1 h2, idx_lt (hk.k12 _).2 h3⟩⟩
theorem em_elem {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ tilesAt n) : em e k T ∈ tilesAt (n + e) := by
  obtain ⟨h1, h2, h3⟩ := mem_tilesAt_D.1 hT
  rw [← h1] at h2 h3 ⊢
  exact mem_tilesAt_D.2 ⟨rfl, idx_lt (hk.k12 _).1 h2, idx_lt (hk.k12 _).2 h3⟩
theorem em_region {k : Ix} (hk : k.Ok e) {T : Tile} (h1 : T.j ≤ n) (h2 : T.k1 < 2 ^ T.j) (h3 : T.k2 < 2 ^ T.j) : (em e k T).region (QQ i n e) = T.region (cel i n k) := by
  obtain ⟨f, j, k1, k2⟩ := T
  dsimp only at h1 h2 h3
  have X : ∀ (a m : ℕ), a < 2 ^ e → m < 2 ^ j → (Set.Ico (((xplane 0 false 0 (0 + (LL i n e : ℕ)) (j + e) (a * 2 ^ j + m) : ℤ) : ℝ)) (((xplane 0 false 0 (0 + (LL i n e : ℕ)) (j + e) (a * 2 ^ j + m + 1) : ℤ) : ℝ))) =
      Set.Ico (((xplane 0 false (a * hh i n) (a * hh i n + (hh i n : ℕ)) j m : ℤ) : ℝ)) (((xplane 0 false (a * hh i n) (a * hh i n + (hh i n : ℕ)) j (m + 1) : ℤ) : ℝ)) := fun a m ha hm => by
    have := idx_lt (e := e) ha hm
    rw [Q_pl i n e a h1 (by omega), add_assoc, Q_pl i n e a h1 (by omega), cel_pl i n a h1 (by omega), cel_pl i n a h1 (by omega)]
  have Tm : ∀ m : ℕ, ivlt (QQ i n e) (j + e) (k.c * 2 ^ j + m) = ivlt (cel i n k) j m := fun m => by
    unfold ivlt; rw [Q_tp i n e _ _ _ h1, add_assoc, Q_tp i n e _ _ _ h1, cel_tp i n k j _ h1, cel_tp i n k j _ h1]
  obtain ⟨ka, kb, kc⟩ := hk
  cases f <;> simp only [Tile.region, em, Ix.k1, Ix.k2]
  · rw [Tm]; congr 1; exact X _ _ kb h2
  · rw [Tm]; congr 1; exact X _ _ kb h2
  · rw [Tm]; congr 1; exact X _ _ ka h2
  · rw [Tm]; congr 1; exact X _ _ ka h2
  · congr 1; exacts [X _ _ ka h2, X _ _ kb h3]
  · congr 1; exacts [X _ _ ka h2, X _ _ kb h3]
theorem em_width (k : Ix) (T : Tile) : (em e k T).width (QQ i n e) = T.width (cel i n k) := by
  have : (2 : ℝ) ^ e ≠ 0 := by positivity
  have : (2 : ℝ) ^ T.j ≠ 0 := by positivity
  unfold Tile.width em; simp only [Fin.exBox, cel]; rw [LL_eq, pow_add]; push_cast; field_simp
/-- a tile lies in its face -/
theorem reg_top {k : Ix} {T : Tile} (h1 : T.j ≤ n) (h2 : T.k1 < 2 ^ T.j) (h3 : T.k2 < 2 ^ T.j) {x : ℝ × ℝ} (hx : x ∈ T.region (cel i n k)) :
    match T.f with
    | .x1lo | .x1hi => (k.b * hh i n ≤ x.1 ∧ x.1 < k.b * hh i n + hh i n) ∧ (1 / 2 + k.c * hh i n ≤ x.2 ∧ x.2 < 1 / 2 + k.c * hh i n + hh i n)
    | .x2lo | .x2hi => (k.a * hh i n ≤ x.1 ∧ x.1 < k.a * hh i n + hh i n) ∧ (1 / 2 + k.c * hh i n ≤ x.2 ∧ x.2 < 1 / 2 + k.c * hh i n + hh i n)
    | .tlo | .thi => (k.a * hh i n ≤ x.1 ∧ x.1 < k.a * hh i n + hh i n) ∧ (k.b * hh i n ≤ x.2 ∧ x.2 < k.b * hh i n + hh i n) := by
  obtain ⟨f, j, k1, k2⟩ := T
  dsimp only at h1 h2 h3 hx ⊢
  have e0 : (hh i n : ℝ) = (gB i * 2 ^ (n - j) : ℕ) * 2 ^ j := by
    have h2 : (2 : ℝ) ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
    unfold hh; push_cast; rw [h2]; ring
  set r : ℝ := ((gB i * 2 ^ (n - j) : ℕ) : ℝ) with hr
  have r0 : 0 ≤ r := Nat.cast_nonneg _
  have key : ∀ (A y : ℝ) (m : ℕ), m < 2 ^ j → A + r * m ≤ y → y < A + r * ((m + 1 : ℕ) : ℝ) → A ≤ y ∧ y < A + hh i n := fun A y m hm a b => by
    have : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ j := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_left this r0
    have : 0 ≤ r * m := by positivity
    rw [e0]; constructor <;> linarith
  have X : ∀ (a m : ℕ) (y : ℝ), m < 2 ^ j → ((xplane 0 false (a * hh i n) (a * hh i n + (hh i n : ℕ)) j m : ℤ) : ℝ) ≤ y → y < ((xplane 0 false (a * hh i n) (a * hh i n + (hh i n : ℕ)) j (m + 1) : ℤ) : ℝ) →
      a * hh i n ≤ y ∧ y < a * hh i n + hh i n := fun a m y hm a1 a2 => by
    rw [cel_pl i n a h1 (by omega)] at a1 a2; exact key _ _ m hm a1 a2
  have Tm : ∀ (m : ℕ) (y : ℝ), m < 2 ^ j → y ∈ ivlt (cel i n k) j m → 1 / 2 + k.c * hh i n ≤ y ∧ y < 1 / 2 + k.c * hh i n + hh i n := fun m y hm hy => by
    unfold ivlt at hy; rw [cel_tp i n k j _ h1, cel_tp i n k j _ h1, ← add_assoc, ← add_assoc] at hy; exact key _ _ m hm hy.1 hy.2
  cases f <;> obtain ⟨u, v⟩ := hx
  · exact ⟨X _ _ _ h2 u.1 u.2, Tm _ _ h3 v⟩
  · exact ⟨X _ _ _ h2 u.1 u.2, Tm _ _ h3 v⟩
  · exact ⟨X _ _ _ h2 u.1 u.2, Tm _ _ h3 v⟩
  · exact ⟨X _ _ _ h2 u.1 u.2, Tm _ _ h3 v⟩
  · exact ⟨X _ _ _ h2 u.1 u.2, X _ _ _ h3 v.1 v.2⟩
  · exact ⟨X _ _ _ h2 u.1 u.2, X _ _ _ h3 v.1 v.2⟩
theorem mem_cel {k : Ix} {x : Site} : x ∈ (cel i n k).sites ↔ ((k.a * hh i n : ℤ) ≤ x.1 ∧ x.1 < k.a * hh i n + hh i n) ∧ (k.b * hh i n : ℤ) ≤ x.2 ∧ x.2 < k.b * hh i n + hh i n := by
  simp [Box.sites, cel]
theorem cel_sub {k : Ix} (hk : k.Ok e) : (cel i n k).sites ⊆ (QQ i n e).sites := fun x hx => by
  rw [mem_cel] at hx
  have key : ∀ a : ℕ, a < 2 ^ e → (a * hh i n + hh i n : ℤ) ≤ LL i n e := fun a ha => by
    rw [LL_eq]; push_cast
    have : ((a : ℤ) + 1) ≤ 2 ^ e := by exact_mod_cast ha
    nlinarith [hh_pos i n]
  have a1 := key _ hk.1; have a2 := key _ hk.2.1
  have b1 : (0 : ℤ) ≤ k.a * hh i n := by positivity
  have b2 : (0 : ℤ) ≤ k.b * hh i n := by positivity
  simp only [Box.sites, Fin.exBox, Finset.mem_product, Finset.mem_Ico]; omega
/-- on temporal tiles the sites agree -/
theorem em_sites {k : Ix} (hk : k.Ok e) {T : Tile} (h1 : T.j ≤ n) (h2 : T.k1 < 2 ^ T.j) (h3 : T.k2 < 2 ^ T.j) (ht : T.f.temporal = true) : (em e k T).sites (QQ i n e) = T.sites (cel i n k) := by
  ext x
  rw [mem_sites, mem_sites, em_region hk h1 h2 h3]
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨cel_sub hk h.1, h.2⟩⟩
  have := reg_top h1 h2 h3 h.2
  rw [mem_cel]
  cases hf : T.f <;> rw [hf] at ht this <;> simp only [Face.temporal, Bool.false_eq_true] at ht
  all_goals
    obtain ⟨⟨a, b⟩, c, d⟩ := this
    dsimp only at a b c d
    exact ⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩, by exact_mod_cast c, by exact_mod_cast d⟩
theorem em_inj {k k' : Ix} {T T' : Tile} (hT : T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j) (hT' : T'.k1 < 2 ^ T'.j ∧ T'.k2 < 2 ^ T'.j) (hf : T.f ∈ II e k) (hf' : T'.f ∈ II e k')
    (h : em e k T = em e k' T') : k = k' ∧ T = T' := by
  obtain ⟨f, j, a, b⟩ := T; obtain ⟨f', j', a', b'⟩ := T'
  simp only [em, Tile.mk.injEq] at h
  obtain ⟨rfl, hj, h1, h2⟩ := h
  obtain rfl : j = j' := by omega
  dsimp only at hT hT'
  have key : ∀ {x y u v : ℕ}, u < 2 ^ j → v < 2 ^ j → x * 2 ^ j + u = y * 2 ^ j + v → x = y ∧ u = v := fun {x y u v} hu hv h => by
    have p : 0 < 2 ^ j := by positivity
    have d := congrArg (· / 2 ^ j) h
    simp only [mul_comm _ (2 ^ j), Nat.mul_add_div p, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv, add_zero] at d
    subst d; exact ⟨rfl, by omega⟩
  obtain ⟨c1, rfl⟩ := key hT.1 hT'.1 h1
  obtain ⟨c2, rfl⟩ := key hT.2 hT'.2 h2
  refine ⟨?_, rfl⟩
  rw [mem_II] at hf hf'
  obtain ⟨x, y, z⟩ := k; obtain ⟨x', y', z'⟩ := k'
  cases f <;> simp only [Ix.k1, Ix.k2, onF] at c1 c2 hf hf' <;> simp only [Ix.mk.injEq] <;> omega
#print axioms em_region
#print axioms em_inj
end FH.R4
