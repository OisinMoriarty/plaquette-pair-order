/-
FH.R4_Cube: **a filling of one cube by `8^e` dyadic cells whose raw faces are the outer faces.** One particle crosses the cube along a row of cells: the root record has the half-action that brings it in on
`x₁ = lo` and the one that takes it out on `x₁ = hi`; the crossings of the inner walls have new times in palette slots. For every cell: `WellFormed`, balance, parity, standard ports with anchor 0 on the inner
faces (`RegFace`), good raw tiles, `RawEmb` (so `RawFrom`), `SepC`. Interior cells (`e ≥ 2`) are `Regular`. No axioms, no `sorry`.
-/
import FH.R4_Geo
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R4
open FH FH.DR FH.X

variable (i n e κ : ℕ)
/-- crossing time of the wall `x₁ = l·h`: given on the two outer faces, new in between -/
def tm (ts : Fin (2 ^ e) → ℝ) (l : ℕ) : ℝ := if l = 0 then 1 / 2 + 1 / 48 else if h : l < 2 ^ e then ts ⟨l, h⟩ else 1
/-- the slots of the new times (palette `pal2`, slot `l mod 2`) -/
def SL : Set (Fin (2 ^ e) → ℝ) := {ts | ∀ l, 1 / 2 + (1 / 12 + 1 / 6 * ((l.1 % 2 : ℕ) : ℝ)) ≤ ts l ∧ ts l ≤ 1 / 2 + (1 / 12 + 1 / 6 * ((l.1 % 2 : ℕ) : ℝ)) + 1 / 12}
variable {e} in
theorem SL_ne : (SL e).Nonempty := ⟨fun l => 1 / 2 + (1 / 12 + 1 / 6 * ((l.1 % 2 : ℕ) : ℝ)), fun l => ⟨le_rfl, by linarith⟩⟩
/-- half-action of the cell to the right of the wall `l`, on its face `x₁ = lo` -/
def aL (ts : Fin (2 ^ e) → ℝ) (l : ℕ) : Action := ⟨tm e ts l, ⟨((l * hh i n : ℕ), (κ * hh i n : ℕ)), .c, .e⟩, .x1lo, (((κ * hh i n : ℕ) : ℤ), tm e ts l), .half⟩
/-- half-action of the cell to the left of the wall `l+1`, on its face `x₁ = hi` -/
def aR' (ts : Fin (2 ^ e) → ℝ) (l : ℕ) : Action := ⟨tm e ts (l + 1), ⟨((l * hh i n : ℕ) + (hh i n : ℕ) - 1, (κ * hh i n : ℕ)), .e, .c⟩, .x1hi, (((κ * hh i n : ℕ) : ℤ), tm e ts (l + 1)), .half⟩
def ww : Word := wJ pal2 (LL_pos i n e) (gB i)
/-- record of the cell `k` -/
def rc (ts : Fin (2 ^ e) → ℝ) (k : Ix) : Record := ⟨ww i n e, ww i n e, if k.b = κ ∧ k.c = 0 then [aL i n e κ ts k.a, aR' i n e κ ts k.a] else []⟩
/-- record of the cube: the two outer crossings only -/
def rr : Record := ⟨ww i n e, ww i n e, [aL i n e κ (fun _ => 0) 0, aR' i n e κ (fun _ => 0) (2 ^ e - 1)]⟩
variable {i n e κ}
theorem tm0 (ts : Fin (2 ^ e) → ℝ) : tm e ts 0 = 1 / 2 + 1 / 48 := by simp [tm]
theorem tmE (ts : Fin (2 ^ e) → ℝ) : tm e ts (2 ^ e) = 1 := by simp [tm]
theorem tm_mid {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {l : ℕ} (h0 : l ≠ 0) (h1 : l < 2 ^ e) :
    1 / 2 + (1 / 12 + 1 / 6 * ((l % 2 : ℕ) : ℝ)) ≤ tm e ts l ∧ tm e ts l ≤ 1 / 2 + (1 / 12 + 1 / 6 * ((l % 2 : ℕ) : ℝ)) + 1 / 12 := by
  unfold tm; rw [if_neg h0, dif_pos h1]; exact hts ⟨l, h1⟩
theorem tm_rng {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) (l : ℕ) (h1 : l ≤ 2 ^ e) : 1 / 2 + 1 / 48 ≤ tm e ts l ∧ tm e ts l ≤ 1 := by
  rcases Nat.eq_zero_or_pos l with rfl | h0
  · rw [tm0]; norm_num
  rcases h1.lt_or_eq with h | rfl
  · obtain ⟨a, b⟩ := tm_mid hts h0.ne' h
    have : l % 2 = 0 ∨ l % 2 = 1 := by omega
    rcases this with q | q <;> rw [q] at a b <;> push_cast at a b <;> constructor <;> linarith
  · rw [tmE]; norm_num
/-- consecutive walls are crossed at times at least `1/48` apart -/
theorem tm_gap {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) (he : 1 ≤ e) (l : ℕ) (h1 : l < 2 ^ e) : 1 / 48 ≤ |tm e ts l - tm e ts (l + 1)| := by
  have h2 : 2 ≤ 2 ^ e := by calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases Nat.eq_zero_or_pos l with rfl | h0
  · obtain ⟨a, b⟩ := tm_mid hts (l := 1) one_ne_zero (by omega)
    rw [tm0, abs_sub_comm]; norm_num at a; rw [le_abs]; left; rw [zero_add]; linarith
  rcases (show l + 1 ≤ 2 ^ e from h1).lt_or_eq with h | h
  · obtain ⟨a, b⟩ := tm_mid hts h0.ne' h1
    obtain ⟨a', b'⟩ := tm_mid hts (l := l + 1) (by omega) h
    have : (l % 2 = 0 ∧ (l + 1) % 2 = 1) ∨ (l % 2 = 1 ∧ (l + 1) % 2 = 0) := by omega
    rcases this with ⟨q, q'⟩ | ⟨q, q'⟩ <;> rw [q] at a b <;> rw [q'] at a' b' <;> push_cast at a b a' b' <;> rw [le_abs]
    · right; linarith
    · left; linarith
  · obtain ⟨a, b⟩ := tm_mid hts h0.ne' h1
    rw [h, tmE]
    have : ((l % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : l % 2 ≤ 1)
    rw [le_abs]; right; linarith
/-- a new time against the two given ones -/
theorem tm_root {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {l : ℕ} (h0 : l ≠ 0) (h1 : l < 2 ^ e) : 1 / 48 ≤ |tm e ts l - (1 / 2 + 1 / 48)| ∧ 1 / 48 ≤ |tm e ts l - 1| := by
  obtain ⟨a, b⟩ := tm_mid hts h0 h1
  have p0 : (0 : ℝ) ≤ ((l % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have : ((l % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : l % 2 ≤ 1)
  constructor <;> rw [le_abs]
  · left; linarith
  · right; linarith
theorem hh_ge : 256 ≤ hh i n := by unfold hh gB; have := Nat.one_le_two_pow (n := i); have := Nat.one_le_two_pow (n := n); nlinarith [Nat.mul_le_mul ‹1 ≤ 2 ^ i› this]
theorem gB_ge : 256 ≤ gB i := by unfold gB; have := Nat.one_le_two_pow (n := i); omega

theorem mem_rc {ts : Fin (2 ^ e) → ℝ} {k : Ix} {a : Action} (h : a ∈ (rc i n e κ ts k).acts) : (k.b = κ ∧ k.c = 0) ∧ (a = aL i n e κ ts k.a ∨ a = aR' i n e κ ts k.a) := by
  unfold rc at h; dsimp only at h; split_ifs at h with hc
  · exact ⟨hc, by simpa using h⟩
  · simp at h
theorem dn_le' {ts : Fin (2 ^ e) → ℝ} {k : Ix} {l : List Action} (h : l.Sublist (rc i n e κ ts k).acts) : |((sumDn l : ℤ) : ℝ)| ≤ 2 := by
  have key : ∀ m : List Action, |sumDn m| ≤ (m.map fun a => |a.u.dn|).sum := by
    intro m
    induction m with
    | nil => simp [sumDn]
    | cons a m ih =>
      have : sumDn (a :: m) = a.u.dn + sumDn m := by simp [sumDn]
      rw [this]; simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (by linarith)
  have h2 : (l.map fun a => |a.u.dn|).sum ≤ ((rc i n e κ ts k).acts.map fun a => |a.u.dn|).sum :=
    (h.map _).sum_le_sum fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
  have h3 : ((rc i n e κ ts k).acts.map fun a => |a.u.dn|).sum ≤ 2 := by unfold rc; dsimp only; split_ifs <;> simp [aL, aR', Unit1.dn, Letter.n]
  exact_mod_cast (key l).trans (h2.trans h3)
theorem rc_wf {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) : WellFormed (cel i n k) (rc i n e κ ts k) := by
  intro a ha
  obtain ⟨⟨h1, h2⟩, h⟩ := mem_rc ha
  have p := hh_ge (i := i) (n := n)
  have pr : (256 : ℝ) ≤ hh i n := by exact_mod_cast p
  have t0 : (cel i n k).t0 = 1 / 2 := by simp [cel, h2]
  have t1 : (cel i n k).t1 = 1 / 2 + hh i n := by simp [Box.t1, cel, h2]
  have ka := hk.1
  rcases h with rfl | rfl
  · obtain ⟨r1, r2⟩ := tm_rng hts k.a (by omega)
    refine ⟨?_, by rw [t0]; simp only [aL]; linarith, by rw [t1]; simp only [aL]; linarith, fun _ => ⟨rfl, by simp [aL, Unit1.dn, Letter.n]⟩, fun _ => ⟨rfl, fun _ => ?_⟩⟩
    · rw [mem_cel, h1]; simp only [aL]; push_cast; omega
    · simp [aL, cel]
  · obtain ⟨r1, r2⟩ := tm_rng hts (k.a + 1) (by omega)
    refine ⟨?_, by rw [t0]; simp only [aR']; linarith, by rw [t1]; simp only [aR']; linarith, fun _ => ⟨rfl, by simp [aR', Unit1.dn, Letter.n]⟩, fun _ => ⟨rfl, fun _ => ?_⟩⟩
    · rw [mem_cel, h1]; simp only [aR']; push_cast; omega
    · simp [aR', cel]
theorem rc_net (ts : Fin (2 ^ e) → ℝ) (k : Ix) : netCount (cel i n k) (rc i n e κ ts k) = 0 ∧ netParity (cel i n k) (rc i n e κ ts k) = 0 := by
  unfold rc netCount netParity; dsimp only; split_ifs <;> simp [sumDn, aL, aR', Unit1.dn, Unit1.dpar, Letter.n, Letter.par]
open Classical in
theorem on_ne {ts : Fin (2 ^ e) → ℝ} {k : Ix} {T : Tile} (h1 : T.f ≠ .x1lo) (h2 : T.f ≠ .x1hi) : onTile (cel i n k) (rc i n e κ ts k) T = [] := by
  unfold onTile; rw [List.filter_eq_nil_iff]
  intro a ha
  have : a.f ≠ T.f := by rcases (mem_rc ha).2 with rfl | rfl <;> [exact fun h => h1 h.symm; exact fun h => h2 h.symm]
  simp [this]
open Classical in
theorem onR_ne {T : Tile} (h1 : T.f ≠ .x1lo) (h2 : T.f ≠ .x1hi) : onTile (QQ i n e) (rr i n e κ) T = [] := by
  unfold onTile; rw [List.filter_eq_nil_iff]
  intro a ha
  have : a.f ≠ T.f := by
    simp only [rr, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> [exact fun h => h1 h.symm; exact fun h => h2 h.symm]
  simp [this]
open Classical in
theorem on_lo {ts : Fin (2 ^ e) → ℝ} {k : Ix} {T : Tile} (h1 : T.f = .x1lo) :
    onTile (cel i n k) (rc i n e κ ts k) T = if (k.b = κ ∧ k.c = 0) ∧ ((((κ * hh i n : ℕ) : ℤ) : ℝ), tm e ts k.a) ∈ T.region (cel i n k) then [aL i n e κ ts k.a] else [] := by
  unfold onTile rc; dsimp only
  split_ifs with a b b
  · have b2 := b.2; push_cast at b2; simp [aL, aR', h1, b2]
  · have : ((((κ * hh i n : ℕ) : ℤ) : ℝ), tm e ts k.a) ∉ T.region (cel i n k) := fun h => b ⟨a, h⟩
    push_cast at this; simp [aL, aR', h1, this]
  · exact absurd b.1 a
  · rfl
open Classical in
theorem on_hi {ts : Fin (2 ^ e) → ℝ} {k : Ix} {T : Tile} (h1 : T.f = .x1hi) :
    onTile (cel i n k) (rc i n e κ ts k) T = if (k.b = κ ∧ k.c = 0) ∧ ((((κ * hh i n : ℕ) : ℤ) : ℝ), tm e ts (k.a + 1)) ∈ T.region (cel i n k) then [aR' i n e κ ts k.a] else [] := by
  unfold onTile rc; dsimp only
  split_ifs with a b b
  · have b2 := b.2; push_cast at b2; simp [aL, aR', h1, b2]
  · have : ((((κ * hh i n : ℕ) : ℤ) : ℝ), tm e ts (k.a + 1)) ∉ T.region (cel i n k) := fun h => b ⟨a, h⟩
    push_cast at this; simp [aL, aR', h1, this]
  · exact absurd b.1 a
  · rfl
/-- a point of the row in a tile of a face `x₁ = const` of the cell: the cell is in the row -/
theorem row_of {k : Ix} {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hf : T.f = .x1lo ∨ T.f = .x1hi) {t : ℝ} (ht : t ≤ 1) (h : ((((κ * hh i n : ℕ) : ℤ) : ℝ), t) ∈ T.region (cel i n k)) :
    k.b = κ ∧ k.c = 0 := by
  obtain ⟨h1, h2, h3⟩ := tl hT
  have := reg_top h1 h2 h3 h
  have p : (256 : ℝ) ≤ hh i n := by exact_mod_cast hh_ge
  have q : ((k.b : ℝ) * hh i n ≤ κ * hh i n ∧ (κ : ℝ) * hh i n < k.b * hh i n + hh i n) ∧ 1 / 2 + k.c * hh i n ≤ t := by
    rcases hf with hf | hf <;> rw [hf] at this <;> · dsimp only at this; push_cast at this; exact ⟨this.1, this.2.1⟩
  obtain ⟨⟨a, b⟩, c⟩ := q
  constructor
  · have a1 : (k.b : ℝ) ≤ κ := le_of_mul_le_mul_right a (by linarith)
    have a2 : (κ : ℝ) < k.b + 1 := by by_contra hc; push_neg at hc; nlinarith
    have a1 : k.b ≤ κ := by exact_mod_cast a1
    have a2 : κ < k.b + 1 := by exact_mod_cast a2
    omega
  · by_contra hc
    have : (1 : ℝ) ≤ k.c := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc
    nlinarith
theorem tm_raw (ts ts' : Fin (2 ^ e) → ℝ) : tm e ts 0 = tm e ts' 0 ∧ tm e ts (2 ^ e) = tm e ts' (2 ^ e) := by rw [tm0, tm0, tmE, tmE]; exact ⟨rfl, rfl⟩
/-- **a raw tile carries the actions of the root** -/
theorem on_raw {ts : Fin (2 ^ e) → ℝ} {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hf : T.f ∈ II e k) :
    onTile (QQ i n e) (rr i n e κ) (em e k T) = onTile (cel i n k) (rc i n e κ ts k) T := by
  classical
  obtain ⟨h1, h2, h3⟩ := tl hT
  have R := em_region (i := i) hk h1 h2 h3
  rw [mem_II] at hf
  by_cases a : T.f = .x1lo
  · rw [a] at hf; have ka : k.a = 0 := hf
    rw [on_lo a, ka, tm0]
    have e1 : onTile (QQ i n e) (rr i n e κ) (em e k T) = if ((((κ * hh i n : ℕ) : ℤ) : ℝ), (1 / 2 + 1 / 48 : ℝ)) ∈ T.region (cel i n k) then [aL i n e κ ts 0] else [] := by
      have e0 : aL i n e κ (fun _ => 0) 0 = aL i n e κ ts 0 := by simp [aL, tm0]
      have e2 : (em e k T).f = .x1lo := a
      unfold onTile rr; rw [R, e2, e0]
      split_ifs with b <;> push_cast at b <;> simp [aL, aR', tm0, b] <;> norm_num at b ⊢ <;> simp [b]
    rw [e1]
    by_cases b : ((((κ * hh i n : ℕ) : ℤ) : ℝ), (1 / 2 + 1 / 48 : ℝ)) ∈ T.region (cel i n k)
    · rw [if_pos b, if_pos ⟨row_of hT (.inl a) (by norm_num) b, b⟩]
    · rw [if_neg b, if_neg fun h => b h.2]
  by_cases b : T.f = .x1hi
  · rw [b] at hf; have ka : k.a + 1 = 2 ^ e := hf
    rw [on_hi b, ka, tmE]
    have ka' : 2 ^ e - 1 = k.a := by omega
    have e1 : onTile (QQ i n e) (rr i n e κ) (em e k T) = if ((((κ * hh i n : ℕ) : ℤ) : ℝ), (1 : ℝ)) ∈ T.region (cel i n k) then [aR' i n e κ ts k.a] else [] := by
      have e0 : aR' i n e κ (fun _ => 0) (2 ^ e - 1) = aR' i n e κ ts k.a := by rw [ka']; simp [aR', ka, tmE]
      have e2 : (em e k T).f = .x1hi := b
      unfold onTile rr; rw [R, e2, e0]
      split_ifs with b <;> push_cast at b <;> simp [aL, aR', ka, tmE, b]
    rw [e1]
    by_cases c : ((((κ * hh i n : ℕ) : ℤ) : ℝ), (1 : ℝ)) ∈ T.region (cel i n k)
    · rw [if_pos c, if_pos ⟨row_of hT (.inr b) le_rfl c, c⟩]
    · rw [if_neg c, if_neg fun h => c h.2]
  · rw [on_ne a b, onR_ne (T := em e k T) a b]
/-- **`RawEmb`: the raw tiles of a cell are tiles of the cube** -/
theorem rawEmb {ts : Fin (2 ^ e) → ℝ} {k : Ix} (hk : k.Ok e) : RawEmb (gB i) (QQ i n e) (rr i n e κ) (cel i n k) (rc i n e κ ts k) (II e k) (em e k) := fun T hT hf => by
  obtain ⟨h1, h2, h3⟩ := tl hT
  exact ⟨em_mem hk hT, rfl, em_region hk h1 h2 h3, em_width k T, on_raw hk hT hf, em_sites hk h1 h2 h3, fun x _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
#print axioms rawEmb
end FH.R4
