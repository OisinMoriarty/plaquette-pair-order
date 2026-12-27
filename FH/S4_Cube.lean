/-
FH.S4_Cube (checker S4): the cells of FH.R4_Cube with
 * words of density `1 + q/𝖡²` (anchor `∓q/𝖡²` on every temporal wall, not zero),
 * on the bottom face of the cube two BAD elementary tiles (excess `q ± g`),
 * the two half-actions of the particle that crosses the cube, and two added actions (pins) on the raw lateral face `x₁ = 0`, on the elementary tile that also carries the half-action.
No axioms, no `sorry`.
-/
import FH.S4_Word
import FH.R4_Fill
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.S4
open FH FH.DR FH.X FH.R4 FH.Fin
variable (i n e κ : ℕ) (q g : ℤ)
def pA : Action := ⟨7 / 8, ⟨(0, ((κ * hh i n : ℕ) : ℤ) + 8), .c, .d⟩, .x1lo, ((((κ * hh i n : ℕ) : ℤ) + 8 : ℤ), 7 / 8), .added⟩
def pB : Action := ⟨15 / 16, ⟨(0, ((κ * hh i n : ℕ) : ℤ) + 8), .d, .c⟩, .x1lo, ((((κ * hh i n : ℕ) : ℤ) + 8 : ℤ), 15 / 16), .added⟩
def pn (k : Ix) : List Action := if k.a = 0 ∧ k.b = κ ∧ k.c = 0 then [pA i n κ, pB i n κ] else []
def rc2 (ts : Fin (2 ^ e) → ℝ) (k : Ix) : Record := ⟨if k.c = 0 then wq i n e q g else wq i n e q 0, wq i n e q 0, (rc i n e κ ts k).acts ++ pn i n κ k⟩
def rr2 : Record := ⟨wq i n e q g, wq i n e q 0, (rr i n e κ).acts ++ [pA i n κ, pB i n κ]⟩
/-- the anchors -/
def an : Face → ℝ | .tlo => -(q / (gB i : ℝ) ^ 2) | .thi => q / (gB i : ℝ) ^ 2 | _ => 0
/-- what is used of the parameters -/
structure Hz (P : Params) (h : ℝ) : Prop where
  hy : Hy i n e κ P h
  z : |(q : ℝ)| + |(g : ℝ)| ≤ (gB i : ℝ) ^ 2 / 2
  n1 : 1 ≤ n
  hq : |(q : ℝ)| ≤ h * (gB i : ℝ) ^ 2
  h4 : 4 ≤ h * (gB i : ℝ) ^ 2
  C4 : 4 ≤ P.C₀ * (gB i : ℝ) ^ 2
  hQ : 4 ≤ P.h₀ * (gB i : ℝ) ^ 2
  hg : h * (gB i : ℝ) ^ 2 + |(q : ℝ)| < |(g : ℝ)|
variable {i n e κ q g} {P : Params} {h : ℝ}
theorem Hz.sz (hz : Hz i n e κ q g P h) : Sz i q g := ⟨hz.z⟩
theorem Hz.sz0 (hz : Hz i n e κ q g P h) : Sz i q 0 := ⟨by have := hz.z; have := abs_nonneg (g : ℝ); push_cast; rw [abs_zero]; linarith⟩
theorem mem_pn {k : Ix} {a : Action} (h : a ∈ pn i n κ k) : (k.a = 0 ∧ k.b = κ ∧ k.c = 0) ∧ (a = pA i n κ ∨ a = pB i n κ) := by
  unfold pn at h; split_ifs at h with hc
  · exact ⟨hc, by simpa using h⟩
  · simp at h
theorem pn_f {k : Ix} {a : Action} (h : a ∈ pn i n κ k) : a.f = .x1lo := by rcases (mem_pn h).2 with rfl | rfl <;> rfl
theorem pn_k {k : Ix} {a : Action} (h : a ∈ pn i n κ k) : a.kind = .added := by rcases (mem_pn h).2 with rfl | rfl <;> rfl
theorem pn_I {k : Ix} {a : Action} (h : a ∈ pn i n κ k) : a.f ∈ II e k := by rw [pn_f h, mem_II]; exact (mem_pn h).1.1
open Classical in
theorem on2 (ts : Fin (2 ^ e) → ℝ) (k : Ix) (T : Tile) : onTile (cel i n k) (rc2 i n e κ q g ts k) T = onTile (cel i n k) (rc i n e κ ts k) T ++
    (pn i n κ k).filter fun a => decide (a.f = T.f ∧ a.foot ∈ T.region (cel i n k)) := by
  unfold onTile rc2; rw [List.filter_append]
open Classical in
/-- on a face that is not raw there are no added actions -/
theorem on2_std (ts : Fin (2 ^ e) → ℝ) {k : Ix} {T : Tile} (hf : T.f ∉ II e k) : onTile (cel i n k) (rc2 i n e κ q g ts k) T = onTile (cel i n k) (rc i n e κ ts k) T := by
  rw [on2, List.filter_eq_nil_iff.2, List.append_nil]
  intro a ha; simp only [decide_eq_true_eq]; rintro ⟨h1, -⟩; exact hf (h1 ▸ pn_I ha)
open Classical in
theorem on2_tem (ts : Fin (2 ^ e) → ℝ) {k : Ix} {T : Tile} (hf : T.f.temporal = true) : onTile (cel i n k) (rc2 i n e κ q g ts k) T = [] := by
  have h1 : T.f ≠ .x1lo := fun h => by rw [h] at hf; exact absurd hf (by decide)
  have h2 : T.f ≠ .x1hi := fun h => by rw [h] at hf; exact absurd hf (by decide)
  rw [on2, on_ne h1 h2, List.nil_append, List.filter_eq_nil_iff]
  intro a ha; simp only [decide_eq_true_eq]; rintro ⟨h3, -⟩; exact h1 (h3 ▸ pn_f ha)
theorem dn4 {ts : Fin (2 ^ e) → ℝ} {k : Ix} {l : List Action} (h : l.Sublist (rc2 i n e κ q g ts k).acts) : |((sumDn l : ℤ) : ℝ)| ≤ 4 := by
  have key : ∀ m : List Action, |sumDn m| ≤ (m.map fun a => |a.u.dn|).sum := by
    intro m
    induction m with
    | nil => simp [sumDn]
    | cons a m ih =>
      have : sumDn (a :: m) = a.u.dn + sumDn m := by simp [sumDn]
      rw [this]; simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (by linarith)
  have h2 : (l.map fun a => |a.u.dn|).sum ≤ ((rc2 i n e κ q g ts k).acts.map fun a => |a.u.dn|).sum :=
    (h.map _).sum_le_sum fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
  have h3 : ((rc2 i n e κ q g ts k).acts.map fun a => |a.u.dn|).sum ≤ 4 := by
    unfold rc2 rc pn; dsimp only; split_ifs <;> simp [aL, aR', pA, pB, Unit1.dn, Letter.n]
  exact_mod_cast (key l).trans (h2.trans h3)
/-- the two bad tiles -/
def tb (n : ℕ) (m : ℕ) : Tile := ⟨.tlo, n, m, 0⟩
def IsB (n : ℕ) (k : Ix) (T : Tile) : Prop := k = ⟨0, 0, 0⟩ ∧ (T = tb n 0 ∨ T = tb n 1)
theorem sg_good {k : Ix} {T : Tile} (hn : 1 ≤ n) (h1 : T.j ≤ n) (hf : T.f = .tlo) (hc : k.c = 0) (hb : ¬ IsB n k T) :
    sg (n + e) q g (T.j + e) (k.a * 2 ^ T.j + T.k1, k.b * 2 ^ T.j + T.k2) = q * 4 ^ (n - T.j) := by
  unfold sg; split_ifs with a
  · have hj : T.j = n := by omega
    have p : 2 ≤ 2 ^ n := by calc 2 = 2 ^ 1 := rfl
                           _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [hj, Nat.sub_self, pow_zero, mul_one]
    have x : ∀ m ≤ 1, ((k.a * 2 ^ n + T.k1, k.b * 2 ^ n + T.k2) : ℕ × ℕ) ≠ (m, 0) := fun m hm hh => by
      simp only [Prod.mk.injEq] at hh
      have ka : k.a = 0 := by by_contra hne; have := Nat.mul_le_mul_right (2 ^ n) (Nat.one_le_iff_ne_zero.2 hne); omega
      have kb : k.b = 0 := by by_contra hne; have := Nat.mul_le_mul_right (2 ^ n) (Nat.one_le_iff_ne_zero.2 hne); omega
      rw [ka, kb, zero_mul, zero_add, zero_add] at hh
      refine hb ⟨by obtain ⟨a, b, c⟩ := k; simp_all, ?_⟩
      obtain ⟨f, j, k1, k2⟩ := T
      simp only at hf hj hh; obtain ⟨rfl, rfl⟩ := hh; subst hf; subst hj
      interval_cases k1 <;> simp [tb]
    unfold dl; rw [if_neg (x 0 (by norm_num)), if_neg (x 1 le_rfl)]; simp
  · congr 2; omega
/-- excess of the word of a cell on its bottom or top tile -/
theorem exc (hz : Hz i n e κ q g P h) (ts : Fin (2 ^ e) → ℝ) {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hf : T.f.temporal = true) (hb : ¬ IsB n k T) :
    (NP (cel i n k) (if T.f = .tlo then (rc2 i n e κ q g ts k).wlo else (rc2 i n e κ q g ts k).whi) T : ℝ) - (T.sites (cel i n k)).card = q / (gB i : ℝ) ^ 2 * T.width (cel i n k) ^ 2 := by
  have g0 : (gB i : ℝ) ≠ 0 := by have := gB_pos i; positivity
  have h1 := (tl hT).1
  by_cases a : T.f = .tlo
  · rw [if_pos a]; unfold rc2; dsimp only
    split_ifs with c
    · rw [(wq_cel hz.sz hk hT hf).1, sg_good hz.n1 h1 a c hb, wid2 k h1]; field_simp
    · exact wq0 hz.sz0 hk hT hf
  · rw [if_neg a]; exact wq0 hz.sz0 hk hT hf
theorem mob (hz : Hz i n e κ q g P h) (ts : Fin (2 ^ e) → ℝ) {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hf : T.f.temporal = true) :
    Mobile (T.sites (cel i n k)) (if T.f = .tlo then (rc2 i n e κ q g ts k).wlo else (rc2 i n e κ q g ts k).whi) := by
  unfold rc2; dsimp only; split_ifs
  · exact (wq_cel hz.sz hk hT hf).2.2
  · exact (wq_cel hz.sz0 hk hT hf).2.2
  · exact (wq_cel hz.sz0 hk hT hf).2.2
/-- **fluxes**: the anchor times the area, up to 4 (up to 2 on standard faces), off the bad tiles -/
theorem flux2 (hz : Hz i n e κ q g P h) (ts : Fin (2 ^ e) → ℝ) {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hb : ¬ IsB n k T) :
    |flux P (cel i n k) (rc2 i n e κ q g ts k) T - an i q T.f * T.width (cel i n k) ^ 2| ≤ 4 := by
  have ν := hz.hy.ν
  by_cases hf : T.f.temporal = true
  · have E := exc hz ts hk hT hf hb
    have O := on2_tem (q := q) (g := g) (κ := κ) (i := i) (n := n) ts (k := k) hf
    unfold flux
    cases hh : T.f <;> rw [hh] at hf E <;> simp only [Face.temporal, Bool.false_eq_true] at hf <;> dsimp only <;> rw [O, ν, one_mul] <;> simp only [an, sumDn, List.map_nil, List.sum_nil, Int.cast_zero, sub_zero]
    · rw [if_pos rfl] at E; rw [E]; norm_num
    · rw [if_neg (by decide)] at E; rw [E]; norm_num
  · have D := dn4 (on_sub (cel i n k) (rc2 i n e κ q g ts k) T)
    unfold flux
    cases hh : T.f <;> rw [hh] at hf <;> simp only [Face.temporal, not_true_eq_false] at hf <;> dsimp only <;> simp only [an, zero_mul, sub_zero, abs_neg] <;> exact D
theorem big2 (hz : Hz i n e κ q g P h) {c w : ℝ} (hc : 0 ≤ c) (h1 : c ≤ h * (gB i : ℝ) ^ 2) (hw : (gB i : ℝ) ≤ w) : c / (gB i : ℝ) ^ 2 * w ^ 2 ≤ h * w ^ 2 := by
  have p : (0 : ℝ) < gB i := by exact_mod_cast gB_pos i
  gcongr; rw [div_le_iff₀ (by positivity)]; exact h1
/-- **all other tiles are good** -/
theorem good2 (hz : Hz i n e κ q g P h) (ts : Fin (2 ^ e) → ℝ) {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hb : ¬ IsB n k T) :
    ¬ Bad P h (cel i n k) (rc2 i n e κ q g ts k) T := by
  have p : (0 : ℝ) < gB i := by exact_mod_cast gB_pos i
  have w := width_cel k hT
  have b1 := big2 hz (abs_nonneg _) hz.hq w
  have b4 := big2 hz (by norm_num) hz.h4 w
  have w2 : (1 : ℝ) ≤ T.width (cel i n k) ^ 2 / (gB i : ℝ) ^ 2 := by rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ p.le w 2
  have b4 : 4 ≤ h * T.width (cel i n k) ^ 2 := by refine le_trans ?_ b4; rw [div_mul_eq_mul_div, mul_div_assoc]; linarith
  have eA : |(q : ℝ) / (gB i : ℝ) ^ 2 * T.width (cel i n k) ^ 2| ≤ h * T.width (cel i n k) ^ 2 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (gB i : ℝ) ^ 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ T.width (cel i n k) ^ 2)]; exact b1
  unfold Bad
  by_cases hf : T.f.temporal = true
  · rw [if_pos hf]; dsimp only
    have E := exc hz ts hk hT hf hb
    rintro (h' | h' | h')
    · rw [hz.hy.ν, one_mul, E] at h'; exact absurd h' (not_lt.2 eA)
    · have O := on2_tem (q := q) (g := g) (κ := κ) (i := i) (n := n) ts (k := k) hf
      unfold flux at h'
      cases hh : T.f <;> rw [hh] at hf E h' <;> simp only [Face.temporal, Bool.false_eq_true] at hf <;> dsimp only at h' <;> rw [O, hz.hy.ν, one_mul] at h' <;>
        simp only [sumDn, List.map_nil, List.sum_nil, Int.cast_zero, sub_zero] at h'
      · rw [if_pos rfl] at E; rw [E, abs_neg] at h'; exact absurd h' (not_lt.2 eA)
      · rw [if_neg (by decide)] at E; rw [E] at h'; exact absurd h' (not_lt.2 eA)
    · exact h' (mob hz ts hk hT hf)
  · rw [if_neg hf]; rintro ⟨θ, h' | h'⟩
    · linarith [dn4 (List.filter_sublist.trans (on_sub (cel i n k) (rc2 i n e κ q g ts k) T) : (((onTile (cel i n k) (rc2 i n e κ q g ts k) T).filter fun a => decide (a.t < θ))).Sublist _)]
    · linarith [dn4 (List.filter_sublist.trans (on_sub (cel i n k) (rc2 i n e κ q g ts k) T) : (((onTile (cel i n k) (rc2 i n e κ q g ts k) T).filter fun a => decide (θ ≤ a.t))).Sublist _)]
theorem tb_mem {m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 1) (k : Ix) : tb n m ∈ allTiles (gB i) (cel i n k) := by
  have p : 2 ≤ 2 ^ n := by calc 2 = 2 ^ 1 := rfl
                         _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact Finset.mem_biUnion.2 ⟨n, by rw [ll_c]; exact Finset.mem_range.2 (Nat.lt_succ_self _), mem_tilesAt_D.2 ⟨rfl, by simp only [tb]; omega, by simp only [tb]; omega⟩⟩
/-- **the two tiles are bad** as soon as `|g| > h𝖡² + |q|` -/
theorem bad2 (hz : Hz i n e κ q g P h) (ts : Fin (2 ^ e) → ℝ) {m : ℕ} (hm : m ≤ 1) :
    Bad P h (cel i n ⟨0, 0, 0⟩) (rc2 i n e κ q g ts ⟨0, 0, 0⟩) (tb n m) := by
  have hk : (⟨0, 0, 0⟩ : Ix).Ok e := ⟨by positivity, by positivity, by positivity⟩
  have E := (wq_cel (k := ⟨0, 0, 0⟩) hz.sz hk (tb_mem (i := i) hz.n1 hm _) (show (tb n m).f.temporal = true from rfl)).1
  unfold Bad; rw [if_pos (show (tb n m).f.temporal = true from rfl)]; dsimp only
  left; rw [if_pos (show (tb n m).f = .tlo from rfl), hz.hy.ν, one_mul, wid2 _ (show (tb n m).j ≤ n from le_rfl)]
  rw [show (rc2 i n e κ q g ts ⟨0, 0, 0⟩).wlo = wq i n e q g by unfold rc2; simp, E]
  have a1 := abs_sub_abs_le_abs_sub (g : ℝ) (-q)
  have a2 := abs_sub_abs_le_abs_sub (g : ℝ) q
  rw [abs_neg] at a1
  have hg := hz.hg
  simp only [tb, sg, dl, zero_mul, zero_add, Nat.sub_self, pow_zero, mul_one, if_true]
  interval_cases m
  · simp; rw [show (q : ℝ) + g = g - -q by ring]; linarith
  · simp; rw [abs_sub_comm]; linarith
#print axioms flux2
#print axioms good2
#print axioms bad2
end FH.S4
