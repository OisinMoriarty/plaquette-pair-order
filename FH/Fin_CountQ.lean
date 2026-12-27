/-
FH.Fin_CountQ: the parenthesis of Theorem D.17 (lines 3434–3435): without condition (Q) the class of records contains
records with zero kernel. All tests, the separation of the times and the geometric conditions are verified. 
-/
import FH.Fin_Count
import FH.Fin_Tiles
import Mathlib.Algebra.BigOperators.Intervals

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Finset
open scoped ENNReal
noncomputable section
namespace FH.Fin
open FH Letter

/-- the conditions on added actions in D.17, without (Q) -/
structure AddedOkNoQ (Csep : ℝ) (P : Params) (Q : Box) (lam : Record) : Prop where
  pin : ∀ a ∈ lam.added, pinMove a.u.a a.u.a' = true
  near : ∀ a ∈ lam.added, 0 ≤ faceDepth Q a.f a.u.x a.t ∧ faceDepth Q a.f a.u.x a.t ≤ 4
  foot : ∀ a ∈ lam.added, a.foot = faceFoot a.f a.u.x a.t
  sepSelf : lam.added.Pairwise fun a b => Q.s ^ (-Csep) ≤ |a.t - b.t|
  sepClock : ∀ a ∈ lam.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|
  sepPlane : ∀ a ∈ lam.added, ∀ k ≤ 2 ^ lastLevel P.B Q.s,
    Q.s ^ (-Csep) ≤ |a.t - tplane Q (lastLevel P.B Q.s) k|

theorem addedOk_iff (P : Params) (Csep : ℝ) (Q : Box) (lam : Record) :
    AddedOk P Csep Q lam ↔ AddedOkNoQ Csep P Q lam ∧ CondQ P Q lam :=
  ⟨fun h => ⟨⟨h.pin, h.near, h.foot, h.sepSelf, h.sepClock, h.sepPlane⟩, h.condQ⟩,
    fun h => ⟨h.1.pin, h.1.near, h.1.foot, h.1.sepSelf, h.1.sepClock, h.1.sepPlane, h.2⟩⟩

/-- the box `[0,S)² × (1/2, 1/2+S)` -/
def exBox (S : ℕ) (hS : 0 < S) : Box where
  x1 := 0
  x2 := 0
  L1 := S
  L2 := S
  t0 := 1 / 2
  len := S
  s := S
  ph := ⟨(0, 0), false, false, false⟩
  hlen := by exact_mod_cast hS

/-- columns `e`, `d` alternating: one unit of count per site on average, all letters blank -/
def exWord : Word := fun x => if x.1 % 2 = 0 then e else d

def exFrom : Fin 4 → Letter | 0 => e | 1 => c | 2 => d | 3 => c
def exTo : Fin 4 → Letter | 0 => c | 1 => d | 2 => c | 3 => e
def sq (q : ℕ) : Finset Site := Ico 0 (q : ℤ) ×ˢ Ico 0 (q : ℤ)
/-- running number of an action -/
def code (q : ℕ) (z : Fin 4 × Site) : ℤ := z.1.val * (q * q) + z.2.1 * q + z.2.2
def exTime (q : ℕ) (z : Fin 4 × Site) : ℝ := 3 / 2 + code q z / (4 * q * q)
def exAct (q : ℕ) (z : Fin 4 × Site) : Action :=
  ⟨exTime q z, ⟨z.2, exFrom z.1, exTo z.1⟩, .tlo, ((z.2.1 : ℝ), (z.2.2 : ℝ)), .added⟩
/-- `e→c` on all sites of a square of side `q`, then `c→d`, later undone: `d→c`, `c→e` -/
def exRec (q : ℕ) : Record := ⟨exWord, exWord, (univ ×ˢ sq q).toList.map (exAct q)⟩

section ex
variable {S q : ℕ}

theorem mem_ex {q : ℕ} {a : Action} (h : a ∈ (exRec q).acts) :
    ∃ i : Fin 4, ∃ x1 x2 : ℤ, a = exAct q (i, x1, x2) ∧ 0 ≤ x1 ∧ x1 < q ∧ 0 ≤ x2 ∧ x2 < q := by
  obtain ⟨⟨i, x1, x2⟩, hz, rfl⟩ := List.mem_map.1 h
  simp only [mem_toList, sq, mem_product, mem_univ, true_and, mem_Ico] at hz
  exact ⟨i, x1, x2, rfl, hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩

theorem code_bounds {i : Fin 4} {x1 x2 : ℤ} (h1 : 0 ≤ x1) (h2 : x1 < q) (h3 : 0 ≤ x2) (h4 : x2 < q) :
    (i.val : ℤ) * (q * q) ≤ code q (i, x1, x2) ∧ code q (i, x1, x2) < (i.val + 1) * (q * q) := by
  unfold code
  constructor <;> nlinarith

theorem code_inj {i i' : Fin 4} {x1 x2 y1 y2 : ℤ} (h1 : 0 ≤ x1) (h2 : x1 < q) (h3 : 0 ≤ x2) (h4 : x2 < q)
    (g1 : 0 ≤ y1) (g2 : y1 < q) (g3 : 0 ≤ y2) (g4 : y2 < q)
    (h : code q (i, x1, x2) = code q (i', y1, y2)) : (i, x1, x2) = (i', y1, y2) := by
  have b1 := code_bounds (i := i) h1 h2 h3 h4
  have b2 := code_bounds (i := i') g1 g2 g3 g4
  have hq : (0 : ℤ) < q * q := by nlinarith
  have hi : (i.val : ℤ) = i'.val := by
    have c1 : (i.val : ℤ) < i'.val + 1 := lt_of_mul_lt_mul_right (by linarith) hq.le
    have c2 : (i'.val : ℤ) < i.val + 1 := lt_of_mul_lt_mul_right (by linarith) hq.le
    omega
  have hi' : i = i' := Fin.ext (by exact_mod_cast hi)
  subst hi'
  unfold code at h
  have h5 : x1 = y1 := by
    have hq' : (0 : ℤ) < q := by linarith
    have c1 : x1 < y1 + 1 := lt_of_mul_lt_mul_right (by simp only at h; nlinarith) hq'.le
    have c2 : y1 < x1 + 1 := lt_of_mul_lt_mul_right (by simp only at h; nlinarith) hq'.le
    omega
  subst h5
  simp only at h
  have : x2 = y2 := by linarith
  rw [this]

theorem time_bounds {i : Fin 4} {x1 x2 : ℤ} (h1 : 0 ≤ x1) (h2 : x1 < q) (h3 : 0 ≤ x2) (h4 : x2 < q) :
    3 / 2 ≤ exTime q (i, x1, x2) ∧ exTime q (i, x1, x2) ≤ 5 / 2 := by
  have b := code_bounds (i := i) h1 h2 h3 h4
  have hq : (0 : ℤ) < q * q := by nlinarith
  have hq' : (0 : ℝ) < 4 * q * q := by have : (0 : ℝ) < q * q := by exact_mod_cast hq
                                       linarith
  have hi : (i.val : ℤ) + 1 ≤ 4 := by have := i.2; omega
  have c1 : (0 : ℤ) ≤ code q (i, x1, x2) := le_trans (by positivity) b.1
  have c2 : code q (i, x1, x2) ≤ 4 * q * q := by nlinarith
  have d1 : (0 : ℝ) ≤ code q (i, x1, x2) := by exact_mod_cast c1
  have d2 : (code q (i, x1, x2) : ℝ) ≤ 4 * q * q := by exact_mod_cast c2
  unfold exTime
  have := div_nonneg d1 hq'.le
  have := (div_le_one hq').2 d2
  constructor <;> linarith

theorem ex_kind {q : ℕ} : ∀ a ∈ (exRec q).acts, a.kind = .added ∧ a.f = .tlo := by
  intro a ha
  obtain ⟨i, x1, x2, rfl, _⟩ := mem_ex ha
  exact ⟨rfl, rfl⟩

theorem ex_sum {A : Type*} [AddCommMonoid A] (g : Action → A) :
    ((exRec q).acts.map g).sum = ∑ x ∈ sq q, ∑ i : Fin 4, g (exAct q (i, x)) := by
  simp only [exRec, List.map_map]
  rw [Finset.sum_map_toList, sum_product, sum_comm]
  rfl

theorem ex_onSum (Q : Box) (T : Tile) : onSum Q (exRec q) (fun a => a.u.dn) T = 0 := by
  rw [onSum_eq, ex_sum]
  refine sum_eq_zero fun x _ => ?_
  simp only [Fin.sum_univ_four, exAct, Unit1.dn, exFrom, exTo, n]
  by_cases h : Face.tlo = T.f
  · simp only [h, if_true]
    split <;> norm_num
  · simp [h]

theorem ex_onTile (Q : Box) (T : Tile) (hT : T.f ≠ .tlo) : onTile Q (exRec q) T = [] := by
  unfold onTile
  refine List.filter_eq_nil_iff.2 fun a ha => ?_
  have := (ex_kind a ha).2
  simp only [decide_eq_true_eq, not_and]
  intro h; exact absurd (h.symm.trans this) hT

/-- alternating sum over an interval with even ends -/
theorem alt_sum (a b : ℤ) (ha : 2 ∣ a) (hb : 2 ∣ b) :
    ∑ i ∈ Ico a b, (((if i % 2 = 0 then e else d : Letter).n : ℝ) - 1) = 0 := by
  rcases le_total b a with h | h
  · rw [Ico_eq_empty (not_lt.2 h)]; simp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b = a + 2 * m := by
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
    exact ⟨(y - x).toNat, by omega⟩
  subst hm
  clear hb h
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : Ico a (a + 2 * ((m + 1 : ℕ) : ℤ)) = insert (a + 2 * m + 1) (insert (a + 2 * m) (Ico a (a + 2 * m))) := by
      ext i; simp only [mem_Ico, mem_insert]; push_cast; omega
    rw [e1, sum_insert (by simp), sum_insert (by simp), ih]
    have h1 : (a + 2 * m + 1) % 2 = 1 := by omega
    have h2 : (a + 2 * (m : ℤ)) % 2 = 0 := by omega
    rw [h1, h2]
    norm_num [n]

variable (hS : 0 < S)

theorem ex_lattice (h : 256 ∣ S) : (exBox S hS).OnLattice := by
  refine ⟨?_, ?_, h, h⟩ <;> simp [exBox]

/-- sites of a temporal tile are a product of two intervals between planes -/
theorem ex_sites (h : 256 ∣ S) (T : Tile) (hT : T.f.temporal = true) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    T.sites (exBox S hS) =
      Ico (xplane 0 false 0 (0 + S) T.j T.k1) (xplane 0 false 0 (0 + S) T.j (T.k1 + 1)) ×ˢ
      Ico (xplane 0 false 0 (0 + S) T.j T.k2) (xplane 0 false 0 (0 + S) T.j (T.k2 + 1)) := by
  obtain ⟨f, j, k1, k2⟩ := T
  have hsub := tile_sub (ex_lattice hS h) f j k1 k2 h1 h2
  ext ⟨x, y⟩
  simp only [Tile.sites, mem_filter, mem_product, mem_Ico]
  have key : (((x : ℝ), (y : ℝ)) ∈ (⟨f, j, k1, k2⟩ : Tile).region (exBox S hS)) ↔
      (xplane 0 false 0 (0 + S) j k1 ≤ x ∧ x < xplane 0 false 0 (0 + S) j (k1 + 1)) ∧
      (xplane 0 false 0 (0 + S) j k2 ≤ y ∧ y < xplane 0 false 0 (0 + S) j (k2 + 1)) := by
    cases f <;> simp [Face.temporal] at hT <;>
    · simp only [Tile.region, ivl1, ivl2, exBox, Set.mem_prod, Set.mem_Ico, Int.cast_le, Int.cast_lt]
  rw [key]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h3 := hsub (key.2 h)
  cases f <;> simp [Face.temporal] at hT <;>
  · simp only [Tile.region, ivl1, ivl2, exBox, Set.mem_prod, Set.mem_Ico, xplane, if_true, zero_add,
      one_ne_zero, if_false, Int.cast_le, Int.cast_lt] at h3
    simp only [exBox, Box.sites, mem_product, mem_Ico, zero_add]
    exact h3

theorem xplane_even (h : 256 ∣ S) (j k : ℕ) : 2 ∣ xplane 0 false 0 (0 + S) j k := by
  obtain ⟨W, rfl⟩ := h
  have := xplane_eq 0 false 0 W j k
  simp only [mul_zero, add_zero, zero_add] at this
  push_cast
  rw [zero_add, this]
  exact Dvd.dvd.mul_right (by norm_num) _

theorem ex_siteSum (h : 256 ∣ S) (T : Tile) (hT : T.f.temporal = true) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    siteSum (exBox S hS) (fun x => ((exWord x).n : ℝ) - 1) T = 0 := by
  unfold siteSum
  rw [ex_sites hS h T hT h1 h2, sum_product_right]
  refine sum_eq_zero fun y _ => ?_
  exact alt_sum _ _ (xplane_even h _ _) (xplane_even h _ _)

theorem ex_flux (P : Params) (hν : P.ν = 1) (h : 256 ∣ S) (T : Tile) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    flux P (exBox S hS) (exRec q) T = 0 := by
  rw [flux_eq, ex_onSum, hν]
  by_cases hT : T.f.temporal = true
  · have := ex_siteSum hS h T hT h1 h2
    simp only [exRec, this]; simp
  · have e1 : T.f ≠ .thi := by rintro h; rw [h] at hT; exact hT rfl
    have e2 : T.f ≠ .tlo := by rintro h; rw [h] at hT; exact hT rfl
    simp [e1, e2]

theorem ex_count (h : 256 ∣ S) : count (exBox S hS).sites exWord = S * S := by
  have h0 : ∑ x ∈ (exBox S hS).sites, (((exWord x).n : ℝ) - 1) = 0 := by
    simp only [Box.sites, exBox]
    rw [sum_product_right]
    refine sum_eq_zero fun y _ => ?_
    refine alt_sum _ _ (by simp) ?_
    obtain ⟨W, rfl⟩ := h; push_cast; omega
  rw [sum_sub_distrib] at h0
  have h3 : ((exBox S hS).sites.card : ℝ) = S * S := by simp [Box.sites, exBox]
  simp only [sum_const, nsmul_eq_mul, mul_one, h3] at h0
  unfold count
  have : ((∑ x ∈ (exBox S hS).sites, (exWord x).n : ℤ) : ℝ) = ((S * S : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast this
end ex

/-- a spatial width is positive and at most twice the nominal one -/
theorem ex_width {S B : ℕ} (hB : 512 ≤ B) (h : 256 ∣ S) (j k : ℕ) (hk : k < 2 ^ j) (hr : (B : ℝ) ≤ S / 2 ^ j) :
    0 < xplane 0 false 0 (0 + S) j (k + 1) - xplane 0 false 0 (0 + S) j k ∧
    ((xplane 0 false 0 (0 + S) j (k + 1) - xplane 0 false 0 (0 + S) j k : ℤ) : ℝ) ≤ 2 * (S / 2 ^ j) := by
  have h1 := tile_width 0 false 0 S (by simp) h (S : ℝ) 0 (by simp) j k hk
  rw [zero_div, add_zero, abs_lt] at h1
  have h2 : (512 : ℝ) ≤ B := by exact_mod_cast hB
  constructor
  · have : (0 : ℝ) < ((xplane 0 false 0 (0 + S) j (k + 1) - xplane 0 false 0 (0 + S) j k : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  · linarith

theorem level_le {B : ℕ} {s : ℝ} (hB : 0 < B) (hs : (B : ℝ) ≤ s) {j : ℕ} (hj : j ≤ lastLevel B s) :
    (B : ℝ) ≤ s / 2 ^ j := by
  refine (lastLevel_spec B s hB hs).1.trans ?_
  have : (0 : ℝ) ≤ s := le_trans (by positivity) hs
  gcongr
  norm_num

set_option maxHeartbeats 1600000 in
/-- **The class of D.17 without condition (Q) contains records of zero kernel** (lines 3434–3435). For parameters with
`ν = 1`, `σ > 0`, `C₀ > 0`, `h₀ ≥ 0`, grain `𝖡 ≥ 512` a multiple of `256`, every `A₅ ≥ 0`, `Csep ≥ 3`: at every large side
`S`, a multiple of `1024` with `S ≥ 𝖡`, there is a cube of B.D1 and a record which is well formed, passes the tests of
the class `𝒜(A₅)`, has net count zero and even parity and satisfies all conditions on added actions except (Q), and
whose unpinned kernel is zero for every potential and every field. -/
theorem class_without_Q_has_zero_kernel (P : Params) (hν : P.ν = 1) (hσ : 0 < P.σ) (hC : 0 < P.C₀) (hh : 0 ≤ P.h₀)
    (hB : 512 ≤ P.B) (A₅ Csep : ℝ) (hA : 0 ≤ A₅) (hCs : 3 ≤ Csep) :
    ∃ S₀ : ℕ, ∀ S : ℕ, S₀ ≤ S → 1024 ∣ S → ∃ (Q : Box) (lam : Record), Q.IsCube ∧ Q.s = S ∧
      WellFormed Q lam ∧ Passes P (tolD17 P A₅) ⊤ Q lam ∧ AddedOkNoQ Csep P Q lam ∧
      netCount Q lam = 0 ∧ netParity Q lam = 0 ∧
      ∀ (b : Fin 3 → ℝ) (Φ : History → ℝ), Zcirc P 0 b Φ Q lam = 0 := by
  -- size of the side
  have ev : ∀ y K : ℝ, 0 < y → ∃ S₀ : ℕ, ∀ S : ℕ, S₀ ≤ S → K ≤ (S : ℝ) ^ y := by
    intro y K hy
    have := (tendsto_rpow_atTop hy).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨S₀, h⟩ := Filter.eventually_atTop.1 (this.eventually_ge_atTop K)
    exact ⟨S₀, fun S hS => h S hS⟩
  obtain ⟨S₁, hS₁⟩ := ev (3 * P.σ) 2 (by linarith)
  obtain ⟨S₂, hS₂⟩ := ev (2 * P.σ) (8 / P.C₀) (by linarith)
  refine ⟨max (max S₁ S₂) P.B, fun S hSge hdvd => ?_⟩
  have hSB : P.B ≤ S := le_trans (le_max_right _ _) hSge
  have g1 := hS₁ S (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hSge)
  have g2 := hS₂ S (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hSge)
  have hS0 : 0 < S := by omega
  have hSr : (512 : ℝ) ≤ S := by exact_mod_cast hB.trans hSB
  have hSBr : (P.B : ℝ) ≤ S := by exact_mod_cast hSB
  have hSpos : (0 : ℝ) < S := by linarith
  obtain ⟨u, hu⟩ := hdvd
  have h256 : 256 ∣ S := ⟨4 * u, by omega⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = 3 * (256 * u) := ⟨_, rfl⟩
  have hq4 : 4 * q = 3 * S := by omega
  have hq0 : 0 < q := by omega
  have hqS : q ≤ S := by omega
  have hqr : (4 : ℝ) * q = 3 * S := by exact_mod_cast hq4
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq0
  let Q := exBox S hS0
  let lam := exRec q
  have hQs : Q.s = S := rfl
  have hlat : Q.OnLattice := ex_lattice hS0 h256
  have hsites : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites := by
    intro a ha
    obtain ⟨i, x1, x2, rfl, a1, a2, a3, a4⟩ := mem_ex ha
    have : (q : ℤ) ≤ S := by exact_mod_cast hqS
    simp only [exAct, Q, exBox, Box.sites, mem_product, mem_Ico]
    omega
  have htime : ∀ a ∈ lam.acts, 3 / 2 ≤ a.t ∧ a.t ≤ 5 / 2 := by
    intro a ha
    obtain ⟨i, x1, x2, rfl, a1, a2, a3, a4⟩ := mem_ex ha
    exact time_bounds a1 a2 a3 a4
  have ht0 : Q.t0 = 1 / 2 := rfl
  have ht1 : Q.t1 = 1 / 2 + S := rfl
  have hwf : WellFormed Q lam := by
    intro a ha
    obtain ⟨b1, b2⟩ := htime a ha
    obtain ⟨k1, k2⟩ := ex_kind a ha
    refine ⟨hsites a ha, by rw [ht0]; linarith, by rw [ht1]; linarith, fun h => ?_, fun h => absurd k1 h⟩
    rw [k1] at h; exact absurd h (by decide)
  have hcaps : lam.caps = [] := List.filter_eq_nil_iff.2 fun a ha => by simp [(ex_kind a ha).1]
  have hclock : lam.clock = [] := by
    unfold Record.clock
    rw [List.filter_eq_nil_iff.2 fun a ha => by simp [(ex_kind a ha).1]]; rfl
  have hadd : lam.added = lam.acts := List.filter_eq_self.2 fun a ha => by simp [(ex_kind a ha).1]
  have hnet : netCount Q lam = 0 := by
    have : sumDn lam.acts = 0 := by
      unfold sumDn
      rw [ex_sum]
      exact sum_eq_zero fun x _ => by simp [Fin.sum_univ_four, exAct, Unit1.dn, exFrom, exTo, n]
    unfold netCount; rw [this]
    change count Q.sites exWord - count Q.sites exWord - 0 = 0
    ring
  have hpar : netParity Q lam = 0 := by
    have : (lam.acts.map fun a => a.u.dpar).sum = 0 := by
      rw [ex_sum]
      exact sum_eq_zero fun x _ => by simp [Fin.sum_univ_four, exAct, Unit1.dpar, exFrom, exTo, par]
    unfold netParity; rw [this]
    change parity Q.sites exWord - parity Q.sites exWord - 0 = 0
    ring
  have hTT : 0 ≤ TT P ⊤ Q.s := by unfold TT; rw [hQs]; positivity
  have hnS : ¬ Screened P ⊤ Q.s := by unfold Screened; simp
  have hlen : (lam.acts.length : ℝ) = 4 * (q * q) := by
    simp [lam, exRec, sq]
  -- tiles
  have tile : ∀ T ∈ allTiles P.B Q, T.j ≤ lastLevel P.B Q.s ∧ T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j := by
    intro T hT
    simp only [allTiles, mem_biUnion, tilesAt, mem_image, mem_product, mem_range, mem_univ, true_and] at hT
    obtain ⟨j, hj, ⟨f, k1, k2⟩, ⟨h1, h2⟩, rfl⟩ := hT
    exact ⟨by simp only; omega, h1, h2⟩
  have hflux : ∀ T ∈ allTiles P.B Q, flux P Q lam T = 0 := fun T hT =>
    ex_flux hS0 P hν h256 T (tile T hT).2.1 (tile T hT).2.2
  have hr : ∀ T ∈ allTiles P.B Q, (P.B : ℝ) ≤ S / 2 ^ T.j := fun T hT =>
    level_le (by omega) hSBr (tile T hT).1
  have hgood : ∀ T ∈ allTiles P.B Q, ¬ Bad P (2 * P.h₀) Q lam T := by
    intro T hT
    obtain ⟨t1, t2, t3⟩ := tile T hT
    have hw : 0 ≤ 2 * P.h₀ * T.width Q ^ 2 := by positivity
    unfold Bad
    split
    · next htemp =>
      have hword : (if T.f = .tlo then lam.wlo else lam.whi) = exWord := by split <;> rfl
      simp only [hword]
      rintro (h | h | h)
      · have h3 := ex_siteSum hS0 h256 T htemp t2 t3
        have h4 : (NP Q exWord T : ℝ) - P.ν * (T.sites Q).card = 0 := by
          rw [← h3, hν]; simp [siteSum, NP, count, Q]
        rw [h4, abs_zero] at h; exact absurd h (not_lt.2 hw)
      · rw [hflux T hT, abs_zero] at h; exact absurd h (not_lt.2 hw)
      · apply h
        refine Or.inl ⟨(xplane 0 false 0 (0 + S) T.j T.k1, xplane 0 false 0 (0 + S) T.j T.k2), ?_, ?_⟩
        · change _ ∈ T.sites (exBox S hS0)
          rw [ex_sites hS0 h256 T htemp t2 t3]
          have w1 := (ex_width hB h256 T.j T.k1 t2 (hr T hT)).1
          have w2 := (ex_width hB h256 T.j T.k2 t3 (hr T hT)).1
          simp only [mem_product, mem_Ico]; omega
        · unfold exWord; split <;> rfl
    · next htemp =>
      have hne : T.f ≠ .tlo := by rintro h; rw [h] at htemp; exact htemp rfl
      rw [show onTile Q lam T = [] from ex_onTile Q T hne]
      rintro ⟨θ, h | h⟩ <;> simp [sumDn] at h <;> exact absurd h (not_lt.2 hw)
  have hKP : ∀ T ∈ allTiles P.B Q, (KP Q lam T : ℝ) ≤ 16 * T.width Q ^ 2 := by
    intro T hT
    obtain ⟨t1, t2, t3⟩ := tile T hT
    by_cases hf : T.f = .tlo
    · have htemp : T.f.temporal = true := by rw [hf]; rfl
      have h1 : KP Q lam T ≤ 4 * #(T.sites Q) := by
        classical
        rw [KP_eq, onSum_eq, ex_sum]
        have : ∀ x ∈ sq q, (∑ i : Fin 4, if (exAct q (i, x)).f = T.f then
            (if (exAct q (i, x)).foot ∈ T.region Q then 1 else 0) else 0) =
            if ((x.1 : ℝ), (x.2 : ℝ)) ∈ T.region Q then 4 else 0 := by
          intro x hx
          refine (sum_congr rfl fun i _ => if_pos hf.symm).trans ?_
          change (∑ _i : Fin 4, if ((x.1 : ℝ), (x.2 : ℝ)) ∈ T.region Q then 1 else 0) = _
          rw [sum_const]
          split <;> simp
        rw [sum_congr rfl this, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
        refine Nat.mul_le_mul_left 4 (card_le_card fun x hx => ?_)
        obtain ⟨m1, m2⟩ := mem_filter.1 hx
        unfold Tile.sites
        refine mem_filter.2 ⟨?_, m2⟩
        have : (q : ℤ) ≤ S := by exact_mod_cast hqS
        simp only [sq, mem_product, mem_Ico] at m1
        simp only [Q, exBox, Box.sites, mem_product, mem_Ico]; omega
      have h2 : (#(T.sites Q) : ℝ) ≤ 4 * T.width Q ^ 2 := by
        obtain ⟨w1, w1'⟩ := ex_width hB h256 T.j T.k1 t2 (hr T hT)
        obtain ⟨w2, w2'⟩ := ex_width hB h256 T.j T.k2 t3 (hr T hT)
        change (#(T.sites (exBox S hS0)) : ℝ) ≤ _
        rw [ex_sites hS0 h256 T htemp t2 t3, card_product, Int.card_Ico, Int.card_Ico]
        have z1 : (((xplane 0 false 0 (0 + S) T.j (T.k1 + 1) - xplane 0 false 0 (0 + S) T.j T.k1).toNat : ℤ) : ℝ) =
          _ := congrArg _ (Int.toNat_of_nonneg w1.le)
        have z2 : (((xplane 0 false 0 (0 + S) T.j (T.k2 + 1) - xplane 0 false 0 (0 + S) T.j T.k2).toNat : ℤ) : ℝ) =
          _ := congrArg _ (Int.toNat_of_nonneg w2.le)
        rw [Nat.cast_mul]
        have y1 : (0 : ℝ) ≤ ((xplane 0 false 0 (0 + S) T.j (T.k2 + 1) - xplane 0 false 0 (0 + S) T.j T.k2 : ℤ) : ℝ) := by
          exact_mod_cast w2.le
        have hwid : T.width Q = S / 2 ^ T.j := rfl
        rw [hwid]
        rw [Int.cast_natCast] at z1 z2
        rw [z1, z2]
        have y2 : (0 : ℝ) ≤ S / 2 ^ T.j := by positivity
        nlinarith [mul_le_mul w1' w2' y1 (by positivity)]
      have h3 : (KP Q lam T : ℝ) ≤ 4 * #(T.sites Q) := by exact_mod_cast h1
      linarith
    · have : KP Q lam T = 0 := by
        unfold KP; rw [show onTile Q lam T = [] from ex_onTile Q T hf]; rfl
      rw [this]; push_cast; positivity
  have hfeet : FeetOn Q lam := feetOn_of_wf lam hwf fun a ha => by
    obtain ⟨i, x1, x2, rfl, _⟩ := mem_ex (List.mem_filter.1 ha).1; rfl
  refine ⟨Q, lam, ⟨hlat, rfl, ?_, rfl⟩, rfl, hwf, ⟨?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩, ?_, hnet, hpar, ?_⟩
  · simp only [Q, exBox, sub_self, abs_zero]; positivity
  · -- test 1
    refine ⟨⟨fun j => ?_, fun a ha => ?_⟩, by rw [hcaps]; simp, hpar, fun _ => hnet⟩
    · have half : ∀ m : ℤ, η < |1 / 2 + (m : ℝ)| := by
        intro m
        unfold η
        rcases le_or_gt 0 m with hm | hm
        · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
          rw [abs_of_nonpos (by linarith)]; linarith
      constructor
      · have := half (-j); push_cast at this; rw [ht0]; convert this using 2
      · have := half (S - j); push_cast at this; rw [ht1]; convert this using 2; ring
    · have := htime a ha
      rw [ht0, ht1]; constructor <;> intro h <;> linarith
  · -- test 2
    unfold test2
    have h1 : ∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q lam T = lam.acts.length := by
      simp only [KP_eq]; rw [onSum_level hlat lam hfeet]; simp
    rw [h1, hlen, hQs]
    have h2 : (S : ℝ) ^ (2 + 3 * P.σ) = S ^ 2 * (S : ℝ) ^ (3 * P.σ) := by
      rw [Real.rpow_add hSpos]; norm_num
    rw [h2]
    have h3 : (S : ℝ) ^ 2 * 2 ≤ S ^ 2 * (S : ℝ) ^ (3 * P.σ) := by gcongr
    simp only [tolD17]
    nlinarith
  · exact ⟨by rw [hclock]; exact ⟨List.nodup_nil, capOrd_of_nocap fun a ha => by rw [(ex_kind a ha).1]; simp⟩, by rw [hclock]; simp⟩
  · unfold test4
    rw [hclock, if_neg hnS]
    have : gaps [] = [] := by simp [gaps]
    rw [this]
    simp only [List.map_nil, List.sum_nil, tolD17]
    have : 0 ≤ Q.s ^ P.σ * TT P ⊤ Q.s / Q.s := by rw [hQs] at *; positivity
    linarith
  · unfold test5
    rw [sum_eq_zero fun T hT => by rw [hflux T hT]; simp [hfun], zero_div]
    exact hA
  · refine ⟨fun T hT hb => absurd hb (hgood T hT), ?_⟩
    classical
    refine le_trans (le_of_eq (sum_eq_zero fun T hT => ?_)) ?_
    · exact absurd (mem_filter.1 hT).2 (hgood T (mem_filter.1 hT).1)
    simp only [tolD17]
    rw [hQs] at *; positivity
  · unfold test7
    rw [sum_eq_zero fun T hT => ?_]
    · simp only [tolD17]; rw [hQs] at *; positivity
    · have hT' := (mem_filter.1 hT).1
      have h1 := hKP T hT'
      have h2 : 8 ≤ P.C₀ * (S : ℝ) ^ (2 * P.σ) := by rw [div_le_iff₀ hC] at g2; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (T.width Q))
      rw [max_eq_left, mul_zero]
      simp only [tolD17]; rw [hQs]; linarith
  · -- the added actions
    have hsep : (S : ℝ) ^ (-Csep) ≤ 1 / (4 * q * q) := by
      have h1 : (S : ℝ) ^ (-Csep) ≤ (S : ℝ) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      refine h1.trans ?_
      rw [Real.rpow_neg hSpos.le, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h3 : (S : ℝ) ^ (3 : ℝ) = S ^ 3 := by exact_mod_cast Real.rpow_natCast (S : ℝ) 3
      rw [h3]
      have h4 : (4 : ℝ) * q * q = 9 / 4 * S ^ 2 := by nlinarith
      rw [h4]; nlinarith [sq_nonneg (S : ℝ)]
    have hsep1 : (S : ℝ) ^ (-Csep) ≤ 1 := by
      refine hsep.trans ?_
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
      nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hadd]
    · intro a ha
      obtain ⟨i, x1, x2, rfl, _⟩ := mem_ex ha
      fin_cases i <;> rfl
    · intro a ha
      have h1 := htime a ha
      have h2 := (ex_kind a ha).2
      simp only [faceDepth, h2, ht0]; constructor <;> linarith
    · intro a ha
      obtain ⟨i, x1, x2, rfl, _⟩ := mem_ex ha; rfl
    · rw [hQs]
      simp only [lam, exRec]
      rw [List.pairwise_map]
      refine (Finset.nodup_toList _).imp_of_mem ?_
      rintro ⟨i, x1, x2⟩ ⟨i', y1, y2⟩ hx hy hne
      simp only [mem_toList, sq, mem_product, mem_univ, true_and, mem_Ico] at hx hy
      refine hsep.trans ?_
      have h1 : code q (i, x1, x2) ≠ code q (i', y1, y2) := fun h =>
        hne (code_inj hx.1.1 hx.1.2 hx.2.1 hx.2.2 hy.1.1 hy.1.2 hy.2.1 hy.2.2 h)
      have h2 : (1 : ℤ) ≤ |code q (i, x1, x2) - code q (i', y1, y2)| := Int.one_le_abs (sub_ne_zero.2 h1)
      have h3 : (1 : ℝ) ≤ |(code q (i, x1, x2) : ℝ) - code q (i', y1, y2)| := by exact_mod_cast h2
      simp only [exAct, exTime]
      have h4 : (3 / 2 + (code q (i, x1, x2) : ℝ) / (4 * q * q)) - (3 / 2 + (code q (i', y1, y2) : ℝ) / (4 * q * q)) =
          ((code q (i, x1, x2) : ℝ) - code q (i', y1, y2)) / (4 * q * q) := by ring
      rw [h4, abs_div, abs_of_pos (show (0 : ℝ) < 4 * q * q by positivity)]
      gcongr
    · rw [hclock]; simp
    · intro a ha k _
      rw [hQs]
      refine hsep1.trans ?_
      obtain ⟨b1, b2⟩ := htime a ha
      have hJ := (lastLevel_spec P.B S (by omega) hSBr).1
      have hBr : (512 : ℝ) ≤ P.B := by exact_mod_cast hB
      have htp : tplane Q (lastLevel P.B S) k = 1 / 2 + k * (S / 2 ^ lastLevel P.B S) := by
        unfold tplane; simp only [Q, exBox]; ring
      rw [htp]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [abs_of_nonneg] <;> push_cast <;> linarith
      · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have : 512 ≤ (k : ℝ) * (S / 2 ^ lastLevel P.B S) := by nlinarith
        rw [abs_of_nonpos] <;> linarith
  · -- the count exceeds `2|R|` after the second round
    intro b Φ
    let θ : ℝ := 3 / 2 + (2 * (q * q) - 1 / 2) / (4 * q * q)
    refine Zcirc_eq_zero_of_overfull hsites θ ?_
    have h1 : count Q.sites lam.wlo = S * S := ex_count hS0 h256
    have h2 : (Q.sites.card : ℤ) = S * S := by simp [Box.sites, Q, exBox]
    have h3 : sumDn (lam.acts.filter fun a => decide (a.t ≤ θ)) = 2 * (q * q) := by
      unfold sumDn
      rw [sum_filter_list, ex_sum]
      have key : ∀ x ∈ sq q, (∑ i : Fin 4, if (exAct q (i, x)).t ≤ θ then (exAct q (i, x)).u.dn else 0) = 2 := by
        rintro ⟨x1, x2⟩ hx
        simp only [sq, mem_product, mem_Ico] at hx
        have hle : ∀ i : Fin 4, ((exAct q (i, x1, x2)).t ≤ θ ↔ i.val ≤ 1) := by
          intro i
          have cb := code_bounds (i := i) hx.1.1 hx.1.2 hx.2.1 hx.2.2
          have hqq : (0 : ℤ) < q * q := by positivity
          have hqq' : (0 : ℝ) < 4 * q * q := by positivity
          simp only [exAct, exTime, θ, add_le_add_iff_left]
          rw [div_le_div_iff_of_pos_right hqq']
          constructor
          · intro h
            by_contra hc
            have : (2 : ℤ) ≤ i.val := by omega
            have h5 : (2 : ℤ) * (q * q) ≤ code q (i, x1, x2) := by nlinarith
            have h6 : (2 : ℝ) * (q * q) ≤ code q (i, x1, x2) := by exact_mod_cast h5
            linarith
          · intro h
            have : (i.val : ℤ) + 1 ≤ 2 := by omega
            have h5 : code q (i, x1, x2) ≤ 2 * (q * q) - 1 := by nlinarith
            have h6 : (code q (i, x1, x2) : ℝ) ≤ 2 * (q * q) - 1 := by exact_mod_cast h5
            linarith
        simp only [hle, Fin.sum_univ_four]
        simp [exAct, Unit1.dn, exFrom, exTo, n]
      rw [sum_congr rfl key]
      simp [sq]; ring
    rw [h1, h2, h3]
    have h4 : (4 : ℤ) * q = 3 * S := by exact_mod_cast hq4
    have h5 : (0 : ℤ) < S := by exact_mod_cast hS0
    nlinarith

#print axioms class_without_Q_has_zero_kernel
end FH.Fin
