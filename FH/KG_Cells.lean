/-
FH.KG_Cells: the array of copies of the cut box as a division of the block in time layers (`lay`), the crossings at the interfaces (`EE`, `fE`, `KE`) with the hypotheses of `glue_all`, and the half-actions a crossing leaves
on the copies (`hv1_own`, `hv1_nb`, `hv1_other`). No axioms, no `sorry`.
-/
import FH.KG_Shift
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.KG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG
abbrev Ix := ℕ × ℕ × ℕ
/-- the geometric part of `CellRecOk` -/
structure Geo (m : ℕ) (hm : 0 < m) (r : CellRec) : Prop where
  geo : ∀ i, let e := r.ev i; let Q := cutBox m hm r.y
    e.xhi ∈ Q.sites ∧ e.xlo ∈ Q.sites ∧ faceDepth Q e.fhi e.xhi 0 = 0 ∧ faceDepth Q e.flo e.xlo 0 = 0 ∧
    (if e.hor then e.xhi.2 = e.xlo.2 else e.xhi.1 = e.xlo.1) ∧ ordMove e.a e.b e.a' e.b' = true ∧
    0 < e.len ∧ Q.t0 ≤ e.lo ∧ e.lo + e.len ≤ Q.t1
  disj : ∀ i j, i ≠ j → (r.ev i).lo + (r.ev i).len ≤ (r.ev j).lo ∨ (r.ev j).lo + (r.ev j).len ≤ (r.ev i).lo
theorem geo_of {S : State} {CH a ε : ℝ} {m : ℕ} {hm : 0 < m} {v : V3_D} {r : CellRec} (h : CellRecOk S CH a ε m hm v r) : Geo m hm r :=
  ⟨fun i => by obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h.geo i; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h.disj⟩
theorem step_uniq {m a b : ℕ} {o z : ℤ} (h1 : o + a * m ≤ z) (h2 : z < o + a * m + m) (h3 : o + b * m ≤ z) (h4 : z < o + b * m + m) : a = b := by
  have h : (a : ℤ) = b := by nlinarith [show (a : ℤ) < b + 1 by by_contra h; push_neg at h; nlinarith [Int.natCast_nonneg m], show (b : ℤ) < a + 1 by by_contra h; push_neg at h; nlinarith [Int.natCast_nonneg m]]
  exact_mod_cast h
theorem stepR_uniq {m a b : ℕ} {o z : ℝ} (h1 : o + a * m < z) (h2 : z < o + a * m + m) (h3 : o + b * m < z) (h4 : z < o + b * m + m) : a = b := by
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rcases lt_trichotomy a b with h | h | h
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    nlinarith
  · exact h
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    nlinarith
/-- the copy `i` of the cut box -/
def cb (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (i : Ix) : Box where
  x1 := y.1.1 + i.1 * m
  x2 := y.1.2 + i.2.1 * m
  L1 := m
  L2 := m
  t0 := y.2 + i.2.2 * m
  len := m
  s := m
  ph := ⟨y.1, false, false, false⟩
  hlen := by exact_mod_cast hm
def aI (m : ℕ) (i : Ix) : Site := (i.1 * m, i.2.1 * m)
def jI (m : ℕ) (i : Ix) : ℤ := i.2.2 * m
variable {m : ℕ} {hm : 0 < m}
theorem cb_tr (y : Site × ℝ) (i : Ix) : Tr (aI m i) (jI m i) (cutBox m hm y) (cb m hm y i) :=
  ⟨rfl, rfl, rfl, rfl, by simp [cb, cutBox, jI], rfl⟩
theorem mem_cb {y : Site × ℝ} {i : Ix} {x : Site} : x ∈ (cb m hm y i).sites ↔ (y.1.1 + i.1 * m ≤ x.1 ∧ x.1 < y.1.1 + i.1 * m + m) ∧ y.1.2 + i.2.1 * m ≤ x.2 ∧ x.2 < y.1.2 + i.2.1 * m + m := mem_s
theorem cb_t1 (y : Site × ℝ) (i : Ix) : (cb m hm y i).t1 = y.2 + i.2.2 * m + m := rfl
theorem cb_uniq {y : Site × ℝ} {i i' : Ix} {x : Site} {t : ℝ} (h : x ∈ (cb m hm y i).sites) (h1 : (cb m hm y i).t0 < t ∧ t < (cb m hm y i).t1) (h' : x ∈ (cb m hm y i').sites)
    (h2 : (cb m hm y i').t0 < t ∧ t < (cb m hm y i').t1) : i = i' := by
  rw [mem_cb] at h h'; rw [cb_t1] at h1 h2
  exact Prod.ext (step_uniq h.1.1 h.1.2 h'.1.1 h'.1.2) (Prod.ext (step_uniq h.2.1 h.2.2 h'.2.1 h'.2.2) (stepR_uniq h1.1 h1.2 h2.1 h2.2))
/-- the array -/
def II (n1 n2 n3 : ℕ) : Finset Ix := Finset.range n1 ×ˢ (Finset.range n2 ×ˢ Finset.range n3)
theorem mem_II {n1 n2 n3 : ℕ} {i : Ix} : i ∈ II n1 n2 n3 ↔ i.1 < n1 ∧ i.2.1 < n2 ∧ i.2.2 < n3 := by unfold II; simp
/-- the seam times -/
def SS3 (m : ℕ) (y : Site × ℝ) (n3 : ℕ) : Set ℝ := (fun k : ℕ => y.2 + k * m) '' (Finset.range (n3 + 1) : Set ℕ)
theorem axZ (hm : 0 < m) (o : ℤ) (n : ℕ) : AxZ (Finset.range n) (fun k : ℕ => o + k * m) (fun _ => m) o (n * m) where
  sub := fun i hi => by
    have : (i : ℤ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
    have m0 : (0 : ℤ) < m := by exact_mod_cast hm
    constructor
    · nlinarith [Int.natCast_nonneg i]
    · push_cast; nlinarith
  cov := fun z h1 h2 => by
    have m0 : (0 : ℤ) < m := by exact_mod_cast hm
    have e := Int.emod_add_mul_ediv (z - o) m
    have e1 := Int.emod_nonneg (z - o) m0.ne'
    have e2 := Int.emod_lt_of_pos (z - o) m0
    have q0 : 0 ≤ (z - o) / m := Int.ediv_nonneg (by linarith) m0.le
    have q1 : (z - o) / m < n := by rw [Int.ediv_lt_iff_lt_mul m0]; push_cast at h2; linarith
    refine ⟨((z - o) / m).toNat, Finset.mem_range.2 (by omega), ?_, ?_⟩ <;> rw [Int.toNat_of_nonneg q0] <;> nlinarith
  dis := fun i _ j _ z h1 h2 h3 h4 => step_uniq h1 h2 h3 h4
  sum := by simp
theorem axR (hm : 0 < m) (y : Site × ℝ) (n : ℕ) : AxR (Finset.range n) (fun k : ℕ => y.2 + k * m) (fun _ => (m : ℝ)) y.2 (n * m) (SS3 m y n) where
  sub := fun i hi => by
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) i]
    · nlinarith
  cov := fun z h1 h2 hS => by
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    have q0 : 0 ≤ (z - y.2) / m := div_nonneg (by linarith) m0.le
    have f1 := Nat.floor_le q0
    have f2 := Nat.lt_floor_add_one ((z - y.2) / m)
    rw [le_div_iff₀ m0] at f1; rw [div_lt_iff₀ m0] at f2
    have q1 : ⌊(z - y.2) / m⌋₊ < n := by rw [Nat.floor_lt q0, div_lt_iff₀ m0]; linarith
    refine ⟨_, Finset.mem_range.2 q1, lt_of_le_of_ne (by linarith) fun h => hS ⟨_, by simp only [Finset.coe_range, Set.mem_Iio]; omega, h⟩, by linarith⟩
  dis := fun i _ j _ z h1 h2 h3 h4 => stepR_uniq h1 h2 h3 h4
  sum := by simp
  cnt := (Finset.finite_toSet _).image _
  one := fun _ _ => by exact_mod_cast hm
variable {n1 n2 n3 : ℕ} {h3 : 0 < n3}
theorem lay (h0 : 0 < n1 ∧ 0 < n2) (y : Site × ℝ) : Lay (II n1 n2 n3) (cb m hm y) (blockBox m hm y n1 n2 n3 h3) (SS3 m y n3) (fun i => i.2.2) where
  D := prod_dv (Q := blockBox m hm y n1 n2 n3 h3) (axZ hm y.1.1 n1) (axZ hm y.1.2 n2) (axR hm y n3) fun i _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  prev := fun i hi => by
    obtain ⟨a, b, k⟩ := i
    obtain ⟨h1, h2, h4⟩ := mem_II.1 hi
    cases k with
    | zero => left; simp [cb, blockBox]
    | succ k =>
      right
      refine ⟨⟨k + 1, by simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.lt_succ_of_lt h4, rfl⟩, fun x hx => ⟨(a, b, k), mem_II.2 ⟨h1, h2, Nat.lt_of_succ_lt h4⟩, (mem_cb (hm := hm) (i := (a, b, k))).2 ((mem_cb (hm := hm) (i := (a, b, k + 1))).1 hx), ?_, Nat.lt_succ_self _⟩⟩
      rw [cb_t1]; simp only [cb]; push_cast; ring
  last := fun x hx => by
    obtain ⟨i, hi, hx', ht⟩ := (prod_dv (Q := blockBox m hm y n1 n2 n3 h3) (axZ hm y.1.1 n1) (axZ hm y.1.2 n2) (axR hm y n3) (B := cb m hm y) fun i _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).cov x hx
      (y.2 + m / 2) (by have : (0 : ℝ) < m := by exact_mod_cast hm
                        simp only [blockBox]; linarith)
      (by have : (0 : ℝ) < m := by exact_mod_cast hm
          have : (1 : ℝ) ≤ n3 := by exact_mod_cast h3
          simp only [blockBox, Box.t1]; nlinarith) (by
        rintro ⟨k, -, hk⟩
        have m0 : (0 : ℝ) < m := by exact_mod_cast hm
        have e : (k : ℝ) * m = m / 2 := by simpa using hk
        have : (k : ℝ) * 2 = 1 := by field_simp at e; linarith
        have : k * 2 = 1 := by exact_mod_cast this
        omega)
    obtain ⟨h1, h2, h4⟩ := mem_II.1 (show i ∈ II n1 n2 n3 from hi)
    refine ⟨(i.1, i.2.1, n3 - 1), mem_II.2 ⟨h1, h2, by simp only; omega⟩, (mem_cb (hm := hm) (i := (i.1, i.2.1, n3 - 1))).2 ((mem_cb (hm := hm) (i := i)).1 hx'), ?_⟩
    rw [cb_t1]; simp only [blockBox, Box.t1]
    rw [Nat.cast_sub h3]; push_cast; ring
/-! ## coordinates of the cut events -/
variable {r : CellRec} (G : Geo m hm r)
include G
theorem co (j : Fin r.n) : (if (r.ev j).hor then (r.ev j).xhi.1 = r.y.1.1 + m - 1 ∧ (r.ev j).xlo.1 = r.y.1.1 ∧ (r.ev j).xhi.2 = (r.ev j).xlo.2 else
      (r.ev j).xhi.2 = r.y.1.2 + m - 1 ∧ (r.ev j).xlo.2 = r.y.1.2 ∧ (r.ev j).xhi.1 = (r.ev j).xlo.1) ∧
    ((r.y.1.1 ≤ (r.ev j).xhi.1 ∧ (r.ev j).xhi.1 < r.y.1.1 + m) ∧ r.y.1.2 ≤ (r.ev j).xhi.2 ∧ (r.ev j).xhi.2 < r.y.1.2 + m) ∧
    ((r.y.1.1 ≤ (r.ev j).xlo.1 ∧ (r.ev j).xlo.1 < r.y.1.1 + m) ∧ r.y.1.2 ≤ (r.ev j).xlo.2 ∧ (r.ev j).xlo.2 < r.y.1.2 + m) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := G.geo j
  rw [mem_s] at h1 h2
  refine ⟨?_, h1, h2⟩
  by_cases c : (r.ev j).hor = true
  · rw [if_pos c] at h5 ⊢
    simp only [CutEv.fhi, CutEv.flo, if_pos c, faceDepth, cutBox] at h3 h4
    refine ⟨?_, ?_, h5⟩
    · have : (((r.y.1.1 + m - 1 - (r.ev j).xhi.1 : ℤ)) : ℝ) = 0 := by push_cast; linarith
      have := Int.cast_eq_zero.1 this; omega
    · have : (((r.ev j).xlo.1 - r.y.1.1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      have := Int.cast_eq_zero.1 this; omega
  · rw [if_neg c] at h5 ⊢
    simp only [CutEv.fhi, CutEv.flo, if_neg c, faceDepth, cutBox] at h3 h4
    refine ⟨?_, ?_, h5⟩
    · have : (((r.y.1.2 + m - 1 - (r.ev j).xhi.2 : ℤ)) : ℝ) = 0 := by push_cast; linarith
      have := Int.cast_eq_zero.1 this; omega
    · have : (((r.ev j).xlo.2 - r.y.1.2 : ℤ) : ℝ) = 0 := by push_cast; linarith
      have := Int.cast_eq_zero.1 this; omega
theorem mid_in {j : Fin r.n} {s : ℝ} (h : s ∈ (r.ev j).mid) : r.y.2 < s ∧ s < r.y.2 + m := by
  obtain ⟨-, -, -, -, -, -, h7, h8, h9⟩ := G.geo j
  simp only [cutBox, Box.t1] at h8 h9
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
theorem mid_uniq {j j' : Fin r.n} {s : ℝ} (h : s ∈ (r.ev j).mid) (h' : s ∈ (r.ev j').mid) : j = j' := by
  by_contra hne
  have p := (G.geo j).2.2.2.2.2.2.1; have p' := (G.geo j').2.2.2.2.2.2.1
  rcases G.disj j j' hne with c | c
  · linarith [h.2, h'.1]
  · linarith [h'.2, h.1]
omit G
/-! ## the half-actions and the crossings -/
/-- half-actions of the event `j` on the copy `i`, at the time `s` of the cell -/
def hiA (m : ℕ) (r : CellRec) (i : Ix) (j : Fin r.n) (s : ℝ) : Action := ((r.ev j).actHi s).shiftBy (i.1 * m) (i.2.1 * m) (i.2.2 * m)
def loA (m : ℕ) (r : CellRec) (i : Ix) (j : Fin r.n) (s : ℝ) : Action := ((r.ev j).actLo s).shiftBy (i.1 * m) (i.2.1 * m) (i.2.2 * m)
def outHi (n1 n2 : ℕ) (r : CellRec) (i : Ix) (j : Fin r.n) : Prop := if (r.ev j).hor then i.1 + 1 = n1 else i.2.1 + 1 = n2
def outLo (r : CellRec) (i : Ix) (j : Fin r.n) : Prop := if (r.ev j).hor then i.1 = 0 else i.2.1 = 0
/-- the copy on the other side of the upper face -/
def nx (r : CellRec) (i : Ix) (j : Fin r.n) : Ix := if (r.ev j).hor then (i.1 + 1, i.2) else (i.1, i.2.1 + 1, i.2.2)
def pv (r : CellRec) (i : Ix) (j : Fin r.n) : Ix := if (r.ev j).hor then (i.1 - 1, i.2) else (i.1, i.2.1 - 1, i.2.2)
theorem nx_t (i : Ix) (j : Fin r.n) : (nx r i j).2.2 = i.2.2 := by unfold nx; split_ifs <;> rfl
theorem pv_t (i : Ix) (j : Fin r.n) : (pv r i j).2.2 = i.2.2 := by unfold pv; split_ifs <;> rfl
theorem nx_pv {i : Ix} {j : Fin r.n} (h : ¬ outLo r i j) : nx r (pv r i j) j = i := by
  unfold outLo at h; unfold nx pv
  split_ifs at h ⊢ with c
  · exact Prod.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)) rfl
  · exact Prod.ext rfl (Prod.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)) rfl)
theorem nx_out {i : Ix} {j : Fin r.n} : ¬ outLo r (nx r i j) j := by unfold outLo nx; split_ifs <;> simp
theorem pv_nx (i : Ix) (j : Fin r.n) : pv r (nx r i j) j = i := by unfold nx pv; split_ifs <;> simp
abbrev Kx (r : CellRec) := Ix × Fin r.n
open Classical in
def EE (r : CellRec) (n1 n2 n3 : ℕ) : Finset (Kx r) := (II n1 n2 n3 ×ˢ Finset.univ).filter fun e => ¬ outHi n1 n2 r e.1 e.2
theorem mem_EE {e : Kx r} : e ∈ EE r n1 n2 n3 ↔ e.1 ∈ II n1 n2 n3 ∧ ¬ outHi n1 n2 r e.1 e.2 := by classical unfold EE; simp
theorem nx_mem {e : Kx r} (h : e ∈ EE r n1 n2 n3) : nx r e.1 e.2 ∈ II n1 n2 n3 := by
  obtain ⟨h1, h2⟩ := mem_EE.1 h
  obtain ⟨a1, a2, a3⟩ := mem_II.1 h1
  unfold outHi at h2; unfold nx
  split_ifs at h2 ⊢ with c <;> exact mem_II.2 ⟨by dsimp only; omega, by dsimp only; omega, a3⟩
theorem pv_mem {i : Ix} {j : Fin r.n} (hi : i ∈ II n1 n2 n3) (h : ¬ outLo r i j) : (pv r i j, j) ∈ EE r n1 n2 n3 := by
  obtain ⟨a1, a2, a3⟩ := mem_II.1 hi
  refine mem_EE.2 ⟨?_, ?_⟩ <;> unfold outLo at h <;> unfold pv <;> try unfold outHi
  · split_ifs at h ⊢ with c <;> exact mem_II.2 ⟨by dsimp only; omega, by dsimp only; omega, a3⟩
  · dsimp only
    split_ifs at h ⊢ with c <;> dsimp only <;> omega
/-- label of the crossing -/
def fE (m : ℕ) (r : CellRec) (e : Kx r) : FreeEvent :=
  .move ((r.ev e.2).xhi.1 + e.1.1 * m, (r.ev e.2).xhi.2 + e.1.2.1 * m) (r.ev e.2).hor (r.ev e.2).a (r.ev e.2).b (r.ev e.2).a' (r.ev e.2).b'
/-- time window of the crossing -/
def KE (m : ℕ) (r : CellRec) (e : Kx r) : Set ℝ := {t | t - e.1.2.2 * m ∈ (r.ev e.2).mid}
theorem KE_meas (e : Kx r) : MeasurableSet (KE m r e) := (measurable_id.sub_const _) measurableSet_Icc
theorem KE_vol (G : Geo m hm r) (e : Kx r) : volume (KE m r e) = ENNReal.ofReal ((r.ev e.2).len / 2) := by
  have : KE m r e = Set.Icc ((r.ev e.2).lo + (r.ev e.2).len / 4 + e.1.2.2 * m) ((r.ev e.2).lo + 3 * (r.ev e.2).len / 4 + e.1.2.2 * m) := by
    ext t; unfold KE CutEv.mid; simp only [Set.mem_setOf_eq, Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this, Real.volume_Icc]; congr 1; ring
include G
theorem own_mem (i : Ix) (j : Fin r.n) : ((r.ev j).xhi.1 + i.1 * m, (r.ev j).xhi.2 + i.2.1 * m) ∈ (cb m hm r.y i).sites := by
  obtain ⟨-, h1, -⟩ := co G j
  rw [mem_cb]; dsimp only; omega
theorem lo_mem (i : Ix) (j : Fin r.n) : ((r.ev j).xlo.1 + i.1 * m, (r.ev j).xlo.2 + i.2.1 * m) ∈ (cb m hm r.y i).sites := by
  obtain ⟨-, -, h1⟩ := co G j
  rw [mem_cb]; dsimp only; omega
theorem nbr_eq (i : Ix) (j : Fin r.n) : nbr ((r.ev j).xhi.1 + i.1 * m, (r.ev j).xhi.2 + i.2.1 * m) (r.ev j).hor = ((r.ev j).xlo.1 + (nx r i j).1 * m, (r.ev j).xlo.2 + (nx r i j).2.1 * m) := by
  obtain ⟨h, -, -⟩ := co G j
  unfold nbr nx
  by_cases c : (r.ev j).hor = true
  · rw [if_pos c] at h; simp only [c, if_true]; refine Prod.ext ?_ ?_
    · dsimp only; push_cast; rw [h.1, h.2.1]; ring
    · dsimp only; rw [h.2.2]
  · rw [if_neg c] at h; simp only [c, if_false, Bool.false_eq_true]; refine Prod.ext ?_ ?_
    · dsimp only; rw [h.2.2]
    · dsimp only; push_cast; rw [h.1, h.2.1]; ring
theorem KE_t {e : Kx r} {t : ℝ} (h : t ∈ KE m r e) : (cb m hm r.y e.1).t0 < t ∧ t < (cb m hm r.y e.1).t1 := by
  have := mid_in G h
  rw [cb_t1]; simp only [cb]; constructor <;> linarith [this.1, this.2]
theorem nx_ne (i : Ix) (j : Fin r.n) : nx r i j ≠ i := by unfold nx; split_ifs <;> simp [Prod.ext_iff]
theorem KE_cr {I : Finset Ix} {e : Kx r} {t : ℝ} (h : t ∈ KE m r e) : Cr I (cb m hm r.y) t (fE m r e) := by
  intro i _ hin
  have h1 := hin.1 ⟨_, (r.ev e.2).a, (r.ev e.2).a'⟩ (by unfold fE; simp only [FreeEvent.units]; exact List.mem_cons_self)
  have h2 := hin.1 ⟨_, (r.ev e.2).b, (r.ev e.2).b'⟩ (by unfold fE; simp only [FreeEvent.units]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  dsimp only at h1 h2
  rw [nbr_eq G] at h2
  have t1 := KE_t G h
  have t2 : (cb m hm r.y (nx r e.1 e.2)).t0 < t ∧ t < (cb m hm r.y (nx r e.1 e.2)).t1 := by
    rw [cb_t1] at t1 ⊢; simp only [cb, nx_t] at t1 ⊢; exact t1
  have e1 := cb_uniq h1 hin.2 (own_mem G _ _) t1
  have e2 := cb_uniq h2 hin.2 (lo_mem G _ _) t2
  exact nx_ne G _ _ (e2.symm.trans e1)
theorem fE_ok (e : Kx r) {n1 n2 n3 : ℕ} {h3 : 0 < n3} (h0 : 0 < n1 ∧ 0 < n2) (h : e ∈ EE r n1 n2 n3) : (fE m r e).ok (blockBox m hm r.y n1 n2 n3 h3).sites := by
  have D := (lay (hm := hm) (n3 := n3) (h3 := h3) h0 r.y).D
  refine ⟨(D.sub _ (mem_EE.1 h).1).1 (own_mem G _ _), ?_, (G.geo e.2).2.2.2.2.2.1⟩
  rw [nbr_eq G]; exact (D.sub _ (nx_mem h)).1 (lo_mem G _ _)
theorem KE_out {e : Kx r} {t : ℝ} (h : t ∈ KE m r e) (n3 : ℕ) : t ∉ SS3 m r.y n3 := by
  rintro ⟨k, -, rfl⟩
  have := KE_t G h
  rw [cb_t1] at this; simp only [cb] at this
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have a1 : (e.1.2.2 : ℝ) < k := by by_contra h; push_neg at h; nlinarith [this.1]
  have a2 : (k : ℝ) < e.1.2.2 + 1 := by by_contra h; push_neg at h; nlinarith [this.2]
  have a1 : e.1.2.2 < k := by exact_mod_cast a1
  have a2 : k < e.1.2.2 + 1 := by exact_mod_cast a2
  omega
theorem KE_dj {e e' : Kx r} {t : ℝ} (hf : fE m r e = fE m r e') (h : t ∈ KE m r e) (h' : t ∈ KE m r e') : e = e' := by
  have hx : ((r.ev e.2).xhi.1 + (e.1.1 : ℤ) * m, (r.ev e.2).xhi.2 + (e.1.2.1 : ℤ) * m) = ((r.ev e'.2).xhi.1 + (e'.1.1 : ℤ) * m, (r.ev e'.2).xhi.2 + (e'.1.2.1 : ℤ) * m) := by
    unfold fE at hf; exact (FreeEvent.move.inj hf).1
  have e1 : e.1 = e'.1 := cb_uniq (own_mem G e.1 e.2) (KE_t G h) (hx ▸ own_mem G e'.1 e'.2) (KE_t G h')
  have : t - e.1.2.2 * m ∈ (r.ev e'.2).mid := by rw [e1]; exact h'
  exact Prod.ext e1 (mid_uniq G h this)
/-! ## the half-actions of a crossing -/
theorem hv1_own {e : Kx r} {t : ℝ} (h : t ∈ KE m r e) : hv1 (cb m hm r.y e.1) (t, fE m r e) = [hiA m r e.1 e.2 (t - e.1.2.2 * m)] := by
  have h1 := KE_t G h
  have h2 := own_mem G e.1 e.2
  have h4 : nbr ((r.ev e.2).xhi.1 + (e.1.1 : ℤ) * m, (r.ev e.2).xhi.2 + (e.1.2.1 : ℤ) * m) (r.ev e.2).hor ∉ (cb m hm r.y e.1).sites := by
    rw [nbr_eq G]; intro h5
    refine nx_ne G e.1 e.2 (cb_uniq (t := t) (lo_mem G _ _) ?_ h5 h1)
    rw [cb_t1] at h1 ⊢; simp only [cb, nx_t] at h1 ⊢; exact h1
  unfold hv1 fE; dsimp only
  rw [if_pos h1, if_pos ⟨h2, h4⟩]
  unfold hiA CutEv.actHi CutEv.fhi Action.shiftBy; dsimp only
  rw [sub_add_cancel]
theorem hv1_nb {e : Kx r} {t : ℝ} (h : t ∈ KE m r e) : hv1 (cb m hm r.y (nx r e.1 e.2)) (t, fE m r e) = [loA m r (nx r e.1 e.2) e.2 (t - e.1.2.2 * m)] := by
  have h1 := KE_t G h
  have h1' : (cb m hm r.y (nx r e.1 e.2)).t0 < t ∧ t < (cb m hm r.y (nx r e.1 e.2)).t1 := by
    rw [cb_t1] at h1 ⊢; simp only [cb, nx_t] at h1 ⊢; exact h1
  have h2 : ((r.ev e.2).xhi.1 + (e.1.1 : ℤ) * m, (r.ev e.2).xhi.2 + (e.1.2.1 : ℤ) * m) ∉ (cb m hm r.y (nx r e.1 e.2)).sites := fun h5 =>
    nx_ne G e.1 e.2 (cb_uniq (t := t) h5 h1' (own_mem G _ _) h1)
  have h4 := lo_mem G (nx r e.1 e.2) e.2
  unfold hv1 fE; dsimp only
  rw [nbr_eq G, if_pos h1', if_neg fun h => h2 h.1, if_pos ⟨h2, h4⟩]
  unfold loA CutEv.actLo CutEv.flo Action.shiftBy; dsimp only
  rw [nx_t, sub_add_cancel]
theorem hv1_other {e : Kx r} {t : ℝ} (h : t ∈ KE m r e) {i : Ix} (h1 : i ≠ e.1) (h2 : i ≠ nx r e.1 e.2) : hv1 (cb m hm r.y i) (t, fE m r e) = [] := by
  have t1 := KE_t G h
  have t2 : (cb m hm r.y (nx r e.1 e.2)).t0 < t ∧ t < (cb m hm r.y (nx r e.1 e.2)).t1 := by
    rw [cb_t1] at t1 ⊢; simp only [cb, nx_t] at t1 ⊢; exact t1
  unfold hv1 fE; dsimp only
  split_ifs with c1 c2 c3
  · exact absurd (cb_uniq c2.1 c1 (own_mem G _ _) t1) h1
  · rw [nbr_eq G] at c3; exact absurd (cb_uniq c3.2 c1 (lo_mem G _ _) t2) h2
  · rfl
  · rfl
end FH.KG
#print axioms FH.KG.lay
#print axioms FH.KG.hv1_nb
