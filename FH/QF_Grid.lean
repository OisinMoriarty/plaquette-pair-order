/-
FH.QF_Grid: **the common mesh** (Lemma D.13.1): elementary planes `P k 0 < P k 1 < ... < P k (M R)` in the three directions, the mesh planes being those with index in `Rℕ`. A family of boxes of mesh cells that covers every mesh cell once
is a division of the box in the sense of `Lay` (`lay_of`), so `glue_w` applies. No axioms, no `sorry`.
-/
import FH.QF_Rect
import FH.QF_Bal
import FH.QF_Join
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG
/-- elementary planes; `M` mesh cells per side, `R` elementary intervals per mesh cell -/
structure Gd where
  M : ℕ
  R : ℕ
  X : Fin 2 → ℕ → ℤ
  T : ℕ → ℝ
namespace Gd
variable (G : Gd)
def N : ℕ := G.M * G.R
/-- all planes as real numbers -/
def P : Fin 3 → ℕ → ℝ := ![fun k => G.X 0 k, fun k => G.X 1 k, G.T]
/-- the grid has the box `Q`; the elementary widths are at least `ℓ ≥ 16` -/
structure Ok (Q : Box) (ℓ : ℝ) : Prop where
  M0 : 0 < G.M
  R0 : 0 < G.R
  l16 : 16 ≤ ℓ
  gr : ∀ k, Gr (G.P k) G.N ℓ
  x0 : G.X 0 0 = Q.x1
  x1 : G.X 0 G.N = Q.x1 + Q.L1
  y0 : G.X 1 0 = Q.x2
  y1 : G.X 1 G.N = Q.x2 + Q.L2
  t0 : G.T 0 = Q.t0
  t1 : G.T G.N = Q.t1
/-- the box of mesh cells `[lo, hi)` -/
def bx (ph : Phase) (s : ℝ) (lo hi : N3) : Box where
  x1 := G.X 0 (lo 0 * G.R)
  x2 := G.X 1 (lo 1 * G.R)
  L1 := (G.X 0 (hi 0 * G.R) - G.X 0 (lo 0 * G.R)).toNat
  L2 := (G.X 1 (hi 1 * G.R) - G.X 1 (lo 1 * G.R)).toNat
  t0 := G.T (lo 2 * G.R)
  len := if 0 < G.T (hi 2 * G.R) - G.T (lo 2 * G.R) then G.T (hi 2 * G.R) - G.T (lo 2 * G.R) else 1
  s := s
  ph := ph
  hlen := by split_ifs with h; exacts [h, one_pos]
end Gd
/-- point of space-time -/
def pt3 (x : Site) (t : ℝ) : Fin 3 → ℝ := ![x.1, x.2, t]
/-- boxes of cells, each mesh cell in exactly one -/
structure Fam {ι : Type} (I : Finset ι) (M : ℕ) (lo hi : ι → N3) : Prop where
  lt : ∀ i ∈ I, ∀ k, lo i k < hi i k ∧ hi i k ≤ M
  un : ∀ c ∈ cel M, ∃! i, i ∈ I ∧ ∀ k, lo i k ≤ c k ∧ c k < hi i k
section
variable {G : Gd} {Q : Box} {ℓ : ℝ} {ph : Phase} {s : ℝ} {lo hi c : N3}
theorem mulR (hG : G.Ok Q ℓ) {a : ℕ} (h : a ≤ G.M) : a * G.R ≤ G.N := Nat.mul_le_mul_right _ h
theorem Gd.Ok.lt (hG : G.Ok Q ℓ) (k : Fin 3) {a b : ℕ} (hab : a < b) (hb : b ≤ G.M) : G.P k (a * G.R) < G.P k (b * G.R) :=
  (hG.gr k).lt (Nat.mul_lt_mul_of_pos_right hab hG.R0) (mulR hG hb)
theorem Gd.Ok.le (hG : G.Ok Q ℓ) (k : Fin 3) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ G.M) : G.P k (a * G.R) ≤ G.P k (b * G.R) :=
  (hG.gr k).mono (Nat.mul_le_mul_right _ hab) (mulR hG hb)
theorem loc (hG : G.Ok Q ℓ) (k : Fin 3) {y : ℝ} {a c : ℕ} (hc : c < G.M) (ha : a ≤ G.M) (h1 : G.P k (c * G.R) ≤ y) (h2 : y < G.P k ((c + 1) * G.R)) : (G.P k (a * G.R) ≤ y ↔ a ≤ c) ∧ (y < G.P k (a * G.R) ↔ c < a) := by
  have p : a ≤ c → G.P k (a * G.R) ≤ y := fun h => (hG.le k h hc.le).trans h1
  have q : c < a → y < G.P k (a * G.R) := fun h => h2.trans_le (hG.le k h ha)
  exact ⟨⟨fun h => by by_contra h'; exact absurd h (not_le.2 (q (not_le.1 h'))), p⟩, ⟨fun h => by by_contra h'; exact absurd h (not_lt.2 (p (not_lt.1 h'))), q⟩⟩
theorem bx_x (hG : G.Ok Q ℓ) (hl : ∀ k, lo k < hi k ∧ hi k ≤ G.M) : ((G.bx ph s lo hi).x1 + (G.bx ph s lo hi).L1 = G.X 0 (hi 0 * G.R)) ∧ ((G.bx ph s lo hi).x2 + (G.bx ph s lo hi).L2 = G.X 1 (hi 1 * G.R)) ∧ (G.bx ph s lo hi).len = G.T (hi 2 * G.R) - G.T (lo 2 * G.R) ∧ (G.bx ph s lo hi).t1 = G.T (hi 2 * G.R) := by
  have a := hG.lt 0 (hl 0).1 (hl 0).2; have b := hG.lt 1 (hl 1).1 (hl 1).2; have c := hG.lt 2 (hl 2).1 (hl 2).2
  have a : G.X 0 (lo 0 * G.R) < G.X 0 (hi 0 * G.R) := (Int.cast_lt (R := ℝ)).1 a
  have b : G.X 1 (lo 1 * G.R) < G.X 1 (hi 1 * G.R) := (Int.cast_lt (R := ℝ)).1 b
  have c : G.T (lo 2 * G.R) < G.T (hi 2 * G.R) := c
  have e : (G.bx ph s lo hi).len = G.T (hi 2 * G.R) - G.T (lo 2 * G.R) := if_pos (by linarith)
  refine ⟨?_, ?_, e, ?_⟩
  · show G.X 0 (lo 0 * G.R) + ((G.X 0 (hi 0 * G.R) - G.X 0 (lo 0 * G.R)).toNat : ℤ) = _; omega
  · show G.X 1 (lo 1 * G.R) + ((G.X 1 (hi 1 * G.R) - G.X 1 (lo 1 * G.R)).toNat : ℤ) = _; omega
  · unfold Box.t1; rw [e]; show G.T (lo 2 * G.R) + _ = _; ring
theorem mem_bx (hG : G.Ok Q ℓ) (hl : ∀ k, lo k < hi k ∧ hi k ≤ G.M) {x : Site} : x ∈ (G.bx ph s lo hi).sites ↔ (G.X 0 (lo 0 * G.R) ≤ x.1 ∧ x.1 < G.X 0 (hi 0 * G.R)) ∧ G.X 1 (lo 1 * G.R) ≤ x.2 ∧ x.2 < G.X 1 (hi 1 * G.R) := by
  obtain ⟨a, b, -⟩ := bx_x (ph := ph) (s := s) hG hl
  unfold Box.sites; rw [a, b, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]; rfl
theorem mem_QQ (hG : G.Ok Q ℓ) {x : Site} : x ∈ Q.sites ↔ (G.X 0 0 ≤ x.1 ∧ x.1 < G.X 0 G.N) ∧ G.X 1 0 ≤ x.2 ∧ x.2 < G.X 1 G.N := by
  rw [hG.x0, hG.x1, hG.y0, hG.y1]; unfold Box.sites; rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
/-- mesh index of a coordinate -/
theorem cell1 (hG : G.Ok Q ℓ) (k : Fin 3) {y : ℝ} (h0 : G.P k 0 ≤ y) (h1 : y < G.P k G.N) : ∃ a < G.M, G.P k (a * G.R) ≤ y ∧ y < G.P k ((a + 1) * G.R) := by
  have g : Gr (fun a => G.P k (a * G.R)) G.M ℓ := ⟨(hG.gr k).pos, fun a ha => by
    have := (hG.gr k).dist (show a * G.R ≤ (a + 1) * G.R from Nat.mul_le_mul_right _ (Nat.le_succ _)) (mulR hG ha)
    have r : (1:ℝ) ≤ ((a + 1) * G.R - a * G.R : ℕ) := by rw [Nat.succ_mul, Nat.add_sub_cancel_left]; exact_mod_cast hG.R0
    have := (hG.gr k).pos; nlinarith⟩
  exact g.find (by simpa using h0) h1
/-- mesh cell of a point -/
def InC (G : Gd) (c : N3) (z : Fin 3 → ℝ) : Prop := ∀ k, c k < G.M ∧ G.P k (c k * G.R) ≤ z k ∧ z k < G.P k ((c k + 1) * G.R)
theorem cell3 (hG : G.Ok Q ℓ) {x : Site} (hx : x ∈ Q.sites) {t : ℝ} (h0 : Q.t0 ≤ t) (h1 : t < Q.t1) : ∃ c, InC G c (pt3 x t) := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := (mem_QQ hG).1 hx
  have key : ∀ k : Fin 3, ∃ a, a < G.M ∧ G.P k (a * G.R) ≤ pt3 x t k ∧ pt3 x t k < G.P k ((a + 1) * G.R) := fun k => by
    refine cell1 hG k ?_ ?_ <;> fin_cases k
    · exact Int.cast_le.2 a0
    · exact Int.cast_le.2 b0
    · show G.T 0 ≤ t; rw [hG.t0]; exact h0
    · exact Int.cast_lt.2 a1
    · exact Int.cast_lt.2 b1
    · show t < G.T G.N; rw [hG.t1]; exact h1
  choose c hc using key; exact ⟨c, hc⟩
/-- **being in a box of cells depends on the cell only** -/
theorem in_bx (hG : G.Ok Q ℓ) (hl : ∀ k, lo k < hi k ∧ hi k ≤ G.M) {x : Site} {t : ℝ} (hc : InC G c (pt3 x t)) :
    (x ∈ (G.bx ph s lo hi).sites ↔ (lo 0 ≤ c 0 ∧ c 0 < hi 0) ∧ lo 1 ≤ c 1 ∧ c 1 < hi 1) ∧ ((G.bx ph s lo hi).t0 ≤ t ↔ lo 2 ≤ c 2) ∧ (t < (G.bx ph s lo hi).t1 ↔ c 2 < hi 2) := by
  have l : ∀ k, (G.P k (lo k * G.R) ≤ pt3 x t k ↔ lo k ≤ c k) ∧ (pt3 x t k < G.P k (hi k * G.R) ↔ c k < hi k) := fun k =>
    ⟨(loc hG k (hc k).1 ((hl k).1.le.trans (hl k).2) (hc k).2.1 (hc k).2.2).1, (loc hG k (hc k).1 (hl k).2 (hc k).2.1 (hc k).2.2).2⟩
  refine ⟨?_, (l 2).1, ?_⟩
  · rw [mem_bx hG hl, ← (l 0).1, ← (l 0).2, ← (l 1).1, ← (l 1).2]
    show _ ↔ (((G.X 0 (lo 0 * G.R) : ℤ) : ℝ) ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < ((G.X 0 (hi 0 * G.R) : ℤ) : ℝ)) ∧ ((G.X 1 (lo 1 * G.R) : ℤ) : ℝ) ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) < ((G.X 1 (hi 1 * G.R) : ℤ) : ℝ)
    simp only [Int.cast_le, Int.cast_lt]
  · rw [(bx_x (ph := ph) (s := s) hG hl).2.2.2]; exact (l 2).2
/-- mesh time planes strictly inside -/
def Sm3 (G : Gd) : Set ℝ := (fun a : ℕ => G.T (a * G.R)) '' {a | 0 < a ∧ a < G.M}
theorem Sm3_f : (Sm3 G).Finite := ((Set.finite_lt_nat G.M).subset fun a h => h.2).image _
theorem bx_vol (hG : G.Ok Q ℓ) (hl : ∀ k, lo k < hi k ∧ hi k ≤ G.M) : (G.bx ph s lo hi).vol = ∑ c ∈ Fintype.piFinset fun k => Finset.Ico (lo k) (hi k), ∏ k, (G.P k ((c k + 1) * G.R) - G.P k (c k * G.R)) := by
  rw [← Finset.prod_univ_sum (fun k => Finset.Ico (lo k) (hi k)) fun k a => G.P k ((a + 1) * G.R) - G.P k (a * G.R)]
  have tl : ∀ k, ∑ a ∈ Finset.Ico (lo k) (hi k), (G.P k ((a + 1) * G.R) - G.P k (a * G.R)) = G.P k (hi k * G.R) - G.P k (lo k * G.R) := fun k =>
    Finset.sum_Ico_sub (fun a => G.P k (a * G.R)) (hl k).1.le
  obtain ⟨a, b, e, -⟩ := bx_x (ph := ph) (s := s) hG hl
  simp only [tl]; rw [Fin.prod_univ_three]; unfold Box.vol; rw [e]
  have a' : ((G.bx ph s lo hi).L1 : ℝ) = G.P 0 (hi 0 * G.R) - G.P 0 (lo 0 * G.R) := by
    have : ((G.bx ph s lo hi).L1 : ℤ) = G.X 0 (hi 0 * G.R) - G.X 0 (lo 0 * G.R) := by rw [← a]; show _ = G.X 0 (lo 0 * G.R) + _ - _; ring
    have := congrArg (Int.cast : ℤ → ℝ) this; push_cast at this; exact this
  have b' : ((G.bx ph s lo hi).L2 : ℝ) = G.P 1 (hi 1 * G.R) - G.P 1 (lo 1 * G.R) := by
    have : ((G.bx ph s lo hi).L2 : ℤ) = G.X 1 (hi 1 * G.R) - G.X 1 (lo 1 * G.R) := by rw [← b]; show _ = G.X 1 (lo 1 * G.R) + _ - _; ring
    have := congrArg (Int.cast : ℤ → ℝ) this; push_cast at this; exact this
  rw [a', b']; rfl
end
section
variable {ι : Type} {I : Finset ι} {G : Gd} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {lo hi : ι → N3}
/-- **the boxes of cells divide the box** -/
theorem lay_of (hG : G.Ok Q ℓ) (hF : Fam I G.M lo hi) : Lay I (fun i => G.bx ph (sd i) (lo i) (hi i)) Q (Sm3 G) (fun i => lo i 2) := by
  classical
  have ti : ∀ i ∈ I, Q.t0 ≤ (G.bx ph (sd i) (lo i) (hi i)).t0 ∧ (G.bx ph (sd i) (lo i) (hi i)).t1 ≤ Q.t1 := fun i hi' => by
    have h := hF.lt i hi'
    rw [(bx_x hG h).2.2.2, ← hG.t0, ← hG.t1]
    have a := hG.le 2 (Nat.zero_le (lo i 2)) ((h 2).1.le.trans (h 2).2); have b := (hG.gr 2).mono (mulR hG (h 2).2) le_rfl
    rw [zero_mul] at a; exact ⟨a, b⟩
  have si : ∀ i ∈ I, (G.bx ph (sd i) (lo i) (hi i)).sites ⊆ Q.sites := fun i hi' x hx => by
    have h := hF.lt i hi'
    obtain ⟨⟨a, b⟩, c, d⟩ := (mem_bx hG h).1 hx
    have r : ∀ k : Fin 3, G.P k 0 ≤ G.P k (lo i k * G.R) ∧ G.P k (hi i k * G.R) ≤ G.P k G.N := fun k =>
      ⟨(hG.gr k).mono (Nat.zero_le _) (mulR hG ((h k).1.le.trans (h k).2)), (hG.gr k).mono (mulR hG (h k).2) le_rfl⟩
    have r0 : G.X 0 0 ≤ G.X 0 (lo i 0 * G.R) ∧ G.X 0 (hi i 0 * G.R) ≤ G.X 0 G.N := ⟨(Int.cast_le (R := ℝ)).1 (r 0).1, (Int.cast_le (R := ℝ)).1 (r 0).2⟩
    have r1 : G.X 1 0 ≤ G.X 1 (lo i 1 * G.R) ∧ G.X 1 (hi i 1 * G.R) ≤ G.X 1 G.N := ⟨(Int.cast_le (R := ℝ)).1 (r 1).1, (Int.cast_le (R := ℝ)).1 (r 1).2⟩
    exact (mem_QQ hG).2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have mc : ∀ {c : N3} {z}, InC G c z → c ∈ cel G.M := fun h => mem_cel.2 fun k => (h k).1
  refine ⟨⟨fun i hi' => ⟨si i hi', ti i hi'⟩, ?_, ?_, ?_, Sm3_f⟩, ?_, ?_⟩
  · intro x hx t h0 h1 hS
    obtain ⟨c, hc⟩ := cell3 hG hx h0.le h1
    obtain ⟨i, ⟨hiI, h⟩, -⟩ := hF.un c (mc hc)
    obtain ⟨a, b, e⟩ := in_bx (ph := ph) (s := sd i) hG (hF.lt i hiI) hc
    refine ⟨i, hiI, a.2 ⟨h 0, h 1⟩, lt_of_le_of_ne (b.2 (h 2).1) fun heq => ?_, e.2 (h 2).2⟩
    rcases Nat.eq_zero_or_pos (lo i 2) with hz | hp
    · have : (G.bx ph (sd i) (lo i) (hi i)).t0 = G.T (lo i 2 * G.R) := rfl
      rw [this, hz, zero_mul, hG.t0] at heq; exact h0.ne heq
    · exact hS ⟨lo i 2, ⟨hp, (hF.lt i hiI 2).1.trans_le (hF.lt i hiI 2).2⟩, heq⟩
  · intro i hi' j hj x t hx ht hx' ht'
    have q := si i hi' hx; have w := ti i hi'
    obtain ⟨c, hc⟩ := cell3 hG q (w.1.trans ht.1.le) (ht.2.trans_le w.2)
    have a := in_bx (ph := ph) (s := sd i) hG (hF.lt i hi') hc; have b := in_bx (ph := ph) (s := sd j) hG (hF.lt j hj) hc
    have g : ∀ {l h : N3}, ((l 0 ≤ c 0 ∧ c 0 < h 0) ∧ l 1 ≤ c 1 ∧ c 1 < h 1) → l 2 ≤ c 2 → c 2 < h 2 → ∀ k, l k ≤ c k ∧ c k < h k := fun h1 h2 h3 k => by fin_cases k; exacts [h1.1, h1.2, ⟨h2, h3⟩]
    exact (hF.un c (mc hc)).unique ⟨hi', g (a.1.1 hx) (a.2.1.1 ht.1.le) (a.2.2.1 ht.2)⟩ ⟨hj, g (b.1.1 hx') (b.2.1.1 ht'.1.le) (b.2.2.1 ht'.2)⟩
  · have e : Q.vol = (G.bx ph 1 (fun _ => 0) fun _ => G.M).vol := by
      obtain ⟨a, b, e, -⟩ := bx_x (ph := ph) (s := 1) (lo := fun _ => 0) (hi := fun _ => G.M) hG fun k => ⟨hG.M0, le_rfl⟩
      unfold Box.vol; rw [e]
      have h1 : (G.bx ph 1 (fun _ => 0) fun _ => G.M).x1 = Q.x1 := by rw [← hG.x0]; show G.X 0 (0 * G.R) = _; rw [zero_mul]
      have h2 : (G.bx ph 1 (fun _ => 0) fun _ => G.M).x2 = Q.x2 := by rw [← hG.y0]; show G.X 1 (0 * G.R) = _; rw [zero_mul]
      rw [h1] at a; rw [h2] at b
      have a2 : G.X 0 (G.M * G.R) = Q.x1 + Q.L1 := hG.x1
      have b2 : G.X 1 (G.M * G.R) = Q.x2 + Q.L2 := hG.y1
      have t2 : G.T (G.M * G.R) = Q.t1 := hG.t1
      rw [a2] at a; rw [b2] at b; rw [t2, zero_mul, hG.t0]
      have a3 : (G.bx ph 1 (fun _ => 0) fun _ => G.M).L1 = Q.L1 := by omega
      have b3 : (G.bx ph 1 (fun _ => 0) fun _ => G.M).L2 = Q.L2 := by omega
      rw [a3, b3]; unfold Box.t1; ring
    rw [e, bx_vol hG fun k => ⟨hG.M0, le_rfl⟩, Finset.sum_congr rfl fun i hi' => bx_vol hG (hF.lt i hi'), ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext c; simp only [Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi', h⟩ k; exact ⟨Nat.zero_le _, (h k).2.trans_le (hF.lt i hi' k).2⟩
      · intro h; obtain ⟨i, ⟨a, b⟩, -⟩ := hF.un c (mem_cel.2 fun k => (h k).2); exact ⟨i, a, b⟩
    · intro i hi' j hj hne
      refine Finset.disjoint_left.2 fun c h h' => hne ?_
      simp only [Fintype.mem_piFinset, Finset.mem_Ico] at h h'
      exact (hF.un c (mem_cel.2 fun k => (h k).2.trans_le (hF.lt i hi' k).2)).unique ⟨hi', h⟩ ⟨hj, h'⟩
  · intro i hi'
    have hl := hF.lt i hi'
    rcases Nat.eq_zero_or_pos (lo i 2) with hz | hp
    · left; show G.T (lo i 2 * G.R) = _; rw [hz, zero_mul, hG.t0]
    · refine Or.inr ⟨⟨lo i 2, ⟨hp, (hl 2).1.trans_le (hl 2).2⟩, rfl⟩, fun x hx => ?_⟩
      -- a time in the layer below
      have h1 := hG.lt 2 (show lo i 2 - 1 < lo i 2 by omega) ((hl 2).1.le.trans (hl 2).2)
      have xc : InC G (Function.update (Classical.choose (cell3 hG (si i hi' hx) le_rfl (by unfold Box.t1; linarith [Q.hlen]))) 2 (lo i 2 - 1)) (pt3 x (G.T ((lo i 2 - 1) * G.R))) := fun k => by
        have h := Classical.choose_spec (cell3 hG (si i hi' hx) le_rfl (by unfold Box.t1; linarith [Q.hlen]))
        fin_cases k
        · exact h 0
        · exact h 1
        · refine ⟨by have := hl 2; simp; omega, ?_, ?_⟩
          · simp [pt3, Gd.P]
          · have : lo i 2 - 1 + 1 = lo i 2 := by omega
            simp only [Fin.reduceFinMk, Function.update_self]; rw [this]; exact h1
      set c := Function.update (Classical.choose (cell3 hG (si i hi' hx) le_rfl (by unfold Box.t1; linarith [Q.hlen]))) 2 (lo i 2 - 1) with hcd
      have c2 : c 2 = lo i 2 - 1 := by rw [hcd, Function.update_self]
      obtain ⟨j, ⟨hj, h⟩, -⟩ := hF.un c (mc xc)
      have b := in_bx (ph := ph) (s := sd j) hG (hF.lt j hj) xc
      have a := in_bx (ph := ph) (s := sd i) hG hl xc
      have hjh : hi j 2 = lo i 2 := by
        have := h 2; rw [c2] at this
        by_contra hne
        have hc' : Function.update c 2 (lo i 2) ∈ cel G.M := mem_cel.2 fun k => by
          by_cases hk : k = 2
          · subst hk; rw [Function.update_self]; exact (hl 2).1.trans_le (hl 2).2
          · rw [Function.update_of_ne hk]; exact (xc k).1
        have hij := (hF.un _ hc').unique (y₁ := i) (y₂ := j) ⟨hi', fun k => by
            have := a.1.1 hx
            fin_cases k
            · exact this.1
            · exact this.2
            · simp only [Fin.reduceFinMk, Function.update_self]; exact ⟨le_rfl, (hl 2).1⟩⟩ ⟨hj, fun k => by
            by_cases hk : k = 2
            · subst hk; rw [Function.update_self]; omega
            · rw [Function.update_of_ne hk]; exact h k⟩
        subst hij; omega
      refine ⟨j, hj, b.1.2 ⟨h 0, h 1⟩, ?_, ?_⟩
      · rw [(bx_x hG (hF.lt j hj)).2.2.2, hjh]; rfl
      · have := (h 2).1; rw [c2] at this; show lo j 2 < lo i 2; omega
  · intro x hx
    have M0 := hG.M0
    have h1 := hG.lt 2 (show G.M - 1 < G.M by omega) le_rfl
    have T1 : Q.t0 ≤ G.T ((G.M - 1) * G.R) ∧ G.T ((G.M - 1) * G.R) < Q.t1 := by
      rw [← hG.t0, ← hG.t1]; exact ⟨(hG.gr 2).mono (Nat.zero_le _) (mulR hG (Nat.sub_le _ _)), h1⟩
    obtain ⟨c, hc⟩ := cell3 hG hx T1.1 T1.2
    obtain ⟨j, ⟨hj, h⟩, -⟩ := hF.un c (mc hc)
    have b := in_bx (ph := ph) (s := sd j) hG (hF.lt j hj) hc
    refine ⟨j, hj, b.1.2 ⟨h 0, h 1⟩, ?_⟩
    have l := (loc hG 2 (hc 2).1 (show G.M - 1 ≤ G.M by omega) (hc 2).2.1 (hc 2).2.2).1.1 le_rfl
    have : hi j 2 = G.M := by have := h 2; have := (hF.lt j hj 2).2; omega
    rw [(bx_x hG (hF.lt j hj)).2.2.2, this]; exact hG.t1
end
end FH.QF
#print axioms FH.QF.lay_of
