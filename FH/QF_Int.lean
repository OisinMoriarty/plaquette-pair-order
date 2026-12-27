/-
FH.QF_Int: **the integers on the mesh faces** (Theorem D.14, Construction): the actual totals on the faces of the box differ from the integrals of the field by `δ`; integers and parities with these boundary values and zero outflow of every cell. No axioms, no `sorry`.
-/
import FH.QF_Mk2
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
variable {Q : Box} {ℓ κ r : ℝ} {J : ℕ} {P : Params} {Pal : Palette} {lam : Record} {v : Face → ℝ} {G : Gd}
/-- widths of the mesh cells -/
def MW (G : Gd) (m κg : ℝ) : Prop := ∀ k, ∀ b < G.M, |(G.P k ((b + 1) * G.R) - G.P k (b * G.R)) - m| ≤ κg
theorem plQ (hG : G.Ok Q ℓ) (d j : Fin 2) : (pl1 Q (QG.Fc d j) 0 0 = G.P (dE (ot d)) 0 ∧ pl1 Q (QG.Fc d j) 0 1 = G.P (dE (ot d)) G.N) ∧ pl2 Q (QG.Fc d j) 0 0 = G.P 2 0 ∧ pl2 Q (QG.Fc d j) 0 1 = G.P 2 G.N := by
  have T0 : tplane Q 0 0 = G.P 2 0 := by unfold tplane; simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]; exact hG.t0.symm
  have T1 : tplane Q 0 1 = G.P 2 G.N := by unfold tplane; simp only [Nat.cast_one, mul_one, pow_zero, div_one]; exact hG.t1.symm
  have x0 : (Q.x1 : ℝ) = G.P 0 0 := congrArg (Int.cast : ℤ → ℝ) hG.x0.symm
  have x1 : ((Q.x1 + Q.L1 : ℤ) : ℝ) = G.P 0 G.N := congrArg (Int.cast : ℤ → ℝ) hG.x1.symm
  have y0 : (Q.x2 : ℝ) = G.P 1 0 := congrArg (Int.cast : ℤ → ℝ) hG.y0.symm
  have y1 : ((Q.x2 + Q.L2 : ℤ) : ℝ) = G.P 1 G.N := congrArg (Int.cast : ℤ → ℝ) hG.y1.symm
  rcases f2 d with rfl | rfl <;> rcases f2 j with rfl | rfl <;> simp only [QG.Fc, pl1, pl2, xplane, if_true, one_ne_zero, if_false, ot, dE] <;> first | exact ⟨⟨y0, y1⟩, T0, T1⟩ | exact ⟨⟨x0, x1⟩, T0, T1⟩
theorem plQt (hG : G.Ok Q ℓ) {f : Face} (hf : f.temporal = true) : (pl1 Q f 0 0 = G.P 0 0 ∧ pl1 Q f 0 1 = G.P 0 G.N) ∧ pl2 Q f 0 0 = G.P 1 0 ∧ pl2 Q f 0 1 = G.P 1 G.N := by
  have x0 : (Q.x1 : ℝ) = G.P 0 0 := congrArg (Int.cast : ℤ → ℝ) hG.x0.symm
  have x1 : ((Q.x1 + Q.L1 : ℤ) : ℝ) = G.P 0 G.N := congrArg (Int.cast : ℤ → ℝ) hG.x1.symm
  have y0 : (Q.x2 : ℝ) = G.P 1 0 := congrArg (Int.cast : ℤ → ℝ) hG.y0.symm
  have y1 : ((Q.x2 + Q.L2 : ℤ) : ℝ) = G.P 1 G.N := congrArg (Int.cast : ℤ → ℝ) hG.y1.symm
  cases f <;> simp [Face.temporal] at hf <;> simp only [pl1, pl2, xplane, if_true, one_ne_zero, if_false] <;> exact ⟨⟨x0, x1⟩, y0, y1⟩
theorem mS_rc (hG : G.Ok Q ℓ) {a b : ℕ} (ha : a < G.M) (hb : b < G.M) : mS G a b = rc Q.sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) (G.P 0 (a * G.R)) (G.P 0 ((a + 1) * G.R)) (G.P 1 (b * G.R)) (G.P 1 ((b + 1) * G.R)) := by
  classical
  ext x; simp only [rc, Finset.mem_filter, mS, Finset.mem_product, Finset.mem_Ico]
  have c : ((G.P 0 (a * G.R) ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < G.P 0 ((a + 1) * G.R)) ∧ G.P 1 (b * G.R) ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) < G.P 1 ((b + 1) * G.R)) ↔ (G.X 0 (a * G.R) ≤ x.1 ∧ x.1 < G.X 0 ((a + 1) * G.R)) ∧ G.X 1 (b * G.R) ≤ x.2 ∧ x.2 < G.X 1 ((b + 1) * G.R) := by
    show (((G.X 0 _ : ℤ) : ℝ) ≤ _ ∧ _ < ((G.X 0 _ : ℤ) : ℝ)) ∧ ((G.X 1 _ : ℤ) : ℝ) ≤ _ ∧ _ < ((G.X 1 _ : ℤ) : ℝ) ↔ _
    simp only [Int.cast_le, Int.cast_lt]
  rw [c]
  have mo : ∀ (d : Fin 2) {p q : ℕ}, p ≤ q → q ≤ G.N → G.X d p ≤ G.X d q := fun d p q h h' => by
    have := (hG.gr (dE d)).mono h h'
    have e : ∀ k, G.P (dE d) k = G.X d k := fun k => by rcases f2 d with rfl | rfl <;> rfl
    rw [e, e] at this; exact Int.cast_le.1 this
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  simp only [Box.sites, Finset.mem_product, Finset.mem_Ico]
  rw [← hG.x1, ← hG.x0, ← hG.y1, ← hG.y0]
  exact ⟨⟨(mo 0 (Nat.zero_le _) (mulR hG ha.le)).trans h.1.1, h.1.2.trans_le (mo 0 (mulR hG ha) le_rfl)⟩, (mo 1 (Nat.zero_le _) (mulR hG hb.le)).trans h.2.1, h.2.2.trans_le (mo 1 (mulR hG hb) le_rfl)⟩
/-- the total error of one mesh face -/
def Dl (e r m κg η : ℝ) : ℝ := (2 * e + 2 * r + 2 * (13 * r ^ 2 + 6) + 20) * (2 * m + 2 * κg + 2 * e + 2 * r + 2) + (κg * (2 * m + κg) + η) + 4
section
variable {m κg η : ℝ} (hG : G.Ok Q ℓ) (hW : MW G m κg) (m0 : 0 ≤ m) (hq : NQ Q κ J r) (hJ : J = lastLevel P.B Q.s) (hR : Regular Pal P Q lam v) (hν : |P.ν - 1| ≤ 1 / 400) (hv : ∀ f, |v f| ≤ 1) (hη : |m ^ 2 - Q.s ^ 2 / G.M ^ 2| ≤ η)
include hG hW m0 hq hJ hR hν hv hη
/-- any rectangle of mesh size -/
theorem face_tot {ι : Type*} {s : Finset ι} {p q w : ι → ℝ} {A C : ℕ → ℝ} {K : ℝ} {f : Face} (RR : RI s p q w A C J (r - 257) K (v f) r) (hK : K ≤ 13 * r ^ 2 + 6) (dA : ∀ b ≤ 2 ^ J, |A b - (A 0 + b * r)| ≤ 128 * J + κ) (dC : ∀ b ≤ 2 ^ J, |C b - (C 0 + b * r)| ≤ 128 * J + κ)
    {k k' : Fin 3} (eA : A 0 = G.P k 0 ∧ A (2 ^ J) = G.P k G.N) (eC : C 0 = G.P k' 0 ∧ C (2 ^ J) = G.P k' G.N) {b c : ℕ} (hb : b < G.M) (hc : c < G.M) :
    |∑ i ∈ rc s p q (G.P k (b * G.R)) (G.P k ((b + 1) * G.R)) (G.P k' (c * G.R)) (G.P k' ((c + 1) * G.R)), w i - flux P Q lam ⟨f, 0, 0, 0⟩ / G.M ^ 2| ≤ Dl (128 * J + κ) r m κg η := by
  have r8 := hq.r8
  have M1 : (1:ℝ) ≤ G.M := by exact_mod_cast hG.M0
  have κ0 : 0 ≤ κg := (abs_nonneg _).trans (hW 0 b hb)
  have e0 : 0 ≤ 128 * (J:ℝ) + κ := by have := hq.k0; positivity
  have x1 := hG.le k (Nat.le_succ b) hb; have y1 := hG.le k' (Nat.le_succ c) hc
  have T := RR.tot (by linarith) (hv f) dA dC (α := G.P k (b * G.R)) (β := G.P k ((b + 1) * G.R)) (γ := G.P k' (c * G.R)) (δ := G.P k' ((c + 1) * G.R))
    (by rw [eA.1]; exact (hG.gr k).mono (Nat.zero_le _) (mulR hG hb.le)) x1 (by rw [eA.2]; exact (hG.gr k).mono (mulR hG hb) le_rfl) (by rw [eC.1]; exact (hG.gr k').mono (Nat.zero_le _) (mulR hG hc.le)) y1 (by rw [eC.2]; exact (hG.gr k').mono (mulR hG hc) le_rfl)
  have wx := hW k b hb; have wy := hW k' c hc
  set X := G.P k ((b + 1) * G.R) - G.P k (b * G.R) with hX
  set Y := G.P k' ((c + 1) * G.R) - G.P k' (c * G.R) with hY
  have X0 : 0 ≤ X := by rw [hX]; exact sub_nonneg.2 x1
  have Y0 : 0 ≤ Y := by rw [hY]; exact sub_nonneg.2 y1
  have a1 := abs_le.1 wx; have a2 := abs_le.1 wy
  have t1 : (2 * (128 * (J:ℝ) + κ) + 2 * r + 2 * K + 20) * (X + Y + 2 * (128 * J + κ) + 2 * r + 2) ≤ (2 * (128 * J + κ) + 2 * r + 2 * (13 * r ^ 2 + 6) + 20) * (2 * m + 2 * κg + 2 * (128 * J + κ) + 2 * r + 2) := by
    have := RR.K0
    have p1 : 2 * (128 * (J:ℝ) + κ) + 2 * r + 2 * K + 20 ≤ 2 * (128 * J + κ) + 2 * r + 2 * (13 * r ^ 2 + 6) + 20 := by linarith
    have p2 : X + Y + 2 * (128 * (J:ℝ) + κ) + 2 * r + 2 ≤ 2 * m + 2 * κg + 2 * (128 * J + κ) + 2 * r + 2 := by linarith [a1.2, a2.2]
    exact mul_le_mul p1 p2 (by linarith) (by nlinarith [sq_nonneg r])
  have t2 : |X * Y - m ^ 2| ≤ κg * (2 * m + κg) := by
    have : X * Y - m ^ 2 = (X - m) * (Y - m) + m * (X - m) + m * (Y - m) := by ring
    rw [this]
    have q1 := abs_add_le ((X - m) * (Y - m) + m * (X - m)) (m * (Y - m)); have q2 := abs_add_le ((X - m) * (Y - m)) (m * (X - m))
    rw [abs_mul, abs_mul, abs_of_nonneg m0] at q2; rw [abs_mul m, abs_of_nonneg m0] at q1
    have q3 : |X - m| * |Y - m| ≤ κg * κg := by gcongr
    have q4 : m * |X - m| ≤ m * κg := by gcongr
    have q5 : m * |Y - m| ≤ m * κg := by gcongr
    linarith
  have fr := (hR.face f).r1 ⟨f, 0, 0, 0⟩ (by unfold allTiles; exact Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), mem_tilesAt_D.2 ⟨rfl, by norm_num, by norm_num⟩⟩) rfl
  have wd : (⟨f, 0, 0, 0⟩ : Tile).width Q = Q.s := by unfold Tile.width; simp
  rw [wd] at fr
  have M2 : (1:ℝ) ≤ (G.M:ℝ) ^ 2 := one_le_pow₀ M1
  have t3 : |v f * (Q.s ^ 2 / G.M ^ 2) - flux P Q lam ⟨f, 0, 0, 0⟩ / G.M ^ 2| ≤ 4 := by
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < (G.M:ℝ) ^ 2 by linarith), abs_sub_comm]
    exact (div_le_self (abs_nonneg _) M2).trans fr
  have t4 : |v f * (X * Y) - v f * (Q.s ^ 2 / G.M ^ 2)| ≤ κg * (2 * m + κg) + η := by
    rw [← mul_sub, abs_mul]
    have := abs_sub_le (X * Y) (m ^ 2) (Q.s ^ 2 / G.M ^ 2)
    calc _ ≤ 1 * |X * Y - Q.s ^ 2 / G.M ^ 2| := by gcongr; exact hv f
      _ ≤ _ := by linarith
  have s1 := abs_sub_le (∑ i ∈ rc s p q (G.P k (b * G.R)) (G.P k ((b + 1) * G.R)) (G.P k' (c * G.R)) (G.P k' ((c + 1) * G.R)), w i) (v f * (X * Y)) (flux P Q lam ⟨f, 0, 0, 0⟩ / G.M ^ 2)
  have s2 := abs_sub_le (v f * (X * Y)) (v f * (Q.s ^ 2 / G.M ^ 2)) (flux P Q lam ⟨f, 0, 0, 0⟩ / G.M ^ 2)
  unfold Dl; linarith
/-- the real targets -/
def Tg (P : Params) (G : Gd) (as : ℝ) (A : Fin 3 → N3 → ℝ) (d : Fin 3) (c : N3) : ℝ := as * A d c + if d = 2 then P.ν * (mS G (c 0) (c 1)).card else 0
theorem bdry {as : ℝ} {A : Fin 3 → N3 → ℝ} (lo' : ∀ d c, (∀ i ≠ d, c i < G.M) → c d = 0 → as * A d c = -flux P Q lam ⟨fl d, 0, 0, 0⟩ / G.M ^ 2) (hi' : ∀ d c, (∀ i ≠ d, c i < G.M) → c d = G.M → as * A d c = flux P Q lam ⟨fh d, 0, 0, 0⟩ / G.M ^ 2) :
    ∀ d c, (∀ i ≠ d, c i < G.M) → c d = 0 ∨ c d = G.M → |((Bd Letter.n G lam d c : ℤ) : ℝ) - Tg P G as A d c| ≤ Dl (128 * J + κ) r m κg η := by
  classical
  intro d c hc hd
  have r8 := hq.r8
  have hl : ∀ d' : Fin 2, ∀ j, ∀ b < G.M, ∀ c' < G.M, |((((mA G lam d' j b c').map fun a => a.u.a'.n - a.u.a.n).sum : ℤ) : ℝ) + flux P Q lam ⟨QG.Fc d' j, 0, 0, 0⟩ / G.M ^ 2| ≤ Dl (128 * J + κ) r m κg η := fun d' j b hb c' hc' => by
    obtain ⟨-, -, d1, d2⟩ := dir hq (QG.Fc d' j)
    obtain ⟨e1, e2, e3⟩ := ends Q (QG.Fc d' j) J
    have pq := plQ hG d' j
    have T := face_tot hG hW m0 hq hJ hR hν hv hη (ri_lat hq hJ hR (Fc_lat d' j)).1 (by have := mul_le_mul_of_nonneg_right (hv (QG.Fc d' j)) (sq_nonneg r); nlinarith) d1 d2 (k := dE (ot d')) (k' := 2) ⟨e1.1.trans pq.1.1, e1.2.trans pq.1.2⟩ ⟨e2.trans pq.2.1, e3.trans pq.2.2⟩ hb hc'
    have : ((((mA G lam d' j b c').map fun a => a.u.a'.n - a.u.a.n).sum : ℤ) : ℝ) = -∑ i ∈ rc (itA lam.acts (QG.Fc d' j)) (p1 lam.acts) (p2 lam.acts) (G.P (dE (ot d')) (b * G.R)) (G.P (dE (ot d')) ((b + 1) * G.R)) (G.P 2 (c' * G.R)) (G.P 2 ((c' + 1) * G.R)), wA lam.acts i := by
      unfold mA; rw [lsum, ← Finset.sum_neg_distrib]; push_cast
      refine Finset.sum_congr ?_ fun n _ => ?_
      · ext n; simp only [rc, itA, p1, p2, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
      · unfold wA; rw [neg_neg]; unfold Unit1.dn; push_cast; rfl
    rw [this, neg_add_eq_sub, abs_sub_comm]; exact T
  have ht : ∀ f : Face, f.temporal = true → ∀ a < G.M, ∀ b < G.M, |(if f = .thi then 1 else -1) * ((∑ x ∈ mS G a b, ((wf f lam x).n : ℝ)) - P.ν * (mS G a b).card) - flux P Q lam ⟨f, 0, 0, 0⟩ / G.M ^ 2| ≤ Dl (128 * J + κ) r m κg η := fun f hf a ha b hb => by
    obtain ⟨-, -, d1, d2⟩ := dir hq f
    obtain ⟨e1, e2, e3⟩ := ends Q f J
    have pq := plQt hG hf
    have T := face_tot hG hW m0 hq hJ hR hν hv hη (ri_tem hq hJ hR hν hf) (by nlinarith) d1 d2 (k := 0) (k' := 1) ⟨e1.1.trans pq.1.1, e1.2.trans pq.1.2⟩ ⟨e2.trans pq.2.1, e3.trans pq.2.2⟩ ha hb
    rw [← mS_rc hG ha hb] at T
    unfold wS at T; rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ P.ν] at T
    exact T
  by_cases h2 : d = 2
  · subst h2
    have c0 := hc 0 (by decide); have c1 := hc 1 (by decide)
    unfold Bd Tg; rw [if_pos rfl, if_pos rfl]
    rcases hd with h | h
    · rw [if_pos h, lo' 2 c hc h]
      have := ht .tlo rfl _ c0 _ c1
      rw [if_neg (by decide)] at this
      have e : (wf .tlo lam) = lam.wlo := rfl
      rw [e] at this; push_cast
      rw [← abs_neg]; refine le_trans (le_of_eq ?_) this; congr 1
      show _ = -1 * _ - flux P Q lam ⟨fl 2, 0, 0, 0⟩ / _; ring
    · rw [if_neg (by rw [h]; exact hG.M0.ne'), hi' 2 c hc h]
      have := ht .thi rfl _ c0 _ c1
      rw [if_pos rfl] at this
      have e : (wf .thi lam) = lam.whi := rfl
      rw [e] at this; push_cast
      refine le_trans (le_of_eq ?_) this; congr 1
      show _ = 1 * _ - flux P Q lam ⟨fh 2, 0, 0, 0⟩ / _; ring
  · obtain ⟨d', rfl⟩ : ∃ d' : Fin 2, d = dE d' := by
      have : d = 0 ∨ d = 1 := by omega
      rcases this with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    have o1 : c (dE (ot d')) < G.M := hc _ (by rcases f2 d' with rfl | rfl <;> decide)
    have o2 : c 2 < G.M := hc _ (by rcases f2 d' with rfl | rfl <;> decide)
    unfold Bd Tg; rw [if_neg h2, if_neg h2, (dF_dE d').1, add_zero]
    have fF : fl (dE d') = QG.Fc d' 1 ∧ fh (dE d') = QG.Fc d' 0 := by rcases f2 d' with rfl | rfl <;> exact ⟨rfl, rfl⟩
    rcases hd with h | h
    · rw [if_pos h, lo' _ c hc h, fF.1]
      have := hl d' 1 _ o1 _ o2
      have s1 : sg 1 = -1 := rfl
      rw [s1, neg_smul, neg_neg, one_smul]
      refine le_trans (le_of_eq ?_) this; congr 1; ring
    · rw [if_neg (by rw [h]; exact hG.M0.ne'), hi' _ c hc h, fF.2]
      have := hl d' 0 _ o1 _ o2
      have s1 : sg 0 = 1 := rfl
      rw [s1, one_smul]
      rw [← abs_neg]; refine le_trans (le_of_eq ?_) this; congr 1; push_cast; ring
/-- **integers and parities on the mesh** -/
theorem ints (hRo : Ro Q lam (Sm3 G)) (fit : ∀ c < G.N, G.T c + Pal.lo Pal.N ≤ G.T (c + 1)) {as : ℝ} {A : Fin 3 → N3 → ℝ} (bal : ∀ c ∈ cel G.M, ofl A c = 0) (lo' : ∀ d c, (∀ i ≠ d, c i < G.M) → c d = 0 → as * A d c = -flux P Q lam ⟨fl d, 0, 0, 0⟩ / G.M ^ 2) (hi' : ∀ d c, (∀ i ≠ d, c i < G.M) → c d = G.M → as * A d c = flux P Q lam ⟨fh d, 0, 0, 0⟩ / G.M ^ 2) :
    ∃ (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2), (∀ d c, c d = 0 ∨ c d = G.M → F d c = Bd Letter.n G lam d c) ∧ (∀ d c, c d = 0 ∨ c d = G.M → Fp d c = Bd Letter.par G lam d c) ∧ (∀ c ∈ cel G.M, ofl F c = 0) ∧ (∀ c ∈ cel G.M, ofl Fp c = 0) ∧
      ∀ d c, (∀ i ≠ d, c i < G.M) → c d ≤ G.M → |(F d c : ℝ) - Tg P G as A d c| ≤ 1 + 6 * G.M ^ 3 * Dl (128 * J + κ) r m κg η := by
  have T1 := tot0 Letter.n rfl hG hRo Pal fit (by have := hR.net; unfold netCount count sumDn at this; exact this)
  have T2 := tot0 Letter.par rfl hG hRo Pal fit (by have := hR.par; unfold netParity parity at this; exact this)
  obtain ⟨F, f1, f2', f3⟩ := gridZ hG.M0 (Tg P G as A) (fun c hc => by
    have := bal c hc
    unfold ofl at this ⊢; unfold Tg
    have e : ∀ d : Fin 3, (as * A d (nx d c) + if d = 2 then P.ν * (mS G (nx d c 0) (nx d c 1)).card else 0) - (as * A d c + if d = 2 then P.ν * (mS G (c 0) (c 1)).card else 0) = as * (A d (nx d c) - A d c) := fun d => by
      by_cases h : d = 2
      · subst h; have h0 : nx 2 c 0 = c 0 := by simp [nx]
        have h1 : nx 2 c 1 = c 1 := by simp [nx]
        rw [h0, h1]; ring
      · rw [if_neg h, if_neg h]; ring
    rw [Finset.sum_congr rfl fun d _ => e d, ← Finset.mul_sum, this, mul_zero]) _ T1 (bdry hG hW m0 hq hJ hR hν hv hη lo' hi')
  obtain ⟨Fp, g1, g2⟩ := grid2 hG.M0 _ T2
  exact ⟨F, Fp, f1, g1, f2', g2, f3⟩
end
end FH.QF
#print axioms FH.QF.ints
