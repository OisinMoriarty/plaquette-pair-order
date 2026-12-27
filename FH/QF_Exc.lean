/-
FH.QF_Exc: **the data of an exceptional cube** (Lemma D.13.4): fluxes, counts, mobility of the time tiles. `InhPortsQ` is `FH.InhPorts` with the threshold of the text for the lateral counts, `(h₀/4 + 6/𝖡²) r²` (l. 3318, 3356). No axioms, no `sorry`.
-/
import FH.QF_Rec
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
/-- inherited data, with the count of the text -/
structure InhPortsQ (P : Params) (Cm a : ℝ) (Q : Box) (lam : Record) : Prop where
  wf : WellFormed Q lam
  half : ∀ b ∈ lam.acts, b.kind = .half
  net : netCount Q lam = 0
  par : netParity Q lam = 0
  fl : ∀ T ∈ allTiles P.B Q, |flux P Q lam T| ≤ a * T.width Q ^ 2 + Cm * (1 + T.width Q * Real.log (2 + T.width Q))
  cnt : ∀ T ∈ allTiles P.B Q, T.f.temporal = false →
    (KP Q lam T : ℝ) ≤ (P.h₀ / 4 + 6 / (P.B : ℝ) ^ 2) * T.width Q ^ 2 + Cm * (1 + T.width Q * Real.log (2 + T.width Q))
  mob : ∀ T ∈ allTiles P.B Q, Cm ≤ T.width Q → T.f.temporal = true → Mobile (T.sites Q) (if T.f = .tlo then lam.wlo else lam.whi)
  plane : ∀ b ∈ lam.acts, ∀ k ≤ 2 ^ lastLevel P.B Q.s, Q.s ^ (-Cm) ≤ |b.t - tplane Q (lastLevel P.B Q.s) k|
  site : lam.acts.Pairwise fun b b' => b.u.x = b'.u.x → Q.s ^ (-Cm) ≤ |b.t - b'.t|
/-! ### numbers -/
theorem exp3 : Real.exp 1 ≤ 3 := by
  have h := Real.add_one_le_exp (-(1/8) : ℝ)
  have p : 0 < Real.exp (1/8) := Real.exp_pos _
  have e : Real.exp (-(1/8)) * Real.exp (1/8) = 1 := by rw [← Real.exp_add]; simp
  have q : Real.exp (1/8) ≤ 8/7 := by nlinarith
  have : Real.exp 1 = Real.exp (1/8) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp (1/8) ^ 8 ≤ (8/7) ^ 8 := by gcongr
    _ ≤ 3 := by norm_num
theorem log2 {w : ℝ} (hw : 1 ≤ w) : 1 ≤ Real.log (2 + w) := by
  rw [Real.le_log_iff_exp_le (by linarith)]; have := exp3; linarith
/-- `w log s ≤ 3 s log (2 + w)` for `w ≤ s` -/
theorem wlog {w s : ℝ} (hw : 1 ≤ w) (h : w ≤ s) : w * Real.log s ≤ 3 * (s * Real.log (2 + w)) := by
  have a : Real.log (2 + s) * (2 + w) ≤ Real.log (2 + w) * (2 + s) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (2 + s) / (2 + w) by apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) (by linarith)] at h1
    have h2 : (Real.log (2 + s) - Real.log (2 + w)) * (2 + w) ≤ s - w := by
      calc _ ≤ ((2 + s) / (2 + w) - 1) * (2 + w) := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = s - w := by field_simp; ring
    have l := log2 hw
    nlinarith
  have b : Real.log s ≤ Real.log (2 + s) := Real.log_le_log (by linarith) (by linarith)
  have c : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have d := log2 hw
  have : w * Real.log s ≤ Real.log (2 + s) * (2 + w) := by nlinarith
  have : Real.log (2 + w) * (2 + s) ≤ 3 * (s * Real.log (2 + w)) := by nlinarith
  linarith
/-- the numbers of a tile -/
theorem numT {U U0 K w ℓ c0 : ℝ} (hU : 0 ≤ U) (hU0 : U ≤ U0) (hK : 0 ≤ K) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hc : 0 ≤ c0) :
    U * (((w + c0) / ℓ + 2) * ((w + c0) / ℓ + 2)) + (16 + 2 * K) * (1 + ((w + c0) / ℓ + 2) + ((w + c0) / ℓ + 2)) ≤ 2 * (U / ℓ ^ 2) * w ^ 2 + (2 * U0 * (c0 + 2) ^ 2 + (16 + 2 * K) * (2 * c0 + 7)) * (1 + w * Real.log (2 + w)) := by
  have l := log2 hw
  have h0 : 0 < ℓ := by linarith
  set y := w / ℓ with hy
  have y0 : 0 ≤ y := by positivity
  have yw : y ≤ w := div_le_self (by linarith) hℓ
  have cz : c0 / ℓ ≤ c0 := div_le_self hc hℓ
  have cz0 : 0 ≤ c0 / ℓ := by positivity
  have e : (w + c0) / ℓ + 2 = y + (c0 / ℓ + 2) := by rw [hy]; ring
  have e2 : U / ℓ ^ 2 * w ^ 2 = U * y ^ 2 := by rw [hy]; field_simp
  rw [mul_assoc 2, e2, e]
  set z := c0 / ℓ + 2 with hz
  have z0 : 0 ≤ z := by positivity
  have z1 : z ≤ c0 + 2 := by linarith
  have q1 : U * ((y + z) * (y + z)) ≤ 2 * (U * y ^ 2) + 2 * U0 * (c0 + 2) ^ 2 := by
    have : (y + z) * (y + z) ≤ 2 * y ^ 2 + 2 * z ^ 2 := by nlinarith [sq_nonneg (y - z)]
    have a := mul_le_mul_of_nonneg_left this hU
    have b : U * (2 * z ^ 2) ≤ U0 * (2 * (c0 + 2) ^ 2) := by gcongr; exact hU.trans hU0
    linarith
  have wl : w ≤ w * Real.log (2 + w) := le_mul_of_one_le_right (by linarith) l
  have q2 : (16 + 2 * K) * (1 + (y + z) + (y + z)) ≤ (16 + 2 * K) * ((2 * c0 + 7) * (1 + w * Real.log (2 + w))) := by
    gcongr
    have : 0 ≤ w * Real.log (2 + w) := by positivity
    nlinarith
  have q3 : 2 * U0 * (c0 + 2) ^ 2 ≤ 2 * U0 * (c0 + 2) ^ 2 * (1 + w * Real.log (2 + w)) := by
    have : 0 ≤ 2 * U0 * (c0 + 2) ^ 2 := by have := hU.trans hU0; positivity
    refine le_mul_of_one_le_right this ?_
    have : 0 ≤ w * Real.log (2 + w) := by positivity
    linarith
  linarith
theorem mob_mono {R R' : Finset Site} (h : R ⊆ R') {w : Word} (hm : Mobile R w) : Mobile R' w := by
  rcases hm with ⟨x, hx, h1⟩ | ⟨x, hx, y, hy, h1⟩
  · exact Or.inl ⟨x, h hx, h1⟩
  · exact Or.inr ⟨x, h hx, y, h hy, h1⟩
/-- a long interval contains a whole elementary one -/
theorem whole {A : ℕ → ℝ} {N : ℕ} {l w : ℝ} (hA : Gr A N l) (hw : ∀ k < N, A (k + 1) - A k ≤ w) {α β : ℝ} (h0 : A 0 ≤ α) (h1 : β ≤ A N) (h : 2 * w < β - α) (w0 : 0 ≤ w) : ∃ b < N, α ≤ A b ∧ A (b + 1) ≤ β := by
  have ab : α < A N := by linarith
  have il := ix_le A N α
  have i1 : ix A N α < N := by
    refine lt_of_le_of_ne il fun e => ?_
    have h2 : ∀ b < N, A b < α := fun b hb => (ix_lt hA hb).2 (by omega)
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; linarith
    · have := h2 (N - 1) (by omega); have := hw (N - 1) (by omega); rw [Nat.sub_add_cancel h] at this; linarith
  have a1 : α ≤ A (ix A N α) := by by_contra hc; exact lt_irrefl _ ((ix_lt hA i1).1 (not_le.1 hc))
  refine ⟨_, i1, a1, ?_⟩
  have := hw _ i1
  rcases Nat.eq_zero_or_pos (ix A N α) with e | e
  · rw [e] at this ⊢; linarith
  · have b1 : A (ix A N α - 1) < α := (ix_lt hA (by omega)).2 (by omega)
    have := hw (ix A N α - 1) (by omega); rw [Nat.sub_add_cancel e] at this; linarith
set_option maxHeartbeats 1000000 in
/-- the words of the elementary time tiles of `Q` are mobile -/
theorem mobQ {Q : Box} {κ r : ℝ} {J : ℕ} {P : Params} {Pal : Palette} {lam : Record} {v : Face → ℝ} (h : NQ Q κ J r) (hJ : J = lastLevel P.B Q.s) (hR : Regular Pal P Q lam v) (hν : |P.ν - 1| ≤ 1 / 400) (hv : ∀ f, |v f| ≤ 1 / 100) {f : Face} (hf : f.temporal = true) {a' b'' : ℕ} (ha' : a' < 2 ^ J) (hb'' : b'' < 2 ^ J) :
    Mobile ((⟨f, J, a', b''⟩ : Tile).sites Q) (wf f lam) := by
  classical
  have r8 := h.r8
  have dd := dir h f
  have PL : ∀ j k, pl1 Q f j k = (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k : ℝ) ∧ pl2 Q f j k = (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k : ℝ) := fun j k => by cases f <;> simp [Face.temporal] at hf <;> exact ⟨rfl, rfl⟩
  -- the elementary tile of `Q`
  have mT : (⟨f, J, a', b''⟩ : Tile) ∈ tilesAt (lastLevel P.B Q.s) := by rw [← hJ]; exact mem_tilesAt_D.2 ⟨rfl, ha', hb''⟩
  obtain ⟨π, hπ⟩ := (hR.face f).tem hf _ mT rfl
  set T : Tile := ⟨f, J, a', b''⟩ with hT
  have wdt := dd.2.1.1 a' ha'; have wdt2 := dd.2.1.2 b'' hb''
  rw [(PL _ _).1, (PL _ _).1] at wdt; rw [(PL _ _).2, (PL _ _).2] at wdt2
  set a0 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J a'; set a1 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J (a' + 1)
  set b0 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J b''; set b1 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J (b'' + 1)
  have k1 := abs_le.1 wdt; have k2 := abs_le.1 wdt2
  have p1 : a0 + 16 ≤ a1 := (Int.cast_le (R := ℝ)).1 (by push_cast; linarith [k1.1]); have p2 : b0 + 16 ≤ b1 := (Int.cast_le (R := ℝ)).1 (by push_cast; linarith [k2.1])
  have sT : T.sites Q = Finset.Ico a0 a1 ×ˢ Finset.Ico b0 b1 := by
    rw [hT, site_rc]; ext x
    have B0 := plb h.lat f J a' ha'.le; have B1 := plb h.lat f J (a' + 1) ha'; have B2 := plb h.lat f J b'' hb''.le; have B3 := plb h.lat f J (b'' + 1) hb''
    simp only [(PL _ _).1, (PL _ _).2, xplane, if_true, one_ne_zero, if_false, Int.cast_le] at B0 B1 B2 B3
    simp only [rc, Finset.mem_filter, (PL _ _).1, (PL _ _).2, Int.cast_le, Int.cast_lt, Box.sites, Finset.mem_product, Finset.mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨⟨⟨B0.1.1.trans h.1.1, h.1.2.trans_le B1.1.2⟩, B2.2.1.trans h.2.1, h.2.2.trans_le B3.2.2⟩, h⟩⟩
  have cd : ((T.sites Q).card : ℝ) = ((a1:ℝ) - a0) * ((b1:ℝ) - b0) := by
    rw [sT, Finset.card_product, Int.card_Ico, Int.card_Ico, Nat.cast_mul]; congr 1
    · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]; push_cast; rfl
    · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]; push_cast; rfl
  have cd1 : 9 / 10 * r ^ 2 ≤ (T.sites Q).card := by rw [cd]; nlinarith [k1.1, k2.1]
  have nn1 : |(NP Q (wf f lam) T : ℝ) - (T.sites Q).card| ≤ (T.sites Q).card / 2 := by
    have fl := (hR.face f).r1 T (by unfold allTiles; exact Finset.mem_biUnion.2 ⟨J, Finset.mem_range.2 (by rw [← hJ]; omega), by rw [hJ]; exact mT⟩) rfl
    have hl : ∀ a ∈ lam.acts, a.f.temporal = false := fun a ha => (foot_in hR.wf hR.half ha).1
    have e3 := fl_tem P Q lam hf hl J a' b''
    rw [← site_rc] at e3; unfold wS at e3
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Int.cast_sum] at e3
    have e4 : flux P Q lam T = (if f = .thi then 1 else -1) * ((NP Q (wf f lam) T : ℝ) - (T.sites Q).card * P.ν) := e3
    have wd : T.width Q = r := by rw [h.er]; rfl
    rw [e4, wd] at fl
    have sgn : |(if f = Face.thi then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
    have t := abs_add_le ((if f = .thi then 1 else -1) * ((NP Q (wf f lam) T : ℝ) - (T.sites Q).card * P.ν) - v f * r ^ 2) (v f * r ^ 2)
    rw [sub_add_cancel, abs_mul, sgn, one_mul, abs_mul, abs_of_nonneg (sq_nonneg r)] at t
    have vr : |v f| * r ^ 2 ≤ 1 / 100 * r ^ 2 := by gcongr; exact hv f
    have t2 := abs_add_le ((NP Q (wf f lam) T : ℝ) - (T.sites Q).card * P.ν) ((T.sites Q).card * (P.ν - 1))
    rw [show (NP Q (wf f lam) T : ℝ) - (T.sites Q).card * P.ν + (T.sites Q).card * (P.ν - 1) = (NP Q (wf f lam) T : ℝ) - (T.sites Q).card by ring, abs_mul ((T.sites Q).card : ℝ), abs_of_nonneg (a := ((T.sites Q).card : ℝ)) (Nat.cast_nonneg (T.sites Q).card)] at t2
    have : ((T.sites Q).card : ℝ) * |P.ν - 1| ≤ (T.sites Q).card * (1 / 400) := by gcongr
    nlinarith
  have tw := (Pal.tw_ok (a0, b0) (a1 - a0).toNat (b1 - b0).toNat (NP Q (wf f lam) T) π (by omega) (by omega))
  have eR : Finset.Ico a0 (a0 + (a1 - a0).toNat) ×ˢ Finset.Ico b0 (b0 + (b1 - b0).toNat) = T.sites Q := by rw [sT]; congr 2 <;> omega
  simp only at tw; rw [eR] at tw
  have M := (tw nn1).2.2
  have on : ∀ x ∈ T.sites Q, wf f lam x = Pal.tw (T.sites Q) (NP Q (wf f lam) T) π x := fun x hx => hπ x hx
  have M' : Mobile (T.sites Q) (wf f lam) := by
    rcases M with ⟨x, hx, h⟩ | ⟨x, hx, y, hy, h, h', h''⟩
    · exact Or.inl ⟨x, hx, by rw [on x hx]; exact h⟩
    · exact Or.inr ⟨x, hx, y, hy, h, by rw [on x hx]; exact h', by rw [on x hx, on y hy]; exact h''⟩
  exact M'
section
variable {ι : Type} {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {s : D.K → ℝ} {lam : Record} {W : ℝ → Word} {L : List Ev} {P : Params} {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {v : Face → ℝ} {κ r : ℝ} {J : ℕ}
/-- all data of the division -/
structure Sup (Pal : Palette) (P : Params) (D : Cx ι) (Q : Box) (ℓ : ℝ) (ph : Phase) (sd : ι → ℝ) (s : D.K → ℝ) (lam : Record) (W : ℝ → Word) (L : List Ev) (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) (v : Face → ℝ) (κ r : ℝ) (J : ℕ) : Prop where
  G : D.G.Ok Q ℓ
  Fa : Fam D.I D.G.M D.lo D.hi
  T : D.Tim Pal s
  L : IsLx D s L
  R : Ro Q lam (Sm3 D.G)
  FD : IsF D F
  reg : Regular Pal P Q lam v
  nq : NQ Q κ J r
  J : J = lastLevel P.B Q.s
  ν : |P.ν - 1| ≤ 1 / 400
  w0 : W (D.G.T 0) = lam.wlo
  w1 : W (D.G.T (D.G.M * D.G.R)) = lam.whi
  w : ∀ p, 0 < p → p < D.G.M → W (D.G.T (p * D.G.R)) = sW D.G Pal P.ν F Fp p
  N4 : Near4 D.G P.ν F
variable (S : Sup Pal P D Q ℓ ph sd s lam W L F Fp v κ r J) {i : ι} (hi : i ∈ D.I) (hO : (D.V ph sd i).OnLattice)
include S hi
theorem Sup.pt : (rr D ph sd lam W L i).wlo = W (D.G.T (D.lo i 2 * D.G.R)) ∧ (rr D ph sd lam W L i).whi = W (D.G.T (D.hi i 2 * D.G.R)) :=
  ⟨rfl, congrArg W (bx_x S.G (S.Fa.lt i hi)).2.2.2⟩
include hO
/-- the word on a time face: a seam word, or the inherited one -/
theorem Sup.word {f : Face} (hf : f.temporal = true) : (∃ p, 0 < p ∧ p < D.G.M ∧ wf f (rr D ph sd lam W L i) = sW D.G Pal P.ν F Fp p) ∨ wf f (rr D ph sd lam W L i) = wf f lam := by
  obtain ⟨a, b⟩ := S.pt hi
  have l := S.Fa.lt i hi 2
  cases f <;> simp [Face.temporal] at hf
  · by_cases h : D.lo i 2 = 0
    · right; show (rr D ph sd lam W L i).wlo = lam.wlo; rw [a, h, zero_mul]; exact S.w0
    · left; exact ⟨D.lo i 2, by omega, by omega, by show (rr D ph sd lam W L i).wlo = _; rw [a]; exact S.w (D.lo i 2) (by omega) (by omega)⟩
  · by_cases h : D.hi i 2 = D.G.M
    · right; show (rr D ph sd lam W L i).whi = lam.whi; rw [b, h]; exact S.w1
    · left; exact ⟨D.hi i 2, by omega, by omega, by show (rr D ph sd lam W L i).whi = _; rw [b]; exact S.w (D.hi i 2) (by omega) (by omega)⟩
/-- **flux** -/
theorem Sup.flx {U K Fm ℓ' : ℝ} (F0 : 0 ≤ Fm) (hb : Fb D.G.M F Fm) (hb2 : Fb2 D.G P.ν F Fm) (hU : ∀ f, |v f| * r ^ 2 ≤ U) (hU' : Fm / D.G.R ^ 2 ≤ U) (hK1 : 12 * r ^ 2 ≤ K) (hK2 : ∀ a < D.G.N, ∀ b < D.G.N, 4 * ((el D.G a b).card : ℝ) ≤ K) (hK3 : U + 6 ≤ K)
    (l0 : 0 < ℓ') (l1 : ℓ' ≤ ℓ) (l2 : ℓ' ≤ r - 257) (f : Face) {jj a b : ℕ} (ha : a < 2 ^ jj) (hb' : b < 2 ^ jj) {n : ℝ}
    (hn : (pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) / ℓ' + 2 ≤ n) (hm : (pl2 (D.V ph sd i) f jj (b + 1) - pl2 (D.V ph sd i) f jj b) / ℓ' + 2 ≤ n) :
    |flux P (D.V ph sd i) (rr D ph sd lam W L i) ⟨f, jj, a, b⟩| ≤ U * (n * n) + (16 + 2 * K) * (1 + n + n) := by
  classical
  have m1 := (pls hO f jj a).1; have m2 := (pls hO f jj b).2
  have U0 : 0 ≤ U := le_trans (by positivity) hU'
  have K0 : 0 ≤ K := le_trans (by positivity) hK1
  have q1 : 0 ≤ (pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) / ℓ' := div_nonneg (by linarith) l0.le
  have n0 : 0 ≤ n := by linarith
  have cv : ∀ {ℓ1 : ℝ}, ℓ' ≤ ℓ1 → (pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) / ℓ1 + 2 ≤ n ∧ (pl2 (D.V ph sd i) f jj (b + 1) - pl2 (D.V ph sd i) f jj b) / ℓ1 + 2 ≤ n := fun {ℓ1} h => by
    have a1 : (pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) / ℓ1 ≤ (pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) / ℓ' := div_le_div_of_nonneg_left (by linarith) l0 h
    have a2 : (pl2 (D.V ph sd i) f jj (b + 1) - pl2 (D.V ph sd i) f jj b) / ℓ1 ≤ (pl2 (D.V ph sd i) f jj (b + 1) - pl2 (D.V ph sd i) f jj b) / ℓ' := div_le_div_of_nonneg_left (by linarith) l0 h
    constructor <;> linarith
  have fin : ∀ {u k x : ℝ}, x ≤ u * (n * n) + k * (1 + n + n) → u ≤ U → k ≤ 16 + 2 * K → x ≤ U * (n * n) + (16 + 2 * K) * (1 + n + n) := fun h h1 h2 => h.trans (by gcongr)
  rcases Bool.eq_false_or_eq_true f.temporal with hf | hf
  · rw [fl_tem P _ _ hf (lat_rr S.R i)]
    rcases S.word hi hO hf with ⟨p, p0, p1, e⟩ | e
    · rw [e]
      exact fin (tem_bd P S.ν S.G S.Fa S.N4 hi p0 p1 f F0 hb2 K0 hK2 m1 m2 (cv l1).1 (cv l1).2) hU' (by linarith)
    · rw [e]
      have C := corT (ph := ph) (sd := sd) S.G S.Fa hi hf
      have A := plb hO f jj a ha.le; have A' := plb hO f jj (a + 1) ha; have B := plb hO f jj b hb'.le; have B' := plb hO f jj (b + 1) hb'
      rw [C.1.1, C.1.2, C.2.1, C.2.2] at A A' B B'
      rw [rc_Q S.G S.Fa hi A.1.1 A'.1.2 B.2.1 B'.2.2]
      exact fin ((ri_tem S.nq S.J S.reg S.ν hf).bd m1 m2 (cv l2).1 (cv l2).2) (hU f) (by linarith)
  · rw [flux_lat P _ _ (T := ⟨f, jj, a, b⟩) hf]
    obtain ⟨d, j, rfl⟩ := face_Fc hf
    unfold sumDn
    by_cases hp : Inn D i d j
    · rw [on_inn S.G S.Fa S.T S.L S.R hi hp (fun a => a.u.dn)]
      have := (inn_bd S.G S.Fa S.FD hi hp F0 hb S.T m1 m2 (cv l1).1 (cv l1).2).1
      rw [Int.cast_sum, ← Finset.sum_neg_distrib]
      exact fin this hU' (by linarith)
    · rw [on_out S.G S.Fa S.T S.L S.R hi hO hp (fun a => a.u.dn) ha hb', Int.cast_sum, ← Finset.sum_neg_distrib]
      exact fin ((ri_lat S.nq S.J S.reg hf).1.bd m1 m2 (cv l2).1 (cv l2).2) (hU _) (by linarith [hU (QG.Fc d j)])
/-- **unsigned count** -/
theorem Sup.cnt {U Fm ℓ' : ℝ} (F0 : 0 ≤ Fm) (hb : Fb D.G.M F Fm) (hU : ∀ f, |v f| * r ^ 2 ≤ U) (hU' : Fm / D.G.R ^ 2 ≤ U) 
    (l0 : 0 < ℓ') (l1 : ℓ' ≤ ℓ) (l2 : ℓ' ≤ r - 257) {f : Face} (hf : f.temporal = false) {jj a b : ℕ} (ha : a < 2 ^ jj) (hb' : b < 2 ^ jj) {n : ℝ}
    (hn : (pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) / ℓ' + 2 ≤ n) (hm : (pl2 (D.V ph sd i) f jj (b + 1) - pl2 (D.V ph sd i) f jj b) / ℓ' + 2 ≤ n) :
    (KP (D.V ph sd i) (rr D ph sd lam W L i) ⟨f, jj, a, b⟩ : ℝ) ≤ (U + 6) * (n * n) := by
  classical
  have m1 := (pls hO f jj a).1; have m2 := (pls hO f jj b).2
  have U0 : 0 ≤ U := le_trans (by positivity) hU'
  have q1 : 0 ≤ (pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) / ℓ' := div_nonneg (by linarith) l0.le
  have n0 : 0 ≤ n := by linarith
  have cv : ∀ {ℓ1 : ℝ}, ℓ' ≤ ℓ1 → (pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) / ℓ1 + 2 ≤ n ∧ (pl2 (D.V ph sd i) f jj (b + 1) - pl2 (D.V ph sd i) f jj b) / ℓ1 + 2 ≤ n := fun {ℓ1} h => by
    have a1 : (pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) / ℓ1 ≤ (pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) / ℓ' := div_le_div_of_nonneg_left (by linarith) l0 h
    have a2 : (pl2 (D.V ph sd i) f jj (b + 1) - pl2 (D.V ph sd i) f jj b) / ℓ1 ≤ (pl2 (D.V ph sd i) f jj (b + 1) - pl2 (D.V ph sd i) f jj b) / ℓ' := div_le_div_of_nonneg_left (by linarith) l0 h
    constructor <;> linarith
  have kp : KP (D.V ph sd i) (rr D ph sd lam W L i) ⟨f, jj, a, b⟩ = ((onTile (D.V ph sd i) (rr D ph sd lam W L i) ⟨f, jj, a, b⟩).map fun _ => 1).sum := by
    unfold KP; simp
  rw [kp]
  obtain ⟨d, j, rfl⟩ := face_Fc hf
  by_cases hp : Inn D i d j
  · rw [on_inn S.G S.Fa S.T S.L S.R hi hp (fun _ => 1), Finset.sum_const, smul_eq_mul, mul_one]
    refine (inn_bd S.G S.Fa S.FD hi hp F0 hb S.T m1 m2 (cv l1).1 (cv l1).2).2.trans ?_
    gcongr; linarith
  · rw [on_out S.G S.Fa S.T S.L S.R hi hO hp (fun _ => 1) ha hb', Finset.sum_const, smul_eq_mul, mul_one]
    have R := ri_lat S.nq S.J S.reg hf
    refine (rect_cnt R.1.gA R.1.gC R.1.hp R.2 (by positivity) m1 m2 (cv l2).1 (cv l2).2).trans ?_
    gcongr; exact hU _
/-- **mobility of wide time tiles** -/
theorem Sup.mob {w' : ℝ} (hw : ∀ k, ∀ b < D.G.N, D.G.P k (b + 1) - D.G.P k b ≤ w') (hw2 : r + 257 ≤ w') (hv : ∀ f, |v f| ≤ 1 / 100) {f : Face} (hf : f.temporal = true) {jj a b : ℕ} (ha : a < 2 ^ jj) (hb' : b < 2 ^ jj)
    (h1 : 2 * w' < pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a) (h2 : 2 * w' < pl2 (D.V ph sd i) f jj (b + 1) - pl2 (D.V ph sd i) f jj b) :
    Mobile ((⟨f, jj, a, b⟩ : Tile).sites (D.V ph sd i)) (wf f (rr D ph sd lam W L i)) := by
  classical
  have l := S.Fa.lt i hi
  have r8 := S.nq.r8
  have w0 : 0 ≤ w' := by linarith
  have C := corT (ph := ph) (sd := sd) S.G S.Fa hi hf
  have A := plb hO f jj a ha.le; have A' := plb hO f jj (a + 1) ha; have B := plb hO f jj b hb'.le; have B' := plb hO f jj (b + 1) hb'
  rw [C.1.1, C.1.2, C.2.1, C.2.2] at A A' B B'
  rw [site_rc]
  rcases S.word hi hO hf with ⟨p, p0, p1, e⟩ | e
  · rw [e]
    have e1 := nn_e (D := D) (l 0).1; have e2 := nn_e (D := D) (l 1).1
    have m1 := mulR S.G (l 0).2; have m2 := mulR S.G (l 1).2
    obtain ⟨a', ha', x1, x2⟩ := whole (Ap_g S.G S.Fa hi 0) (fun k hk => hw 0 (D.lo i 0 * D.G.R + k) (by omega)) A.1.1 A'.1.2 h1 w0
    obtain ⟨b'', hb'', y1, y2⟩ := whole (Ap_g S.G S.Fa hi 1) (fun k hk => hw 1 (D.lo i 1 * D.G.R + k) (by omega)) B.2.1 B'.2.2 h2 w0
    refine mob_mono ?_ (sW_t (Pal := Pal) (Fp := Fp) S.G S.N4 p0 p1 (show D.lo i 0 * D.G.R + a' < D.G.N by omega) (show D.lo i 1 * D.G.R + b'' < D.G.N by omega)).2.2
    rw [← tl_el (ph := ph) (sd := sd) S.G S.Fa hi ha' hb'']
    intro x hx
    obtain ⟨hx, ⟨z1, z2⟩, z3, z4⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hx, ⟨x1.trans z1, z2.trans_le x2⟩, y1.trans z3, z4.trans_le y2⟩
  · rw [e, rc_Q S.G S.Fa hi A.1.1 A'.1.2 B.2.1 B'.2.2]
    have R := ri_tem S.nq S.J S.reg S.ν hf
    have dd := dir S.nq f
    have en := ends Q f J
    have PL : ∀ j k, pl1 Q f j k = (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k : ℝ) ∧ pl2 Q f j k = (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k : ℝ) := fun j k => by cases f <;> simp [Face.temporal] at hf <;> exact ⟨rfl, rfl⟩
    have g0 : ∀ k : Fin 3, D.G.P k 0 ≤ D.G.P k (D.lo i k * D.G.R) ∧ D.G.P k (D.hi i k * D.G.R) ≤ D.G.P k D.G.N := fun k =>
      ⟨(S.G.gr k).mono (Nat.zero_le _) (mulR S.G ((l k).1.le.trans (l k).2)), (S.G.gr k).mono (mulR S.G (l k).2) le_rfl⟩
    have c1 : pl1 Q f J 0 ≤ Ap D i 0 0 ∧ Ap D i 0 (nn D i 0) ≤ pl1 Q f J (2 ^ J) := by
      rw [en.1.1, en.1.2, (PL _ _).1, (PL _ _).1]; unfold Ap; rw [nn_e (l _).1, add_zero]
      have := g0 0
      simp only [xplane, if_true, one_ne_zero, if_false]
      rw [← S.G.x1, ← S.G.x0]; exact this
    have c2 : pl2 Q f J 0 ≤ Ap D i 1 0 ∧ Ap D i 1 (nn D i 1) ≤ pl2 Q f J (2 ^ J) := by
      rw [en.2.1, en.2.2, (PL _ _).2, (PL _ _).2]; unfold Ap; rw [nn_e (l _).1, add_zero]
      have := g0 1
      simp only [xplane, if_true, one_ne_zero, if_false]
      rw [← S.G.y1, ← S.G.y0]; exact this
    obtain ⟨a', ha', x1, x2⟩ := whole R.gA (fun k hk => by have := abs_le.1 (dd.2.1.1 k hk); linarith [this.2]) (c1.1.trans A.1.1) (A'.1.2.trans c1.2) h1 w0
    obtain ⟨b'', hb'', y1, y2⟩ := whole R.gC (fun k hk => by have := abs_le.1 (dd.2.1.2 k hk); linarith [this.2]) (c2.1.trans B.2.1) (B'.2.2.trans c2.2) h2 w0
    have M' := mobQ S.nq S.J S.reg S.ν hv hf ha' hb''
    refine mob_mono ?_ M'
    rw [site_rc]; intro x hx
    obtain ⟨hx, ⟨z1, z2⟩, z3, z4⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hx, ⟨x1.trans z1, z2.trans_le x2⟩, y1.trans z3, z4.trans_le y2⟩
end
end FH.QF
#print axioms FH.QF.Sup.flx
#print axioms FH.QF.Sup.cnt
#print axioms FH.QF.Sup.mob
