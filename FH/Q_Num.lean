/-
FH.Q_Num: the numbers of one step of Operation A: widths of the elementary tiles, anchors `<= 24 a + C(1+log s)/s`, counts within half the area, number of crossings per tile, of all crossings and of the inherited actions `O(s^2)`.
No axioms, no `sorry`.
-/
import FH.Q_Sep
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ}
/-- the elementary width `r = s/2/2^J` -/
structure Wr (P : Params) (Q : Box) (J : ℕ) (r : ℝ) : Prop where
  e : r = Q.s / 2 / 2 ^ J
  lo : (P.B : ℝ) ≤ r
  hi : r < 2 * P.B
  B8 : (8192 : ℝ) ≤ P.B
  w1 : ∀ k < 2 ^ (J + 1), |((xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) (k + 1) - xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) k : ℤ) : ℝ) - r| ≤ 5 / 32 * r
  w2 : ∀ k < 2 ^ (J + 1), |((xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) (k + 1) - xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) k : ℤ) : ℝ) - r| ≤ 5 / 32 * r
  len : 7 / 8 * r ≤ Q.len / 2 ^ (J + 1)
theorem B8 (hd : D1 P c) : (8192 : ℝ) ≤ P.B := by
  have := hd.BcP; have := hd.cPb; norm_num [b₀] at this; linarith
theorem wr_of (hd : D1 P c) (hs : 2 * (P.B : ℝ) ≤ Q.s) (hN : Near c Q) (hJ : J = lastLevel P.B (Q.s / 2)) : Wr P Q J (Q.s / 2 / 2 ^ J) := by
  have h8 := B8 hd
  have hB : 0 < P.B := by have : (0:ℝ) < P.B := by linarith
                          exact_mod_cast this
  obtain ⟨a, b⟩ := lastLevel_spec P.B (Q.s / 2) hB (by linarith)
  rw [← hJ] at a b
  have hk := kn_le hd (by linarith) (by linarith : (P.B : ℝ) ≤ Q.s)
  obtain ⟨⟨l1, l2, l3, l4⟩, h1, h2, h3⟩ := hN
  have p : (0 : ℝ) < 2 ^ J := by positivity
  have e : Q.s / 2 ^ (J + 1) = Q.s / 2 / 2 ^ J := by rw [pow_succ]; field_simp
  have key : ∀ (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ), (b₀ : ℤ) ∣ lo - o → b₀ ∣ L → |(L : ℝ) - Q.s| ≤ Kn c Q.s → ∀ k < 2 ^ (J + 1), |((xplane o up lo (lo + L) (J + 1) (k + 1) - xplane o up lo (lo + L) (J + 1) k : ℤ) : ℝ) - Q.s / 2 / 2 ^ J| ≤ 5 / 32 * (Q.s / 2 / 2 ^ J) := fun o up lo L a' b' e' k hk' => by
    have := tile_width o up lo L a' b' Q.s _ e' (J + 1) k hk'
    rw [e] at this
    refine this.le.trans ?_
    have : Kn c Q.s / 2 ^ (J + 1) ≤ Q.s / 8 / 2 ^ (J + 1) := div_le_div_of_nonneg_right hk (by positivity)
    have e3 : Q.s / 8 / 2 ^ (J + 1) = (Q.s / 2 / 2 ^ J) / 8 := by rw [← e]; ring
    rw [e3] at this; linarith
  refine ⟨rfl, a, b, h8, key _ _ _ _ l1 l3 h1, key _ _ _ _ l2 l4 h2, ?_⟩
  rw [← e, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [(abs_le.1 h3).1]) (by positivity)
variable {r : ℝ}
theorem Wr.wid (h : Wr P Q J r) : Wid Q J := by
  have a := h.lo; have b := h.B8
  constructor
  · intro k hk
    have := (abs_le.1 (h.w1 k hk)).1
    have : (16 : ℝ) ≤ ((xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) (k + 1) - xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) k : ℤ) : ℝ) := by linarith
    rw [show (16 : ℝ) = ((16 : ℤ) : ℝ) by norm_num, Int.cast_le] at this
    omega
  · intro k hk
    have := (abs_le.1 (h.w2 k hk)).1
    have : (16 : ℝ) ≤ ((xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) (k + 1) - xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) k : ℤ) : ℝ) := by linarith
    rw [show (16 : ℝ) = ((16 : ℤ) : ℝ) by norm_num, Int.cast_le] at this
    omega
theorem Wr.card (h : Wr P Q J r) (hb : Big Q) {q : MI} (h1 : q.2.1 < 2 ^ J) (h2 : q.2.2 < 2 ^ J) : 7 / 10 * r ^ 2 ≤ (mR Q J q).card ∧ ((mR Q J q).card : ℝ) ≤ 14 / 10 * r ^ 2 := by
  obtain ⟨z, L1, L2, -, -, e, e1, e2⟩ := mR_rect hb h.wid q.1.1 q.1.2 h1 h2
  have c : ((mR Q J q).card : ℝ) = (L1 : ℝ) * L2 := by
    rw [show mR Q J q = _ from e, Finset.card_product, Int.card_Ico, Int.card_Ico]
    have a : (z.1 + L1 - z.1).toNat = L1 := by omega
    have b : (z.2 + L2 - z.2).toNat = L2 := by omega
    rw [a, b]; push_cast; ring
  have a1 := abs_le.1 (h.w1 _ (ix_lt q.1.1 h1)); have a2 := abs_le.1 (h.w2 _ (ix_lt q.1.2 h2))
  rw [← e1] at a1; rw [← e2] at a2; push_cast at a1 a2
  have r0 : 0 < r := by linarith [h.lo, h.B8]
  rw [c]
  constructor <;> nlinarith
/-- anchors small enough for the palette -/
def Usm (P : Params) (u : E12 → ℝ) : Prop := ∀ e, |u e| ≤ 1 / 64 + 1 / (4 * (P.B : ℝ) ^ 2)
theorem ur (h : Wr P Q J r) {u : E12 → ℝ} (hu : Usm P u) (e : E12) : |u e * r ^ 2| ≤ r ^ 2 / 50 ∧ |u e * r ^ 2| ≤ (P.B : ℝ) ^ 2 / 16 + 1 := by
  have b := h.B8; have r0 : 0 < r := by linarith [h.lo]
  have b0 : (0:ℝ) < P.B := by linarith
  rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
  have hr : r ^ 2 ≤ 4 * (P.B : ℝ) ^ 2 := by nlinarith [h.hi]
  have q : (1 : ℝ) / (4 * (P.B : ℝ) ^ 2) ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  constructor
  · calc |u e| * r ^ 2 ≤ (1 / 64 + 1 / 1000) * r ^ 2 := by have := hu e; gcongr; linarith
      _ ≤ _ := by nlinarith [sq_nonneg r]
  · calc |u e| * r ^ 2 ≤ (1 / 64 + 1 / (4 * (P.B : ℝ) ^ 2)) * (4 * (P.B : ℝ) ^ 2) := by have := hu e; gcongr
      _ = _ := by field_simp; ring
variable {f : E12 → ℤ} {N : LE → ℕ → ℕ × ℕ → ℤ} {M : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {u : E12 → ℝ} {Y : ℝ}
theorem cnt_of (hd : D1 P c) (h : Wr P Q J r) (hb : Big Q) (D : Dat P Q lam J f N M u Y) (hu : Usm P u) : Cnt Q J (mM J M) := by
  intro q h1 h2
  obtain ⟨c1, c2⟩ := h.card hb h1 h2
  have a := D.bM q.1 J q.2 h1 h2
  rw [← h.e] at a
  have a := abs_le.1 a
  have b := abs_le.1 (ur h hu (2, q.1)).1
  have n := abs_le.1 hd.nu
  have b8 := h.B8; have r0 : 8192 ≤ r := by linarith [h.lo]
  have r2 : 8192 * 8192 ≤ r ^ 2 := by nlinarith
  have cc : (0:ℝ) ≤ (mR Q J q).card := Nat.cast_nonneg _
  have e : ((mM J M q : ℤ) : ℝ) = M q.1 J q.2 := rfl
  have e' : (mR Q J (q.1, q.2)).card = (mR Q J q).card := rfl
  rw [e'] at a
  rw [e, abs_le]
  have d1 : (P.ν - 1) * (mR Q J q).card ≤ 1 / 400 * (mR Q J q).card := by gcongr; linarith
  have d2 : -(1 / 400) * ((mR Q J q).card : ℝ) ≤ (P.ν - 1) * (mR Q J q).card := by gcongr; linarith
  constructor <;> linarith
/-- crossings of one tile -/
theorem lets_of (h : Wr P Q J r) (D : Dat P Q lam J f N M u Y) (hu : Usm P u) (b : E12 → ZMod 2) (τ : TI (2 ^ J)) : ((mkD J N b).lets τ).length ≤ P.B ^ 2 + 8 := by
  have a := D.bN τ.1 J (τ.2.1, τ.2.2) τ.2.1.2 τ.2.2.2
  rw [← h.e] at a
  have a := abs_le.1 a; have c := abs_le.1 (ur h hu (lE τ.1)).2
  have : ((N τ.1 J (τ.2.1, τ.2.2)).natAbs : ℝ) ≤ (P.B : ℝ) ^ 2 / 16 + 5 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_le]; constructor <;> linarith
  have hh : ((N τ.1 J (τ.2.1, τ.2.2)).natAbs : ℝ) ≤ ((P.B ^ 2 + 6 : ℕ) : ℝ) := by push_cast; nlinarith [sq_nonneg (P.B : ℝ)]
  have : (N τ.1 J (τ.2.1, τ.2.2)).natAbs ≤ P.B ^ 2 + 6 := by exact_mod_cast hh
  exact (port_len _ _ _).trans (by simp only [mkD]; omega)
theorem slot_of (h : Wr P Q J r) (D : Dat P Q lam J f N M u Y) (hu : Usm P u) (b : E12 → ZMod 2) (hN : 2 * (P.B ^ 2 + 16) ≤ Pal.N) (κ : (mkD J N b).K) : slot _ κ < Pal.N := by
  have := lets_of h D hu b κ.1; have a := κ.2.2; have c := κ.1.1.1.2
  unfold slot; omega
theorem cardK (h : Wr P Q J r) (D : Dat P Q lam J f N M u Y) (hu : Usm P u) (b : E12 → ZMod 2) : (Fintype.card (mkD J N b).K : ℝ) ≤ 8 * ((P.B : ℝ) ^ 2 + 8) * Q.s ^ 2 := by
  have e : Fintype.card (mkD J N b).K = ∑ τ : TI (2 ^ J), ((mkD J N b).lets τ).length := by
    rw [show Fintype.card (mkD J N b).K = Fintype.card (Σ τ : TI (2 ^ J), Fin ((mkD J N b).lets τ).length) from rfl, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun τ _ => Fintype.card_fin _
  have e2 : Fintype.card (mkD J N b).K ≤ 8 * (2 ^ J * 2 ^ J) * (P.B ^ 2 + 8) := by
    rw [e]
    refine (Finset.sum_le_sum fun τ _ => lets_of h D hu b τ).trans ?_
    rw [Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; apply le_of_eq; ring
  have b8 := h.B8; have r0 := h.lo
  have p : (0 : ℝ) < 2 ^ J := by positivity
  have hs : (2 : ℝ) ^ J ≤ Q.s := by
    have := h.e; rw [eq_div_iff p.ne'] at this; nlinarith
  have : (Fintype.card (mkD J N b).K : ℝ) ≤ ((8 * (2 ^ J * 2 ^ J) * (P.B ^ 2 + 8) : ℕ) : ℝ) := by exact_mod_cast e2
  refine this.trans ?_
  push_cast
  have : (2 : ℝ) ^ J * 2 ^ J ≤ Q.s ^ 2 := by rw [_root_.sq]; exact mul_le_mul hs hs p.le (p.le.trans hs)
  nlinarith [sq_nonneg (P.B : ℝ)]
/-- the number of inherited actions -/
theorem acts_len (h : Big Q) (hR : Rok Q lam) {X : ℝ} (hX : ∀ v : V8, ∀ g, tch v g → g.temporal = false → (KP Q lam (emb v ⟨g, 0, 0, 0⟩) : ℝ) ≤ X) : (lam.acts.length : ℝ) ≤ 16 * X := by
  classical
  have one : (0 : ℕ) < 2 ^ 0 := by norm_num
  have e : lam.acts.length = ∑ v, (inh Q lam v).length := by
    have := inh_sum h hR (fun _ => (1 : ℕ))
    simpa using this.symm
  have b : ∀ v, ((inh Q lam v).length : ℝ) ≤ 2 * X := fun v => by
    have tx : tch v (fx v) := by unfold fx; rcases f2 v.1 with h | h <;> rw [h] <;> simp [tch, h]
    have ty : tch v (fy v) := by unfold fy; rcases f2 v.2.1 with h | h <;> rw [h] <;> simp [tch, h]
    have lx : (fx v).temporal = false := by unfold fx; split_ifs <;> rfl
    have ly : (fy v).temporal = false := by unfold fy; split_ifs <;> rfl
    have : (inh Q lam v).length ≤ KP Q lam (emb v ⟨fx v, 0, 0, 0⟩) + KP Q lam (emb v ⟨fy v, 0, 0, 0⟩) := by
      unfold KP
      rw [← on_inh h hR v (T := ⟨fx v, 0, 0, 0⟩) tx one one, ← on_inh h hR v (T := ⟨fy v, 0, 0, 0⟩) ty one one]
      have gen : ∀ (l : List Action) (p q : Action → Bool), (∀ a ∈ l, p a = true ∨ q a = true) → l.length ≤ (l.filter p).length + (l.filter q).length := fun l p q => by
        induction l with
        | nil => simp
        | cons a l ih =>
          intro hh
          have := ih fun a ha => hh a (List.mem_cons_of_mem _ ha)
          simp only [List.filter_cons, List.length_cons]
          rcases hh a List.mem_cons_self with g | g <;> rw [if_pos g] <;> split_ifs <;> simp only [List.length_cons] <;> omega
      refine gen _ _ _ fun a ha => ?_
      have h1 := inh_face h hR v ha
      obtain ⟨g1, g2⟩ := mem_inh.1 ha
      have h2 := hR.tem g1
      have h3 := ((inB_iff h hR g1 v).1 g2).2
      have : a.f = fx v ∨ a.f = fy v := by
        revert h1 h2; unfold fx fy tch
        cases a.f <;> intro h1 h2 <;> simp [Face.temporal] at h2 <;> simp [h1]
      rcases this with g | g
      · exact .inl (decide_eq_true ⟨g, g ▸ h3⟩)
      · exact .inr (decide_eq_true ⟨g, g ▸ h3⟩)
    have g : ((inh Q lam v).length : ℝ) ≤ (KP Q lam (emb v ⟨fx v, 0, 0, 0⟩) : ℝ) + KP Q lam (emb v ⟨fy v, 0, 0, 0⟩) := by exact_mod_cast this
    linarith [hX v _ tx lx, hX v _ ty ly]
  rw [e]; push_cast
  refine (Finset.sum_le_sum fun v _ => b v).trans ?_
  rw [Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith
/-- `1 + log s ≤ 2 √s` -/
theorem log_sqrt {s : ℝ} (hs : 0 < s) : 1 + Real.log s ≤ 2 * √s := by
  have h : 0 < √s := Real.sqrt_pos.2 hs
  have := Real.log_le_sub_one_of_pos h
  rw [Real.log_sqrt hs.le] at this; linarith
theorem small_log {C X s : ℝ} (hC : 0 ≤ C) (hX : 0 < X) (hs : 0 < s) (h : (2 * C / X) ^ 2 ≤ s) : C * (1 + Real.log s) / s ≤ X := by
  have h0 : 0 < √s := Real.sqrt_pos.2 hs
  have h1 : 2 * C / X ≤ √s := Real.le_sqrt_of_sq_le h
  rw [div_le_iff₀ hX] at h1
  rw [div_le_iff₀ hs]
  calc C * (1 + Real.log s) ≤ C * (2 * √s) := by gcongr; exact log_sqrt hs
    _ = (2 * C) * √s := by ring
    _ ≤ (√s * X) * √s := by gcongr
    _ = X * s := by rw [mul_comm (√s), mul_assoc, Real.mul_self_sqrt hs.le]
/-- the volume of the box -/
theorem vol_sum (h : Big Q) : ∑ v, (ch Q v).vol = Q.vol := by
  have a := fun v => ch_X1 h v; have b := fun v => ch_X2 h v
  have l1 : ∀ v : V8, ((ch Q v).L1 : ℝ) = px Q (v.1 + 1) - px Q v.1 := fun v => by
    have := a v; rw [ch_x1] at this; have : ((ch Q v).L1 : ℤ) = px Q (v.1 + 1) - px Q v.1 := by omega
    exact_mod_cast this
  have l2 : ∀ v : V8, ((ch Q v).L2 : ℝ) = py Q (v.2.1 + 1) - py Q v.2.1 := fun v => by
    have := b v; rw [ch_x2] at this; have : ((ch Q v).L2 : ℤ) = py Q (v.2.1 + 1) - py Q v.2.1 := by omega
    exact_mod_cast this
  have q0 := px0 Q; have q2 := px2 Q; have p0 := py0 Q; have p2 := py2 Q
  have q0 : (px Q 0 : ℝ) = Q.x1 := by exact_mod_cast q0
  have p0 : (py Q 0 : ℝ) = Q.x2 := by exact_mod_cast p0
  have q2 : (px Q 2 : ℝ) = Q.x1 + Q.L1 := by exact_mod_cast q2
  have p2 : (py Q 2 : ℝ) = Q.x2 + Q.L2 := by exact_mod_cast p2
  unfold Box.vol
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, l1, l2, ch_len]
  simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two, q0, q2, p0, p2]; ring
theorem bd_sum (hd : D1 P c) (hk : KOk P c c.k₀) (h : Big Q) (hN : Near c Q) (hs : 2 * (P.B : ℝ) ≤ Q.s) : ((∑ v, (bdC (ch Q v)).card : ℕ) : ℝ) ≤ 144 * Q.s ^ 2 := by
  have b8 := B8 hd
  have one : ∀ v : V8, ((bdC (ch Q v)).card : ℝ) ≤ 18 * Q.s ^ 2 := fun v => by
    have hn := near_ch hd hk h hN v
    have hc := ch_s (Q := Q) v
    have hkn := kn_le (Q := ch Q v) hd
    obtain ⟨-, h1, h2, h3⟩ := hn
    have kb : Kn c (ch Q v).s ≤ (ch Q v).s := by
      unfold Kn; refine (min_le_right _ _).trans ?_
      have := hd.BcP; rw [hc]; linarith
    have a1 := (abs_le.1 h1).2; have a2 := (abs_le.1 h2).2; have a3 := (abs_le.1 h3).2
    have a4 := (abs_le.1 h3).1
    rw [hc] at a1 a2 a3 kb a4
    have kk : Kn c (Q.s / 2) ≤ Q.s / 2 - 1 := by
      unfold Kn; refine (min_le_right _ _).trans ?_
      have := hd.BcP; linarith
    refine (bdC_card (by linarith)).trans ?_
    unfold FH.B.bArea
    have c1 : (0:ℝ) ≤ (ch Q v).L1 := Nat.cast_nonneg _; have c2 : (0:ℝ) ≤ (ch Q v).L2 := Nat.cast_nonneg _
    have c3 := (ch Q v).hlen.le
    have s1 : ((ch Q v).L1 : ℝ) ≤ Q.s := by linarith
    have s2 : ((ch Q v).L2 : ℝ) ≤ Q.s := by linarith
    have s3 : (ch Q v).len ≤ Q.s := by linarith
    have s0 : 0 ≤ Q.s := by linarith
    calc 3 * (2 * (((ch Q v).L1 : ℝ) * (ch Q v).L2 + ((ch Q v).L1 + (ch Q v).L2) * (ch Q v).len)) ≤ 3 * (2 * (Q.s * Q.s + (Q.s + Q.s) * Q.s)) := by gcongr
      _ = _ := by ring
  push_cast
  refine (Finset.sum_le_sum fun v _ => one v).trans ?_
  rw [Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith
end FH.QG
