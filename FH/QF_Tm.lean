/-
FH.QF_Tm: **crossing times and excluded phases** (Theorem D.14; Lemma D.13.5): windows in the palette slots away from a finite set; number of inherited actions and their distance from the time faces of `Q`; measure of the phases for which an inherited time is near a time plane of
some dyadic cube of mesh cells. No axioms, no `sorry`.
-/
import FH.QF_Xb
import FH.DX_Mesh
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
/-- the choice of the crossing times -/
theorem timesF {ι : Type} (D : Cx ι) (Pal : Palette) (hnum : ∀ κ, D.slot κ < Pal.N) (hfit : ∀ c < D.G.N, D.G.T c + Pal.lo Pal.N ≤ D.G.T (c + 1)) (A : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) (hn : 4 * δ * ((A.card : ℝ) + Fintype.card D.K + 1) ≤ Pal.len) :
    ∃ (eq : Fin (Fintype.card D.K) ≃ D.K) (a : Fin (Fintype.card D.K) → ℝ), ∀ t ∈ Set.univ.pi fun i => Set.Icc (a i) (a i + δ),
      StrictMono t ∧ D.Tim Pal (fun κ => t (eq.symm κ)) ∧ ∀ κ, ∀ y ∈ A, δ ≤ |t (eq.symm κ) - y| := by
  classical
  obtain ⟨g, g1, g2, g3⟩ := slots (fun κ : D.K => D.G.T κ.1.2.2.2 + Pal.lo (D.slot κ)) Pal.hlen A hδ hn
  obtain ⟨eq, heq⟩ := ord g fun x y hxy he => by have := g3 x y hxy; rw [he, sub_self, abs_zero] at this; linarith
  refine ⟨eq, fun i => g (eq i), fun t ht => ?_⟩
  have ht' : ∀ i, g (eq i) ≤ t i ∧ t i ≤ g (eq i) + δ := fun i => ht i (Set.mem_univ _)
  have hk : ∀ κ, g κ ≤ t (eq.symm κ) ∧ t (eq.symm κ) ≤ g κ + δ := fun κ => by have := ht' (eq.symm κ); rwa [Equiv.apply_symm_apply] at this
  refine ⟨fun i j hij => ?_, ⟨hnum, hfit, fun κ => (g1 κ).1.trans (hk κ).1, fun κ => (hk κ).2.trans (g1 κ).2⟩, fun κ b hb => ?_⟩
  · have a := heq hij; simp only at a
    have b := g3 (eq i) (eq j) fun he => hij.ne (eq.injective he)
    rw [abs_sub_comm, abs_of_pos (by linarith)] at b
    linarith [(ht' i).2, (ht' j).1]
  · have a := g2 κ b hb
    obtain ⟨k1, k2⟩ := hk κ
    rcases le_abs.1 a with a | a
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
theorem lst_x {ι : Type} (D : Cx ι) {m : ℕ} (eq : Fin m ≃ D.K) (t : Fin m → ℝ) : IsLx D (fun κ => t (eq.symm κ)) (lst t fun i => D.evK (eq i)) := by
  unfold IsLx
  rw [lst_ms]; unfold ms
  have : (Finset.univ : Finset D.K).val = (Finset.univ : Finset (Fin m)).val.map eq := by
    rw [← Finset.map_univ_equiv eq]; rfl
  rw [this, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp
/-- number of crossings and slots -/
theorem cardF {ι : Type} (D : Cx ι) {n : ℕ} (h : ∀ τ : D.TF, (D.lets (D.tt τ)).length ≤ n) : (∀ κ, D.slot κ < 2 * n) ∧ (Fintype.card D.K : ℝ) ≤ 2 * D.G.M * D.G.N ^ 2 * n := by
  constructor
  · intro κ; have a := κ.2.2; have b := h κ.1; have c := κ.1.1.2; unfold Cx.slot; omega
  · have : Fintype.card D.K ≤ 2 * D.G.M * D.G.N ^ 2 * n := by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ n fun τ _ => by rw [Fintype.card_fin]; exact h τ).trans (le_of_eq ?_)
      rw [Finset.card_univ]; simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; ring
    exact_mod_cast this
theorem lets_len {ι : Type} (D : Cx ι) {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} (FD : IsF D F) (R0 : 0 < D.G.R) {Fm : ℝ} (F0 : 0 ≤ Fm) (hb : Fb D.G.M F Fm) (h1 : Fm / D.G.R ^ 2 ≤ 1) (τ : D.TF) : (D.lets (D.tt τ)).length ≤ 5 := by
  classical
  unfold Cx.lets
  split_ifs with hs
  · have l := port_len (D.fn (D.tt τ).1 (D.tt τ).2.1 (D.tt τ).2.2.1 (D.tt τ).2.2.2) (D.bt (D.tt τ).1 (D.tt τ).2.1 (D.tt τ).2.2.1 (D.tt τ).2.2.2) true
    have d1 := fun b' (h : b' < (τ.2.2.1 : ℕ) + 1) => (divR R0 (show b' < D.G.M * D.G.R by have := τ.2.2.1.2; unfold Gd.N at this; omega)).1
    have d2 := fun b' (h : b' < (τ.2.2.2 : ℕ) + 1) => (divR R0 (show b' < D.G.M * D.G.R by have := τ.2.2.2.2; unfold Gd.N at this; omega)).1
    have r := rd_one R0 (fun i k => (F (dE τ.1) (fv τ.1 τ.2.1 i k) : ℝ)) F0 (b := τ.2.2.1) (c := τ.2.2.2) fun b' h1 c' h2 => hb _ _ τ.2.1.2.le _ (d1 b' h1) _ (d2 c' h2)
    have : |((D.fn (D.tt τ).1 (D.tt τ).2.1 (D.tt τ).2.2.1 (D.tt τ).2.2.2 : ℤ) : ℝ)| ≤ 3 := by rw [FD]; exact r.trans (by linarith)
    have n : ((D.fn (D.tt τ).1 (D.tt τ).2.1 (D.tt τ).2.2.1 (D.tt τ).2.2.2).natAbs : ℝ) ≤ ((3 : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]; exact_mod_cast this
    have n := Nat.cast_le.1 n
    omega
  · simp
section
variable {Q : Box} {κ r : ℝ} {J : ℕ} {P : Params} {Pal : Palette} {lam : Record} {v : Face → ℝ}
/-- number of inherited actions -/
theorem acts_n (h : NQ Q κ J r) (hJ : J = lastLevel P.B Q.s) (hR : Regular Pal P Q lam v) (hv : ∀ f, |v f| * r ^ 2 ≤ 1) : (lam.acts.length : ℝ) ≤ 28 * (2 ^ J) ^ 2 := by
  classical
  have one : ∀ f : Face, f.temporal = false → ((itA lam.acts f).card : ℝ) ≤ 7 * (2 ^ J) ^ 2 := fun f hf => by
    obtain ⟨R, c⟩ := ri_lat h hJ hR hf
    have e := rcix R.gA R.gC R.hp (Nat.zero_le (2 ^ J)) le_rfl (Nat.zero_le (2 ^ J)) le_rfl fun _ => (1 : ℝ)
    have a : rc (itA lam.acts f) (p1 lam.acts) (p2 lam.acts) (pl1 Q f J 0) (pl1 Q f J (2 ^ J)) (pl2 Q f J 0) (pl2 Q f J (2 ^ J)) = itA lam.acts f := by
      unfold rc; exact Finset.filter_true_of_mem fun i hi => R.hp i hi
    rw [a] at e; simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at e
    rw [e]
    calc _ ≤ ∑ b ∈ Finset.Ico 0 (2 ^ J), ∑ c ∈ Finset.Ico 0 (2 ^ J), (7:ℝ) := Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c' hc => (c b (Finset.mem_Ico.1 hb).2 c' (Finset.mem_Ico.1 hc).2).trans (by linarith [hv f])
      _ = _ := by simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; push_cast; simp; ring
  have tot : (lam.acts.length : ℝ) = ∑ f : Face, ((itA lam.acts f).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin lam.acts.length))) (t := (Finset.univ : Finset Face)) (f := fun n => (lam.acts.get n).f) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    unfold itA; exact_mod_cast this
  have zt : ∀ f : Face, f.temporal = true → (itA lam.acts f).card = 0 := fun f hf => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun n _ h' => by
    have := (foot_in hR.wf hR.half (List.get_mem lam.acts n)).1; rw [h', hf] at this; cases this)
  rw [tot]
  have u : (Finset.univ : Finset Face) = {.x1lo, .x1hi, .x2lo, .x2hi, .tlo, .thi} := by decide
  rw [u]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, zt .tlo rfl, zt .thi rfl]
  have a1 := one .x1lo rfl; have a2 := one .x1hi rfl; have a3 := one .x2lo rfl; have a4 := one .x2hi rfl
  push_cast; linarith
/-- inherited times keep the gap from the time faces -/
theorem edge (h : NQ Q κ J r) (hJ : J = lastLevel P.B Q.s) (hR : Regular Pal P Q lam v) (hfit : Pal.lo Pal.N ≤ r - 257) {b : Action} (hb : b ∈ lam.acts) : Pal.gap ≤ |b.t - Q.t0| ∧ Pal.gap ≤ |b.t - Q.t1| := by
  obtain ⟨f0, f1, f2⟩ := foot_in hR.wf hR.half hb
  obtain ⟨⟨g1, g2⟩, -⟩ := dir h b.f
  obtain ⟨e1, e2, e3⟩ := ends Q b.f J
  rw [← e1.1, ← e1.2] at f1; rw [← e2, ← e3] at f2
  obtain ⟨k1, h1, h2⟩ := g1.find f1.1 f1.2
  obtain ⟨k2, h3, h4⟩ := g2.find f2.1 f2.2
  have T := ((hR.face b.f).lat f0 ⟨b.f, J, k1, k2⟩ (by rw [← hJ]; exact mem_tilesAt_D.2 ⟨rfl, h1, h3⟩) rfl).2 b (List.mem_filter.2 ⟨hb, by
    simp only [decide_eq_true_eq, region_eq]; exact ⟨trivial, ⟨h2, h4⟩⟩⟩)
  obtain ⟨k, hk, t1, t2⟩ := T
  simp only at t1 t2
  have p : ∀ j, pl2 Q b.f J j = tplane Q J j := fun j => by generalize b.f = f at f0; cases f <;> simp [Face.temporal] at f0 <;> rfl
  have G : Gr (tplane Q J) (2 ^ J) (r - 257) := (dirT h).1
  have m0 := G.mono (Nat.zero_le k2) h3.le; have m1 := G.mono (Nat.succ_le_of_lt h3) le_rfl; have m2 := G.gap k2 h3
  have e0 : tplane Q J 0 = Q.t0 := by simp [tplane]
  have e1 : tplane Q J (2 ^ J) = Q.t1 := by simp [tplane, Box.t1]
  rw [e0] at m0; rw [e1] at m1
  have a := lo_ge Pal k; have b' := lo_mono Pal hk
  have m1 : tplane Q J (k2 + 1) ≤ Q.t1 := m1
  constructor
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)
end
/-! ### excluded phases -/
/-- index of a time plane: dyadic plane `y/2^N` between the mesh planes `x1 < x2`, not in a time face of `Q` -/
def Vd (Jm N : ℕ) (z : ℕ × ℕ × ℕ) : Prop := z.1 < z.2.1 ∧ z.2.1 ≤ 2 ^ Jm ∧ ¬ (z.1 = 0 ∧ z.2.1 = 2 ^ Jm) ∧ z.2.2 ≤ 2 ^ N ∧ ¬ (z.1 = 0 ∧ z.2.2 = 0) ∧ ¬ (z.2.1 = 2 ^ Jm ∧ z.2.2 = 2 ^ N)
def zA (Q : Box) (cP : ℝ) (m Jm N : ℕ) (z : ℕ × ℕ × ℕ) : ℝ := tA Q cP m Jm z.1 + (tA Q cP m Jm z.2.1 - tA Q cP m Jm z.1) * z.2.2 / 2 ^ N
def zB (Jm N : ℕ) (z : ℕ × ℕ × ℕ) : ℝ := tB Jm z.1 + (tB Jm z.2.1 - tB Jm z.1) * z.2.2 / 2 ^ N
def bad (Q : Box) (lam : Record) (cP : ℝ) (m Jm N : ℕ) (δ : ℝ) : Set ℝ := {θ | ∃ z, Vd Jm N z ∧ ∃ b ∈ lam.acts, |zA Q cP m Jm N z + zB Jm N z * θ - b.t| < δ}
theorem bad_m (Q : Box) (lam : Record) (cP : ℝ) (m Jm N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : volume (bad Q lam cP m Jm N δ) ≤ ENNReal.ofReal (((2 ^ Jm + 1) ^ 2 * (2 ^ N + 1) : ℝ) * lam.acts.length * (2 * δ * 2 ^ N)) := by
  classical
  let Z : Finset (ℕ × ℕ × ℕ) := (Finset.range (2 ^ Jm + 1) ×ˢ Finset.range (2 ^ Jm + 1) ×ˢ Finset.range (2 ^ N + 1)).filter (Vd Jm N)
  let e := Z.equivFin.symm
  have mz : ∀ z, Vd Jm N z → z ∈ Z := fun z hz => Finset.mem_filter.2 ⟨by
    obtain ⟨h1, h2, -, h4, -⟩ := hz; simp only [Finset.mem_product, Finset.mem_range]; omega, hz⟩
  have M := D_13_5_measure Z.card lam.acts.length (fun i => zA Q cP m Jm N (e i).1) (fun i => zB Jm N (e i).1) (fun j => (lam.acts.get j).t) 1 (2 ^ N) δ one_pos (by positivity) hδ fun i => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (Finset.mem_filter.1 (e i).2).2
    exact spd h1 h2 h3 h4 h5 h6
  refine (measure_mono fun θ hθ => ?_).trans (M.trans (ENNReal.ofReal_le_ofReal ?_))
  · obtain ⟨z, hz, b, hb, h⟩ := hθ
    obtain ⟨j, hj⟩ := List.get_of_mem hb
    refine ⟨e.symm ⟨z, mz z hz⟩, j, ?_⟩
    simp only [Equiv.apply_symm_apply]; rw [hj]; exact h
  · rw [div_one]
    have : (Z.card : ℝ) ≤ (2 ^ Jm + 1) ^ 2 * (2 ^ N + 1) := by
      have : Z.card ≤ (2 ^ Jm + 1) * ((2 ^ Jm + 1) * (2 ^ N + 1)) := (Finset.card_filter_le _ _).trans (by simp only [Finset.card_product, Finset.card_range]; exact le_rfl)
      calc (Z.card : ℝ) ≤ (((2 ^ Jm + 1) * ((2 ^ Jm + 1) * (2 ^ N + 1)) : ℕ) : ℝ) := Nat.cast_le.2 this
        _ = _ := by push_cast; ring
    gcongr
section
variable {Q : Box} {k cP θ δ g : ℝ} {qP m Jm n B : ℕ} {I : Finset Dq} {lam : Record} (h : Hm Q k cP qP m Jm n) (hθ : θ ∈ Set.Ico 0 cP) (hb : θ ∉ bad Q lam cP m Jm (Jm + n) δ)
include h hθ hb
/-- inherited times keep off the mesh planes -/
theorem off_m (δ0 : 0 < δ) : ∀ b ∈ lam.acts, b.t ∉ Sm3 (Gθ Q cP qP m Jm n θ) := fun b hb' ⟨p, ⟨p0, p1⟩, e⟩ => by
  have p1 : p < 2 ^ Jm := p1
  have M2 := h.M2
  refine hb ⟨(p, p + 1, 0), ⟨by simp, p1, by simp; omega, by simp, by simp; omega, fun hh => absurd hh.2 (pow_pos (by norm_num) _).ne⟩, b, hb', ?_⟩
  have : zA Q cP m Jm (Jm + n) (p, p + 1, 0) + zB Jm (Jm + n) (p, p + 1, 0) * θ = b.t := by
    rw [← e]; unfold Gθ zA zB; simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [GG_t, tAB]
  rw [this, sub_self, abs_zero]; exact δ0
/-- inherited times keep off the dyadic time planes of a cube -/
theorem off_q (hI : Fc3 I Jm) {q : Dq} (hq : q ∈ I) (hδ : δ ≤ g) (he : ∀ b ∈ lam.acts, g ≤ |b.t - Q.t0| ∧ g ≤ |b.t - Q.t1|) {j : ℕ} (hj : j ≤ 2 ^ ((Jm - q.1) + n)) : ∀ b ∈ lam.acts, δ ≤ |b.t - tplane (Vq Q cP qP m Jm n θ q) ((Jm - q.1) + n) j| := fun b hb' => by
  have S := h.sh hθ
  have l := hI.fam.lt q hq 2
  have jq := hI.j q hq
  have G := h.ok hθ
  have M0 : (0:ℕ) < 2 ^ Jm := by positivity
  set x1 := qlo Jm q 2
  set x2 := qhi Jm q 2
  have nb : ¬ (x1 = 0 ∧ x2 = 2 ^ Jm) := fun ⟨h1, h2⟩ => by
    have p : 0 < 2 ^ (Jm - q.1) := by positivity
    have h1 : K.ix q 2 * 2 ^ (Jm - q.1) = 0 := h1
    have h2 : (K.ix q 2 + 1) * 2 ^ (Jm - q.1) = 2 ^ Jm := h2
    have : K.ix q 2 = 0 := by rcases Nat.mul_eq_zero.1 h1 with h | h; exacts [h, absurd h p.ne']
    rw [this, zero_add, one_mul] at h2
    have := Nat.pow_right_injective (le_refl 2) h2; omega
  have et : ∀ i, (Gθ Q cP qP m Jm n θ).T (i * (Gθ Q cP qP m Jm n θ).R) = pm Q.t0 Q.t1 (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) i := fun i => by unfold Gθ; rw [GG_t]
  have t0 : (Vq Q cP qP m Jm n θ q).t0 = pm Q.t0 Q.t1 (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) x1 := et _
  have len : (Vq Q cP qP m Jm n θ q).len = pm Q.t0 Q.t1 (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) x2 - pm Q.t0 Q.t1 (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) x1 := by
    rw [← et, ← et]; exact (bx_x (ph := ⟨Q.ph.o, false, false, false⟩) (s := qs Jm m q) G (hI.fam.lt q hq)).2.2.1
  have tp : tplane (Vq Q cP qP m Jm n θ q) ((Jm - q.1) + n) j = zA Q cP m Jm (Jm + n) (x1, x2, j * 2 ^ q.1) + zB Jm (Jm + n) (x1, x2, j * 2 ^ q.1) * θ := by
    unfold zA zB; rw [← plAB]; unfold tplane; rw [t0, len]; simp only
    congr 1
    rw [show Jm + n = q.1 + ((Jm - q.1) + n) by omega, pow_add 2 q.1]; push_cast; field_simp
  have y1 : j * 2 ^ q.1 ≤ 2 ^ (Jm + n) := by
    calc _ ≤ 2 ^ ((Jm - q.1) + n) * 2 ^ q.1 := Nat.mul_le_mul_right _ hj
      _ = _ := by rw [← pow_add]; congr 1; omega
  by_cases c1 : x1 = 0 ∧ j * 2 ^ q.1 = 0
  · have : j = 0 := by rcases Nat.mul_eq_zero.1 c1.2 with h | h; exacts [h, absurd h (by positivity)]
    have e : tplane (Vq Q cP qP m Jm n θ q) ((Jm - q.1) + n) j = Q.t0 := by
      rw [this]; unfold tplane; rw [t0, c1.1]; unfold pm; simp
    rw [e]; exact hδ.trans (he b hb').1
  by_cases c2 : x2 = 2 ^ Jm ∧ j * 2 ^ q.1 = 2 ^ (Jm + n)
  · have : j = 2 ^ ((Jm - q.1) + n) := by
      have : j * 2 ^ q.1 = 2 ^ ((Jm - q.1) + n) * 2 ^ q.1 := by rw [c2.2, ← pow_add]; congr 1; omega
      exact Nat.eq_of_mul_eq_mul_right (by positivity) this
    have e : tplane (Vq Q cP qP m Jm n θ q) ((Jm - q.1) + n) j = Q.t1 := by
      have : tplane (Vq Q cP qP m Jm n θ q) ((Jm - q.1) + n) j = (Vq Q cP qP m Jm n θ q).t0 + (Vq Q cP qP m Jm n θ q).len := by rw [this]; unfold tplane; push_cast; field_simp
      rw [this, t0, len, add_sub_cancel, c2.1]; unfold pm; rw [if_neg M0.ne', if_neg (lt_irrefl _)]
    rw [e]; exact hδ.trans (he b hb').2
  · by_contra hc
    exact hb ⟨(x1, x2, j * 2 ^ q.1), ⟨l.1, l.2, nb, y1, c1, c2⟩, b, hb', by rw [← tp, abs_sub_comm]; exact not_le.1 hc⟩
end
end FH.QF
#print axioms FH.QF.timesF
#print axioms FH.QF.lst_x
#print axioms FH.QF.lets_len
#print axioms FH.QF.acts_n
#print axioms FH.QF.edge
#print axioms FH.QF.bad_m
#print axioms FH.QF.off_m
#print axioms FH.QF.off_q
