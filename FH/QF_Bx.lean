/-
FH.QF_Bx: **the data of a box of the division read on rectangles of its faces**: on a face inside `Q` the ports of the elementary tiles, on a face in a face of `Q` the inherited data; on time faces the seam word or the inherited word. Bounds for flux and count (Lemma D.13.4). No axioms, no `sorry`.
-/
import FH.QF_Out
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
variable {ι : Type} {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {s : D.K → ℝ} {lam : Record} {W : ℝ → Word} {L : List Ev}
theorem tpl (V : Box) (j k : ℕ) (h : k ≤ 2 ^ j) : tplane V 0 0 ≤ tplane V j k ∧ tplane V j k ≤ tplane V 0 1 := by
  have H := halving_t V
  rw [← H.zero j, ← H.last j]; exact ⟨H.monotone j (Nat.zero_le _), H.monotone j h⟩
theorem xpl {o : ℤ} {up : Bool} {lo : ℤ} {L : ℕ} (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : b₀ ∣ L) (j k : ℕ) (h : k ≤ 2 ^ j) : (xplane o up lo (lo + L) 0 0 : ℝ) ≤ xplane o up lo (lo + L) j k ∧ (xplane o up lo (lo + L) j k : ℝ) ≤ xplane o up lo (lo + L) 0 1 := by
  have H := halving_x o up lo L h1 h2
  rw [← H.zero j, ← H.last j]; exact ⟨H.monotone j (Nat.zero_le _), H.monotone j h⟩
theorem plb {V : Box} (h : V.OnLattice) (f : Face) (j k : ℕ) (hk : k ≤ 2 ^ j) : (pl1 V f 0 0 ≤ pl1 V f j k ∧ pl1 V f j k ≤ pl1 V f 0 1) ∧ pl2 V f 0 0 ≤ pl2 V f j k ∧ pl2 V f j k ≤ pl2 V f 0 1 := by
  obtain ⟨l1, l2, l3, l4⟩ := h
  have a := xpl (up := V.ph.up1) l1 l3 j k hk; have b := xpl (up := V.ph.up2) l2 l4 j k hk; have t := tpl V j k hk
  cases f <;> simp only [pl1, pl2] <;> first | exact ⟨b, t⟩ | exact ⟨a, t⟩ | exact ⟨a, b⟩
theorem pls {V : Box} (h : V.OnLattice) (f : Face) (j k : ℕ) : pl1 V f j k ≤ pl1 V f j (k + 1) ∧ pl2 V f j k ≤ pl2 V f j (k + 1) := by
  obtain ⟨l1, l2, l3, l4⟩ := h
  have a := (halving_x _ V.ph.up1 _ _ l1 l3).mono j k; have b := (halving_x _ V.ph.up2 _ _ l2 l4).mono j k; have t := (halving_t V).mono j k
  cases f <;> simp only [pl1, pl2] <;> first | exact ⟨b, t⟩ | exact ⟨a, t⟩ | exact ⟨a, b⟩
/-- corners of the faces of a box -/
theorem corL (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) {i : ι} (hi : i ∈ D.I) (d j : Fin 2) :
    (pl1 (D.V ph sd i) (QG.Fc d j) 0 0 = Ap D i (dE (ot d)) 0 ∧ pl1 (D.V ph sd i) (QG.Fc d j) 0 1 = Ap D i (dE (ot d)) (nn D i (dE (ot d)))) ∧ pl2 (D.V ph sd i) (QG.Fc d j) 0 0 = Ap D i 2 0 ∧ pl2 (D.V ph sd i) (QG.Fc d j) 0 1 = Ap D i 2 (nn D i 2) := by
  have l := hF.lt i hi
  obtain ⟨a, b, c, e⟩ := bx_x (ph := ph) (s := sd i) hG l
  unfold Ap; rw [nn_e (l _).1, nn_e (l _).1, add_zero, add_zero]
  have T0 : tplane (D.V ph sd i) 0 0 = D.G.P 2 (D.lo i 2 * D.G.R) := by unfold tplane; simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]; rfl
  have T1 : tplane (D.V ph sd i) 0 1 = D.G.P 2 (D.hi i 2 * D.G.R) := by
    unfold tplane; simp only [Nat.cast_one, mul_one, pow_zero, div_one]; exact e
  rcases f2 d with rfl | rfl <;> rcases f2 j with rfl | rfl <;> simp only [QG.Fc, pl1, pl2, xplane, if_true, one_ne_zero, if_false, T0, T1, ot, dE, and_true] <;>
    first | exact ⟨rfl, congrArg (Int.cast : ℤ → ℝ) b⟩ | exact ⟨rfl, congrArg (Int.cast : ℤ → ℝ) a⟩
theorem corT (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) {i : ι} (hi : i ∈ D.I) {f : Face} (hf : f.temporal = true) :
    (pl1 (D.V ph sd i) f 0 0 = Ap D i 0 0 ∧ pl1 (D.V ph sd i) f 0 1 = Ap D i 0 (nn D i 0)) ∧ pl2 (D.V ph sd i) f 0 0 = Ap D i 1 0 ∧ pl2 (D.V ph sd i) f 0 1 = Ap D i 1 (nn D i 1) := by
  have l := hF.lt i hi
  obtain ⟨a, b, c, e⟩ := bx_x (ph := ph) (s := sd i) hG l
  unfold Ap; rw [nn_e (l _).1, nn_e (l _).1, add_zero, add_zero]
  cases f <;> simp [Face.temporal] at hf <;> simp only [pl1, pl2, xplane, if_true, one_ne_zero, if_false] <;> exact ⟨⟨rfl, congrArg (Int.cast : ℤ → ℝ) a⟩, rfl, congrArg (Int.cast : ℤ → ℝ) b⟩
open Classical in
/-- **internal lateral face** -/
theorem on_inn (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) (hL : IsLx D s L) (hR : Ro Q lam (Sm3 D.G)) {i : ι} (hi : i ∈ D.I) {d j : Fin 2} (hp : Inn D i d j) {B : Type*} [AddCommMonoid B] (g : Action → B) (jj a b : ℕ) :
    ((onTile (D.V ph sd i) (rr D ph sd lam W L i) ⟨QG.Fc d j, jj, a, b⟩).map g).sum =
      ∑ κ ∈ rc (KK D i d j) (pos D) s (pl1 (D.V ph sd i) (QG.Fc d j) jj a) (pl1 (D.V ph sd i) (QG.Fc d j) jj (a + 1)) (pl2 (D.V ph sd i) (QG.Fc d j) jj b) (pl2 (D.V ph sd i) (QG.Fc d j) jj (b + 1)), g (D.aK s j κ) := by
  have h1 := hv_face (ph := ph) (sd := sd) hG hF hT hL hi d j fun x => x ∈ (⟨QG.Fc d j, jj, a, b⟩ : Tile).region (D.V ph sd i)
  have h2 := msum _ _ g h1
  have z : (lam.acts.filter fun a => inB (D.V ph sd i) a).filter (fun a' => a'.f = QG.Fc d j ∧ a'.foot ∈ (⟨QG.Fc d j, jj, a, b⟩ : Tile).region (D.V ph sd i)) = [] := List.filter_eq_nil_iff.2 fun a' ha' => by
    simp only [decide_eq_true_eq]; rintro ⟨hf, -⟩
    obtain ⟨m, hb⟩ := List.mem_filter.1 ha'
    have := ((inh_iff hG hF hR m hf hi).1 (of_decide_eq_true hb)).1
    have q := hp.1; have q' := hp.2; rw [this] at q q'; unfold ep at q q'; split_ifs at q q' <;> omega
  unfold onTile rr recP
  simp only
  rw [List.filter_append, z, List.nil_append]
  refine Eq.trans ?_ (h2.trans (Finset.sum_congr ?_ fun _ _ => rfl))
  · rfl
  · ext κ; simp only [rc, Finset.mem_filter, region_eq, Set.mem_prod, Set.mem_Ico]
open Classical in
/-- **lateral face in a face of `Q`** -/
theorem on_out (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) (hL : IsLx D s L) (hR : Ro Q lam (Sm3 D.G)) {i : ι} (hi : i ∈ D.I) (hO : (D.V ph sd i).OnLattice) {d j : Fin 2} (hp : ¬ Inn D i d j) {B : Type*} [AddCommMonoid B] (g : Action → B) {jj a b : ℕ} (ha : a < 2 ^ jj) (hb : b < 2 ^ jj) :
    ((onTile (D.V ph sd i) (rr D ph sd lam W L i) ⟨QG.Fc d j, jj, a, b⟩).map g).sum =
      ∑ n ∈ rc (itA lam.acts (QG.Fc d j)) (p1 lam.acts) (p2 lam.acts) (pl1 (D.V ph sd i) (QG.Fc d j) jj a) (pl1 (D.V ph sd i) (QG.Fc d j) jj (a + 1)) (pl2 (D.V ph sd i) (QG.Fc d j) jj b) (pl2 (D.V ph sd i) (QG.Fc d j) jj (b + 1)), g (lam.acts.get n) := by
  have pe : fp D i d j = ep D.G.M j := by
    have ll := hF.lt i hi (dE d); unfold Inn at hp; unfold fp at hp ⊢; unfold ep
    split_ifs at hp ⊢ <;> omega
  have zK : KK D i d j = ∅ := Finset.eq_empty_of_forall_notMem fun κ hκ => hp (by
    have := KK_p hi hκ; have h := (Cx.sepK κ).1; unfold Inn; rw [← this]; exact ⟨h.1, h.2.1⟩)
  have h1 := hv_face (ph := ph) (sd := sd) hG hF hT hL hi d j fun x => x ∈ (⟨QG.Fc d j, jj, a, b⟩ : Tile).region (D.V ph sd i)
  rw [zK, Finset.filter_empty, Finset.sum_empty] at h1
  have z : (hv (D.V ph sd i) L).filter (fun a' => a'.f = QG.Fc d j ∧ a'.foot ∈ (⟨QG.Fc d j, jj, a, b⟩ : Tile).region (D.V ph sd i)) = [] := Multiset.coe_eq_zero _ |>.1 h1
  have A := plb hO (QG.Fc d j) jj a ha.le; have A' := plb hO (QG.Fc d j) jj (a + 1) ha
  have B' := plb hO (QG.Fc d j) jj b hb.le; have B'' := plb hO (QG.Fc d j) jj (b + 1) hb
  have C := corL (ph := ph) (sd := sd) hG hF hi d j
  rw [C.1.1, C.1.2, C.2.1, C.2.2] at A A' B' B''
  unfold onTile rr recP
  simp only
  rw [List.filter_append, z, List.append_nil, List.filter_filter]
  refine Eq.trans ?_ ((lsum lam.acts (fun a' => a'.f = QG.Fc d j ∧ a'.foot ∈ (⟨QG.Fc d j, jj, a, b⟩ : Tile).region (D.V ph sd i)) g).trans (Finset.sum_congr ?_ fun _ _ => rfl))
  · congr 2; refine List.filter_congr fun a' ha' => ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun h => h.1, fun h => ⟨h, (inh_iff hG hF hR ha' h.1 hi).2 ⟨pe, ?_⟩⟩⟩
    have := h.2; rw [region_eq] at this
    obtain ⟨⟨r1, r2⟩, r3, r4⟩ := this
    exact ⟨⟨A.1.1.trans r1, r2.trans_le A'.1.2⟩, B'.2.1.trans r3, r4.trans_le B''.2.2⟩
  · ext n; simp only [rc, itA, p1, p2, Finset.mem_filter, Finset.mem_univ, true_and, region_eq, Set.mem_prod, Set.mem_Ico]
/-! ### bounds on internal faces -/
/-- index rectangles of rounded prefix sums -/
theorem rd_bd {R : ℕ} (hR : 0 < R) (u : ℕ → ℕ → ℝ) {Fm : ℝ} (F0 : 0 ≤ Fm) {b1 b2 c1 c2 : ℕ} (hb : b1 ≤ b2) (hc : c1 ≤ c2) (h : ∀ b < b2, ∀ c < c2, |u (b / R) (c / R)| ≤ Fm) :
    |mx (gz R u) b1 b2 c1 c2| ≤ Fm / R ^ 2 * ((b2 - b1 : ℕ) * (c2 - c1 : ℕ)) := by
  have : mx (gz R u) b1 b2 c1 c2 = ∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, u (b / R) (c / R) / R ^ 2 := mx_pre (fun b c => u (b / R) (c / R) / R ^ 2) hb hc
  rw [this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ b ∈ Finset.Ico b1 b2, ∀ c ∈ Finset.Ico c1 c2, |u (b / R) (c / R) / (R:ℝ) ^ 2| ≤ Fm / R ^ 2 := fun b hb c hc => by
    rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ (R:ℝ) ^ 2 by positivity)]; gcongr; exact h b (Finset.mem_Ico.1 hb).2 c (Finset.mem_Ico.1 hc).2
  refine (Finset.sum_le_sum fun b hb => Finset.sum_le_card_nsmul _ _ _ fun c hc => this b hb c hc).trans ?_
  rw [Finset.sum_const]; simp only [Nat.card_Ico, nsmul_eq_mul]; exact le_of_eq (by ring)
theorem rd_one {R : ℕ} (hR : 0 < R) (u : ℕ → ℕ → ℝ) {Fm : ℝ} (F0 : 0 ≤ Fm) {b c : ℕ} (h : ∀ b' < b + 1, ∀ c' < c + 1, |u (b' / R) (c' / R)| ≤ Fm) : |(rd (gz R u) b c : ℝ)| ≤ Fm / R ^ 2 + 2 := by
  have a := mx_round (gz R u) b (b + 1) c (c + 1)
  have b' := rd_bd hR u F0 (Nat.le_succ b) (Nat.le_succ c) h
  rw [show b.succ - b = 1 by omega, show c.succ - c = 1 by omega, Nat.cast_one, mul_one, mul_one] at b'
  have := abs_sub_abs_le_abs_sub ((mx (fun b c => round (gz R u b c)) b (b + 1) c (c + 1) : ℤ) : ℝ) (mx (gz R u) b (b + 1) c (c + 1))
  unfold rd; simp only [Nat.succ_eq_add_one] at *; linarith
section inn
variable {F : Fin 3 → N3 → ℤ}
/-- bound of the mesh integers -/
def Fb (M : ℕ) (F : Fin 3 → N3 → ℤ) (Fm : ℝ) : Prop := ∀ d : Fin 2, ∀ p ≤ M, ∀ b < M, ∀ c < M, |(F (dE d) (fv d p b c) : ℝ)| ≤ Fm
theorem let1 {F : ℤ} {π : Bool} {l : Letter × Letter} (hl : l ∈ portLetters F π true) : |l.2.n - l.1.n| ≤ 1 := by
  unfold portLetters at hl
  rcases List.mem_append.1 hl with hl | hl
  · have := (List.mem_replicate.1 hl).2; split_ifs at this <;> rw [this] <;> norm_num [Letter.n]
  · cases π <;> simp at hl; rcases hl with hl | hl <;> rw [hl] <;> norm_num [Letter.n]
theorem dn1 (j : Fin 2) (κ : D.K) : |(-((D.aK s j κ).u.dn) : ℝ)| ≤ 1 := by
  have := let1 (Cx.ltm κ)
  have e : |(D.aK s j κ).u.dn| = |((D.lt κ).2.n - (D.lt κ).1.n : ℤ)| := by
    show |(sw j (D.lt κ)).2.n - (sw j (D.lt κ)).1.n| = _
    rcases f2 j with rfl | rfl
    · rfl
    · simp only [sw, one_ne_zero, if_false, Prod.fst_swap, Prod.snd_swap]; exact abs_sub_comm _ _
  rw [abs_neg]; rw [← e] at this; exact_mod_cast this
/-- tables of the ports -/
def IsF (D : Cx ι) (F : Fin 3 → N3 → ℤ) : Prop := ∀ d p b c, D.fn d p b c = fnF D.G.R F d p b c
def uu (D : Cx ι) (F : Fin 3 → N3 → ℤ) (i : ι) (d j : Fin 2) (a b : ℕ) : ℝ := (F (dE d) (fv d (fp D i d j) a b) : ℝ)
section
variable (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hD : IsF D F) {i : ι} (hi : i ∈ D.I) {d j : Fin 2} (hp : Inn D i d j) {Fm : ℝ} (F0 : 0 ≤ Fm) (hb : Fb D.G.M F Fm)
include hG hF hD hi hp F0 hb
theorem uB : ∀ b < D.G.N, ∀ c < D.G.N, |uu D F i d j (b / D.G.R) (c / D.G.R)| ≤ Fm := fun b hb' c hc => hb d _ hp.2.le _ (divR hG.R0 hb').1 _ (divR hG.R0 hc).1
theorem ln {b c : ℕ} (hb' : b < nn D i (dE (ot d))) (hc : c < nn D i 2) : ((portLetters (D.fn d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) (D.bt d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) true).length : ℝ) ≤ Fm / D.G.R ^ 2 + 4 := by
  have l := hF.lt i hi
  have e1 := nn_e (D := D) (l (dE (ot d))).1; have e2 := nn_e (D := D) (l 2).1
  have m1 := mulR hG (l (dE (ot d))).2; have m2 := mulR hG (l 2).2
  have a := port_len (D.fn d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) (D.bt d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) true
  have b' : |(rd (gz D.G.R (uu D F i d j)) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c) : ℝ)| ≤ Fm / D.G.R ^ 2 + 2 := rd_one hG.R0 _ F0 fun b' hb'' c' hc' => uB hG hF hD hi hp F0 hb b' (by omega) c' (by omega)
  have n : (((D.fn d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)).natAbs : ℕ) : ℝ) = |(rd (gz D.G.R (uu D F i d j)) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c) : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs, hD]; rfl
  have := (Nat.cast_le (α := ℝ)).2 a
  rw [Nat.cast_add, n] at this; push_cast at this; linarith
theorem inn_bd (hT : D.Tim Pal s) {α β γ δ : ℝ} (hab : α ≤ β) (hcd : γ ≤ δ) {n m : ℝ} (hn : (β - α) / ℓ + 2 ≤ n) (hm : (δ - γ) / ℓ + 2 ≤ m) :
    |∑ κ ∈ rc (KK D i d j) (pos D) s α β γ δ, (-((D.aK s j κ).u.dn) : ℝ)| ≤ Fm / D.G.R ^ 2 * (n * m) + (2 + 2 * (Fm / D.G.R ^ 2 + 4)) * (1 + n + m) ∧
      ((rc (KK D i d j) (pos D) s α β γ δ).card : ℝ) ≤ (Fm / D.G.R ^ 2 + 4) * (n * m) := by
  classical
  have l := hF.lt i hi
  have e1 := nn_e (D := D) (l (dE (ot d))).1; have e2 := nn_e (D := D) (l 2).1
  have m1 := mulR hG (l (dE (ot d))).2; have m2 := mulR hG (l 2).2
  have K0 : 0 ≤ Fm / (D.G.R:ℝ) ^ 2 + 4 := by positivity
  have ct : ∀ b < nn D i (dE (ot d)), ∀ c < nn D i 2, ((tl (KK D i d j) (pos D) s (Ap D i (dE (ot d))) (Ap D i 2) b c).card : ℝ) ≤ Fm / D.G.R ^ 2 + 4 := fun b hb' c hc => by
    have := tl_sum hG hF hT hi hp hb' hc (fun _ => (1 : ℕ)) (fun _ => 1) fun _ => rfl
    simp only [Finset.sum_const, smul_eq_mul, mul_one, List.map_const', List.sum_replicate] at this
    rw [this]; exact ln hG hF hD hi hp F0 hb hb' hc
  have g1 := Ap_g hG hF hi (dE (ot d)); have g2 := Ap_g hG hF hi 2
  refine ⟨rect_bd g1 g2 (fun κ hκ => KK_in hG hF hT hi hκ) (fun b hb' c hc => ?_) K0 (U := Fm / D.G.R ^ 2) (E := 2) (by positivity) (by norm_num) (fun b1 b2 c1 c2 h1 h2 h3 h4 => ?_) hab hcd hn hm, rect_cnt g1 g2 (fun κ hκ => KK_in hG hF hT hi hκ) ct K0 hab hcd hn hm⟩
  · exact (Finset.sum_le_card_nsmul _ _ 1 fun κ _ => dn1 j κ).trans (by rw [nsmul_eq_mul, mul_one]; exact ct b hb' c hc)
  · set o1 := D.lo i (dE (ot d)) * D.G.R with ho1
    set o2 := D.lo i 2 * D.G.R with ho2
    have t : ∀ b ∈ Finset.Ico b1 b2, ∀ c ∈ Finset.Ico c1 c2, ∑ κ ∈ tl (KK D i d j) (pos D) s (Ap D i (dE (ot d))) (Ap D i 2) b c, (-((D.aK s j κ).u.dn) : ℝ) = ((sg j : ℤ) : ℝ) * (rd (gz D.G.R (uu D F i d j)) (o1 + b) (o2 + c) : ℝ) := fun b hb' c hc => by
      rw [Finset.mem_Ico] at hb' hc
      have := tl_sum hG hF hT hi hp (hb'.2.trans_le h2) (hc.2.trans_le h4) (fun κ => (D.aK s j κ).u.dn) (fun l => (sw j l).2.n - (sw j l).1.n) fun _ => rfl
      rw [sg_e Letter.n] at this
      have q := port_dn (D.fn d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) (D.bt d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) true
      unfold dnL at q; rw [q, hD] at this
      rw [Finset.sum_neg_distrib, ← Int.cast_sum, this, smul_eq_mul]
      have z : fnF D.G.R F d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c) = rd (gz D.G.R (uu D F i d j)) (o1 + b) (o2 + c) := rfl
      rw [z]; push_cast; ring
    rw [Finset.sum_congr rfl fun b hb' => Finset.sum_congr rfl fun c hc => t b hb' c hc]
    simp only [← Finset.mul_sum]
    have sgn : |((sg j : ℤ) : ℝ)| = 1 := by rcases f2 j with rfl | rfl <;> simp [sg]
    rw [abs_mul, sgn, one_mul]
    have e : ∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, (rd (gz D.G.R (uu D F i d j)) (o1 + b) (o2 + c) : ℝ) = ((mx (fun b c => round (gz D.G.R (uu D F i d j) b c)) (o1 + b1) (o1 + b2) (o2 + c1) (o2 + c2) : ℤ) : ℝ) := by
      rw [← rd_sum _ (by omega) (by omega)]; push_cast
      simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_left, Nat.add_assoc]
    rw [e]
    have a := mx_round (gz D.G.R (uu D F i d j)) (o1 + b1) (o1 + b2) (o2 + c1) (o2 + c2)
    have b' := rd_bd hG.R0 (uu D F i d j) F0 (show o1 + b1 ≤ o1 + b2 by omega) (show o2 + c1 ≤ o2 + c2 by omega) fun b' hb'' c' hc' => uB hG hF hD hi hp F0 hb b' (by omega) c' (by omega)
    rw [Nat.add_sub_add_left, Nat.add_sub_add_left] at b'
    have := abs_sub_abs_le_abs_sub ((mx (fun b c => round (gz D.G.R (uu D F i d j) b c)) (o1 + b1) (o1 + b2) (o2 + c1) (o2 + c2) : ℤ) : ℝ) (mx (gz D.G.R (uu D F i d j)) (o1 + b1) (o1 + b2) (o2 + c1) (o2 + c2))
    have p1 : (0:ℝ) ≤ ((b2 - b1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have p2 : (0:ℝ) ≤ ((c2 - c1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
end
end inn
end FH.QF
#print axioms FH.QF.on_inn
#print axioms FH.QF.on_out
#print axioms FH.QF.inn_bd
