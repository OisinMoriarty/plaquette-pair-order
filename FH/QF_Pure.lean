/-
FH.QF_Pure: **the ports of a pure cube** (Theorem D.14, Construction, input of Operation B). A cube of `2^e` inner mesh cells whose elementary planes are those of the grid has standard ports on its own grid; on every mesh tile of its faces the fluxes of the
dyadic subtiles have one anchor up to 4. No axioms, no `sorry`.
-/
import FH.QF_Exc
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
/-- axes of a face -/
def ax1 : Face → Fin 3 | .x1lo | .x1hi => 1 | _ => 0
def ax2 : Face → Fin 3 | .tlo | .thi => 1 | _ => 2
theorem ax_l (d j : Fin 2) : ax1 (QG.Fc d j) = dE (ot d) ∧ ax2 (QG.Fc d j) = 2 := by rcases f2 d with rfl | rfl <;> rcases f2 j with rfl | rfl <;> exact ⟨rfl, rfl⟩
theorem ax_t {f : Face} (h : f.temporal = true) : ax1 f = 0 ∧ ax2 f = 1 := by cases f <;> simp [Face.temporal] at h <;> exact ⟨rfl, rfl⟩
section
variable {ι : Type} {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {s : D.K → ℝ} {lam : Record} {W : ℝ → Word} {L : List Ev} {P : Params} {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {v : Face → ℝ} {κ r : ℝ} {J : ℕ}
/-- the grid of the box is the elementary grid; `N` last level -/
structure Own (D : Cx ι) (ph : Phase) (sd : ι → ℝ) (i : ι) (N : ℕ) : Prop where
  nn' : ∀ k, nn D i k = 2 ^ N
  pl : ∀ f, ∀ jj ≤ N, ∀ k ≤ 2 ^ jj, pl1 (D.V ph sd i) f jj k = Ap D i (ax1 f) (k * 2 ^ (N - jj)) ∧ pl2 (D.V ph sd i) f jj k = Ap D i (ax2 f) (k * 2 ^ (N - jj))
/-- from the last level to all levels -/
theorem own_of {i : ι} {N : ℕ} (hO : (D.V ph sd i).OnLattice) (nn : ∀ k, nn D i k = 2 ^ N) (h : ∀ f, ∀ k ≤ 2 ^ N, pl1 (D.V ph sd i) f N k = Ap D i (ax1 f) k ∧ pl2 (D.V ph sd i) f N k = Ap D i (ax2 f) k) : Own D ph sd i N := by
  refine ⟨nn, fun f jj hj k hk => ?_⟩
  obtain ⟨l1, l2, l3, l4⟩ := hO
  have X := halving_x _ (D.V ph sd i).ph.up1 _ _ l1 l3; have Y := halving_x _ (D.V ph sd i).ph.up2 _ _ l2 l4; have T := halving_t (D.V ph sd i)
  have ev : ∀ {p : ℕ → ℕ → ℝ}, Halving p → ∀ m, p (jj + m) (k * 2 ^ m) = p jj k := fun {p} H m => by
    induction m with
    | zero => simp
    | succ m ih => rw [← ih, ← H.even (jj + m)]; congr 1; rw [pow_succ]; ring
  have e1 : ∀ m, pl1 (D.V ph sd i) f (jj + m) (k * 2 ^ m) = pl1 (D.V ph sd i) f jj k := fun m => by cases f <;> first | exact ev X m | exact ev Y m
  have e2 : ∀ m, pl2 (D.V ph sd i) f (jj + m) (k * 2 ^ m) = pl2 (D.V ph sd i) f jj k := fun m => by cases f <;> first | exact ev T m | exact ev Y m
  have b : k * 2 ^ (N - jj) ≤ 2 ^ N := by
    calc _ ≤ 2 ^ jj * 2 ^ (N - jj) := Nat.mul_le_mul_right _ hk
      _ = _ := by rw [← pow_add]; congr 1; omega
  have := h f _ b
  rw [← e1 (N - jj), ← e2 (N - jj), Nat.add_sub_cancel' hj]; exact this
variable (S : Sup Pal P D Q ℓ ph sd s lam W L F Fp v κ r J) {i : ι} (hi : i ∈ D.I) {N : ℕ} (O : Own D ph sd i N)
include S hi O
/-- standard lateral ports -/
theorem Own.lat {d j : Fin 2} (hp : Inn D i d j) {a b : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N) : StdLateral Pal (D.V ph sd i) (rr D ph sd lam W L i) ⟨QG.Fc d j, N, a, b⟩ := by
  classical
  have P1 := O.pl (QG.Fc d j) N le_rfl
  have ex := ax_l d j
  rw [ex.1, ex.2] at P1
  simp only [Nat.sub_self, pow_zero, mul_one] at P1
  have na : a < FH.QF.nn D i (dE (ot d)) := by rw [O.nn']; exact ha
  have nb : b < FH.QF.nn D i 2 := by rw [O.nn']; exact hb
  constructor
  · have h1 := on_inn (ph := ph) (sd := sd) (W := W) S.G S.Fa S.T S.L S.R hi hp (fun a : Action => ({(a.u.a, a.u.a')} : Multiset (Letter × Letter))) N a b
    rw [(P1 a ha.le).1, (P1 (a + 1) ha).1, (P1 b hb.le).2, (P1 (b + 1) hb).2] at h1
    have h2 := tl_sum S.G S.Fa S.T hi hp na nb (fun κ => ({((D.aK s j κ).u.a, (D.aK s j κ).u.a')} : Multiset (Letter × Letter))) (fun l => {sw j l}) fun κ => rfl
    have h3 := h1.trans h2
    have sg' : ∀ {A B : Type} (l : List A) (g : A → B), (l.map fun a => ({g a} : Multiset B)).sum = (l.map g : List B) := fun l g => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    rw [sg', sg'] at h3
    have h4 := Multiset.coe_eq_coe.1 h3
    set Fv := D.fn d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + a) (D.lo i 2 * D.G.R + b)
    set π := D.bt d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + a) (D.lo i 2 * D.G.R + b)
    rcases f2 j with rfl | rfl
    · refine ⟨Fv, π, true, h4.trans (List.Perm.of_eq ?_)⟩
      have : sw 0 = id := by funext x; simp [sw]
      rw [this, List.map_id]
    · refine ⟨-Fv, π, false, h4.trans ?_⟩
      have : sw 1 = Prod.swap := by funext x; simp [sw]
      rw [this]; exact swap_port Fv π true
  · intro a' ha'
    have h1 := on_inn (ph := ph) (sd := sd) (W := W) S.G S.Fa S.T S.L S.R hi hp (fun a : Action => ({a} : Multiset Action)) N a b
    rw [(P1 a ha.le).1, (P1 (a + 1) ha).1, (P1 b hb.le).2, (P1 (b + 1) hb).2] at h1
    have sg' : ∀ (l : List Action), (l.map fun a => ({a} : Multiset Action)).sum = l := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    rw [sg'] at h1
    have h2 : a' ∈ ((onTile (D.V ph sd i) (rr D ph sd lam W L i) ⟨QG.Fc d j, N, a, b⟩ : List Action) : Multiset Action) := ha'
    rw [h1, Multiset.mem_sum] at h2
    obtain ⟨κ', h3, h4⟩ := h2
    rw [Multiset.mem_singleton.1 h4]
    obtain ⟨-, -, h5⟩ := Finset.mem_filter.1 h3
    have m := S.T.mid κ'; have g := Pal.hgap
    have l := S.Fa.lt i hi 2
    have m2 := mulR S.G l.2; have e2 := nn_e (D := D) l.1
    have uq := (S.G.gr 2).uniq (show D.lo i 2 * D.G.R + b < D.G.N by omega) κ'.1.2.2.2.2 h5 ⟨show D.G.T _ ≤ _ by linarith, show _ < D.G.T (_ + 1) by linarith⟩
    refine ⟨D.slot κ', S.T.num κ', ?_⟩
    have tp : tplane (D.V ph sd i) N b = D.G.T κ'.1.2.2.2 := by
      have := (P1 b hb.le).2
      have q : pl2 (D.V ph sd i) (QG.Fc d j) N b = tplane (D.V ph sd i) N b := by rcases f2 d with rfl | rfl <;> rcases f2 j with rfl | rfl <;> rfl
      rw [← q, this, ← uq]; rfl
    simp only [tp]
    exact ⟨S.T.s1 κ', S.T.s2 κ'⟩
/-- standard words on the time faces -/
theorem Own.tem {f : Face} (hf : f.temporal = true) {p : ℕ} (p0 : 0 < p) (p1 : p < D.G.M) (hw : wf f (rr D ph sd lam W L i) = sW D.G Pal P.ν F Fp p) {a b : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N) :
    StdTemporal Pal (D.V ph sd i) (wf f (rr D ph sd lam W L i)) ⟨f, N, a, b⟩ := by
  classical
  have P1 := O.pl f N le_rfl
  rw [(ax_t hf).1, (ax_t hf).2] at P1
  simp only [Nat.sub_self, pow_zero, mul_one] at P1
  have na : a < FH.QF.nn D i 0 := by rw [O.nn']; exact ha
  have nb : b < FH.QF.nn D i 1 := by rw [O.nn']; exact hb
  have l := S.Fa.lt i hi
  have e1 := nn_e (D := D) (l 0).1; have e2 := nn_e (D := D) (l 1).1
  have m1 := mulR S.G (l 0).2; have m2 := mulR S.G (l 1).2
  have ST : (⟨f, N, a, b⟩ : Tile).sites (D.V ph sd i) = el D.G (D.lo i 0 * D.G.R + a) (D.lo i 1 * D.G.R + b) := by
    rw [site_rc, (P1 a ha.le).1, (P1 (a + 1) ha).1, (P1 b hb.le).2, (P1 (b + 1) hb).2]
    exact tl_el (ph := ph) (sd := sd) S.G S.Fa hi na nb
  have T := sW_t (Pal := Pal) (Fp := Fp) S.G S.N4 p0 p1 (show D.lo i 0 * D.G.R + a < D.G.N by omega) (show D.lo i 1 * D.G.R + b < D.G.N by omega)
  refine ⟨pn D.G Fp p (D.lo i 0 * D.G.R + a) (D.lo i 1 * D.G.R + b), fun x hx => ?_⟩
  unfold NP; rw [ST] at hx ⊢; rw [hw, T.1]
  exact sW_on S.G (by omega) (by omega) p hx
/-- index of the mesh cell of an elementary index in a dyadic part of the box -/
theorem Own.mesh {e : ℕ} (hR : D.G.R = 2 ^ (N - e)) (he : e ≤ N) {k jj a t : ℕ} (h1 : e ≤ jj) (hjj : jj ≤ N) (ha : a / 2 ^ (jj - e) = t) (lo : ℕ) (hk : a * 2 ^ (N - jj) ≤ k) (hk' : k < (a + 1) * 2 ^ (N - jj)) : (lo * D.G.R + k) / D.G.R = lo + t := by
  have hr : 0 < D.G.R := by rw [hR]; positivity
  rw [Nat.mul_comm, Nat.mul_add_div hr]; congr 1
  rw [hR, show N - e = (N - jj) + (jj - e) by omega, pow_add, ← Nat.div_div_eq_div_mul]
  have : k / 2 ^ (N - jj) = a := by
    have h0 : 0 < 2 ^ (N - jj) := by positivity
    have a1 := (Nat.le_div_iff_mul_le h0).2 hk; have a2 := (Nat.div_lt_iff_lt_mul h0).2 hk'; omega
  rw [this, ha]
/-- **lateral fluxes at widths up to the mesh**: anchor of the mesh tile -/
theorem Own.fl {e : ℕ} (hR : D.G.R = 2 ^ (N - e)) (he : e ≤ N) {d j : Fin 2} (hp : Inn D i d j) {jj a b : ℕ} (h1 : e ≤ jj) (hjj : jj ≤ N) (ha : a < 2 ^ jj) (hb : b < 2 ^ jj) :
    |flux P (D.V ph sd i) (rr D ph sd lam W L i) ⟨QG.Fc d j, jj, a, b⟩ - ((sg j : ℤ) : ℝ) * (F (dE d) (fv d (fp D i d j) (D.lo i (dE (ot d)) + a / 2 ^ (jj - e)) (D.lo i 2 + b / 2 ^ (jj - e))) / (2 ^ (jj - e)) ^ 2)| ≤ 2 := by
  classical
  have P1 := O.pl (QG.Fc d j) jj hjj
  rw [(ax_l d j).1, (ax_l d j).2] at P1
  rw [flux_lat P _ _ (T := ⟨QG.Fc d j, jj, a, b⟩) (Fc_lat d j)]
  unfold sumDn
  rw [on_inn S.G S.Fa S.T S.L S.R hi hp (fun a => a.u.dn), (P1 a ha.le).1, (P1 (a + 1) ha).1, (P1 b hb.le).2, (P1 (b + 1) hb).2]
  have bd : ∀ {x : ℕ}, x < 2 ^ jj → (x + 1) * 2 ^ (N - jj) ≤ 2 ^ N := fun {x} hx => by
    calc _ ≤ 2 ^ jj * 2 ^ (N - jj) := Nat.mul_le_mul_right _ hx
      _ = _ := by rw [← pow_add]; congr 1; omega
  have mn : ∀ x : ℕ, x * 2 ^ (N - jj) ≤ (x + 1) * 2 ^ (N - jj) := fun x => Nat.mul_le_mul_right _ (Nat.le_succ x)
  have g1 := Ap_g S.G S.Fa hi (dE (ot d)); have g2 := Ap_g S.G S.Fa hi 2
  rw [rcix g1 g2 (fun κ hκ => KK_in S.G S.Fa S.T hi hκ) (mn a) (by rw [O.nn']; exact bd ha) (mn b) (by rw [O.nn']; exact bd hb)]
  set o1 := D.lo i (dE (ot d)) * D.G.R with ho1
  set o2 := D.lo i 2 * D.G.R with ho2
  have t : ∀ x ∈ Finset.Ico (a * 2 ^ (N - jj)) ((a + 1) * 2 ^ (N - jj)), ∀ y ∈ Finset.Ico (b * 2 ^ (N - jj)) ((b + 1) * 2 ^ (N - jj)), ∑ κ ∈ tl (KK D i d j) (pos D) s (Ap D i (dE (ot d))) (Ap D i 2) x y, (D.aK s j κ).u.dn = -(sg j * rd (gz D.G.R (uu D F i d j)) (o1 + x) (o2 + y)) := fun x hx y hy => by
    rw [Finset.mem_Ico] at hx hy
    have := tl_sum S.G S.Fa S.T hi hp (show x < _ by rw [O.nn']; exact hx.2.trans_le (bd ha)) (show y < _ by rw [O.nn']; exact hy.2.trans_le (bd hb)) (fun κ => (D.aK s j κ).u.dn) (fun l => (sw j l).2.n - (sw j l).1.n) fun _ => rfl
    rw [sg_e Letter.n] at this
    have q := port_dn (D.fn d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + x) (D.lo i 2 * D.G.R + y)) (D.bt d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + x) (D.lo i 2 * D.G.R + y)) true
    unfold dnL at q; rw [q, S.FD] at this
    rw [this, smul_eq_mul, mul_neg]; rfl
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => t x hx y hy]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have e1 : ∑ x ∈ Finset.Ico (a * 2 ^ (N - jj)) ((a + 1) * 2 ^ (N - jj)), ∑ y ∈ Finset.Ico (b * 2 ^ (N - jj)) ((b + 1) * 2 ^ (N - jj)), rd (gz D.G.R (uu D F i d j)) (o1 + x) (o2 + y) = mx (fun b c => round (gz D.G.R (uu D F i d j) b c)) (o1 + a * 2 ^ (N - jj)) (o1 + (a + 1) * 2 ^ (N - jj)) (o2 + b * 2 ^ (N - jj)) (o2 + (b + 1) * 2 ^ (N - jj)) := by
    rw [← rd_sum _ (Nat.add_le_add_left (mn a) _) (Nat.add_le_add_left (mn b) _)]
    simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_left, Nat.add_assoc]
  rw [e1]
  have q := mx_round (gz D.G.R (uu D F i d j)) (o1 + a * 2 ^ (N - jj)) (o1 + (a + 1) * 2 ^ (N - jj)) (o2 + b * 2 ^ (N - jj)) (o2 + (b + 1) * 2 ^ (N - jj))
  have e2 : mx (gz D.G.R (uu D F i d j)) (o1 + a * 2 ^ (N - jj)) (o1 + (a + 1) * 2 ^ (N - jj)) (o2 + b * 2 ^ (N - jj)) (o2 + (b + 1) * 2 ^ (N - jj)) = F (dE d) (fv d (fp D i d j) (D.lo i (dE (ot d)) + a / 2 ^ (jj - e)) (D.lo i 2 + b / 2 ^ (jj - e))) / (2 ^ (jj - e)) ^ 2 := by
    refine (mx_pre (fun b c => uu D F i d j (b / D.G.R) (c / D.G.R) / D.G.R ^ 2) (Nat.add_le_add_left (mn a) _) (Nat.add_le_add_left (mn b) _)).trans ?_
    have c : ∀ x ∈ Finset.Ico (o1 + a * 2 ^ (N - jj)) (o1 + (a + 1) * 2 ^ (N - jj)), ∀ y ∈ Finset.Ico (o2 + b * 2 ^ (N - jj)) (o2 + (b + 1) * 2 ^ (N - jj)), uu D F i d j (x / D.G.R) (y / D.G.R) / (D.G.R : ℝ) ^ 2 = (F (dE d) (fv d (fp D i d j) (D.lo i (dE (ot d)) + a / 2 ^ (jj - e)) (D.lo i 2 + b / 2 ^ (jj - e))) : ℝ) / D.G.R ^ 2 := fun x hx y hy => by
      rw [Finset.mem_Ico] at hx hy
      have h3 := O.mesh S hi hR he h1 hjj (a := a) rfl (D.lo i (dE (ot d))) (k := x - o1) (by omega) (by omega)
      have h4 := O.mesh S hi hR he h1 hjj (a := b) rfl (D.lo i 2) (k := y - o2) (by omega) (by omega)
      rw [← ho1, Nat.add_sub_cancel' (by omega)] at h3; rw [← ho2, Nat.add_sub_cancel' (by omega)] at h4
      unfold uu; rw [h3, h4]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => c x hx y hy]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_add_left]
    rw [← Nat.sub_mul, ← Nat.sub_mul, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, one_mul, hR, show N - e = (N - jj) + (jj - e) by omega]
    push_cast; rw [pow_add]; field_simp
  rw [e2] at q
  have sgn : |((sg j : ℤ) : ℝ)| = 1 := by rcases f2 j with rfl | rfl <;> simp [sg]
  push_cast; rw [neg_neg, ← mul_sub, abs_mul]; push_cast at sgn q; rw [sgn, one_mul]; exact q
/-- **time fluxes at widths up to the mesh** -/
theorem Own.flt {e : ℕ} (hR : D.G.R = 2 ^ (N - e)) (he : e ≤ N) {f : Face} (hf : f.temporal = true) {p : ℕ} (p0 : 0 < p) (p1 : p < D.G.M) (hw : wf f (rr D ph sd lam W L i) = sW D.G Pal P.ν F Fp p) {jj a b : ℕ} (h1 : e ≤ jj) (hjj : jj ≤ N) (ha : a < 2 ^ jj) (hb : b < 2 ^ jj) :
    |flux P (D.V ph sd i) (rr D ph sd lam W L i) ⟨f, jj, a, b⟩ - (if f = .thi then 1 else -1) * (u2 D.G P.ν F p (D.lo i 0 + a / 2 ^ (jj - e)) (D.lo i 1 + b / 2 ^ (jj - e)) / (2 ^ (jj - e)) ^ 2)| ≤ 2 := by
  classical
  have P1 := O.pl f jj hjj
  rw [(ax_t hf).1, (ax_t hf).2] at P1
  rw [fl_tem P _ _ hf (lat_rr S.R i), hw, (P1 a ha.le).1, (P1 (a + 1) ha).1, (P1 b hb.le).2, (P1 (b + 1) hb).2]
  have bd : ∀ {x : ℕ}, x < 2 ^ jj → (x + 1) * 2 ^ (N - jj) ≤ 2 ^ N := fun {x} hx => by
    calc _ ≤ 2 ^ jj * 2 ^ (N - jj) := Nat.mul_le_mul_right _ hx
      _ = _ := by rw [← pow_add]; congr 1; omega
  have mn : ∀ x : ℕ, x * 2 ^ (N - jj) ≤ (x + 1) * 2 ^ (N - jj) := fun x => Nat.mul_le_mul_right _ (Nat.le_succ x)
  have l := S.Fa.lt i hi
  have e1 := nn_e (D := D) (l 0).1; have e2 := nn_e (D := D) (l 1).1
  have m1 := mulR S.G (l 0).2; have m2 := mulR S.G (l 1).2
  have ba := bd ha; have bb := bd hb
  rw [O.nn'] at e1 e2
  rw [rcix (Ap_g S.G S.Fa hi 0) (Ap_g S.G S.Fa hi 1) (st_in2 S.G S.Fa hi) (mn a) (by rw [O.nn']; exact ba) (mn b) (by rw [O.nn']; exact bb)]
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ts P S.G S.Fa S.N4 hi p0 p1 f (by rw [O.nn']; exact (Finset.mem_Ico.1 hx).2.trans_le ba) (by rw [O.nn']; exact (Finset.mem_Ico.1 hy).2.trans_le bb)]
  simp only [← Finset.mul_sum]
  have sgn : |(if f = Face.thi then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
  rw [← mul_sub, abs_mul, sgn, one_mul]
  set o1 := D.lo i 0 * D.G.R with ho1; set o2 := D.lo i 1 * D.G.R with ho2
  have T := tix (ν := P.ν) (F := F) S.G p (Nat.add_le_add_left (mn a) o1) (by omega) (Nat.add_le_add_left (mn b) o2) (by omega)
  have e3 : ∑ x ∈ Finset.Ico (o1 + a * 2 ^ (N - jj)) (o1 + (a + 1) * 2 ^ (N - jj)), ∑ y ∈ Finset.Ico (o2 + b * 2 ^ (N - jj)) (o2 + (b + 1) * 2 ^ (N - jj)), ((cn D.G P.ν F p x y : ℝ) - P.ν * (el D.G x y).card) = ∑ x ∈ Finset.Ico (a * 2 ^ (N - jj)) ((a + 1) * 2 ^ (N - jj)), ∑ y ∈ Finset.Ico (b * 2 ^ (N - jj)) ((b + 1) * 2 ^ (N - jj)), ((cn D.G P.ν F p (o1 + x) (o2 + y) : ℝ) - P.ν * (el D.G (o1 + x) (o2 + y)).card) := by
    simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_left, Nat.add_assoc]
  rw [e3] at T
  have e4 : mx (gz D.G.R (u2 D.G P.ν F p)) (o1 + a * 2 ^ (N - jj)) (o1 + (a + 1) * 2 ^ (N - jj)) (o2 + b * 2 ^ (N - jj)) (o2 + (b + 1) * 2 ^ (N - jj)) = u2 D.G P.ν F p (D.lo i 0 + a / 2 ^ (jj - e)) (D.lo i 1 + b / 2 ^ (jj - e)) / (2 ^ (jj - e)) ^ 2 := by
    refine (mx_pre (fun b c => u2 D.G P.ν F p (b / D.G.R) (c / D.G.R) / D.G.R ^ 2) (Nat.add_le_add_left (mn a) _) (Nat.add_le_add_left (mn b) _)).trans ?_
    have c : ∀ x ∈ Finset.Ico (o1 + a * 2 ^ (N - jj)) (o1 + (a + 1) * 2 ^ (N - jj)), ∀ y ∈ Finset.Ico (o2 + b * 2 ^ (N - jj)) (o2 + (b + 1) * 2 ^ (N - jj)), u2 D.G P.ν F p (x / D.G.R) (y / D.G.R) / (D.G.R : ℝ) ^ 2 = u2 D.G P.ν F p (D.lo i 0 + a / 2 ^ (jj - e)) (D.lo i 1 + b / 2 ^ (jj - e)) / D.G.R ^ 2 := fun x hx y hy => by
      rw [Finset.mem_Ico] at hx hy
      have h3 := O.mesh S hi hR he h1 hjj (a := a) rfl (D.lo i 0) (k := x - o1) (by omega) (by omega)
      have h4 := O.mesh S hi hR he h1 hjj (a := b) rfl (D.lo i 1) (k := y - o2) (by omega) (by omega)
      rw [← ho1, Nat.add_sub_cancel' (by omega)] at h3; rw [← ho2, Nat.add_sub_cancel' (by omega)] at h4
      rw [h3, h4]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => c x hx y hy]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_add_left]
    rw [← Nat.sub_mul, ← Nat.sub_mul, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, one_mul, hR, show N - e = (N - jj) + (jj - e) by omega]
    push_cast; rw [pow_add]; field_simp
  rw [e4] at T; exact T
end
end FH.QF
#print axioms FH.QF.Own.lat
#print axioms FH.QF.Own.tem
#print axioms FH.QF.Own.fl
#print axioms FH.QF.Own.flt
