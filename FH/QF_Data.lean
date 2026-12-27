/-
FH.QF_Data: **the integers and parities of the common mesh** (Theorem D.14, Construction). `tot0`: the inherited totals on the outer mesh faces have sum zero because the net count and the parity of the box vanish. `con_z`, `con_2`: from balanced
integers `F` and parities `Fp` on the mesh faces the ports of the elementary tiles (rounded prefix sums; the parity in the first tile of the face) and the seam words (palette words on the elementary tiles). No axioms, no `sorry`.
-/
import FH.QF_Net
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG
/-! ### inherited totals -/
section bd
variable {A : Type} [AddCommGroup A]
def dF (d : Fin 3) : Fin 2 := if d = 0 then 0 else 1
/-- outward (positive direction) totals of the inherited data on the outer mesh faces -/
def Bd (e : Letter → A) (G : Gd) (lam : Record) (d : Fin 3) (c : N3) : A :=
  if d = 2 then (if c 2 = 0 then ∑ x ∈ mS G (c 0) (c 1), e (lam.wlo x) else ∑ x ∈ mS G (c 0) (c 1), e (lam.whi x))
  else -(sg (if c d = 0 then 1 else 0) • ((mA G lam (dF d) (if c d = 0 then 1 else 0) (c (dE (ot (dF d)))) (c 2)).map fun a => e a.u.a' - e a.u.a).sum)
theorem dF_dE (d : Fin 2) : dF (dE d) = d ∧ dE d ≠ 2 := by rcases f2 d with rfl | rfl <;> simp [dF, dE]
theorem fv_v (d : Fin 2) (p b c : ℕ) : fv d p b c (dE d) = p ∧ fv d p b c (dE (ot d)) = b ∧ fv d p b c 2 = c := by rcases f2 d with rfl | rfl <;> simp [fv, dE, ot]
theorem sg_sq (j : Fin 2) (x : A) : sg j • sg j • x = x := by rcases f2 j with rfl | rfl <;> simp [sg]
theorem Bd_lat (e : Letter → A) {G : Gd} (hM : 0 < G.M) (lam : Record) (d j : Fin 2) (b c : ℕ) :
    ((mA G lam d j b c).map fun a => e a.u.a' - e a.u.a).sum = -(sg j • Bd e G lam (dE d) (fv d (ep G.M j) b c)) := by
  obtain ⟨v1, v2, v3⟩ := fv_v d (ep G.M j) b c
  have hj : (if ep G.M j = 0 then (1 : Fin 2) else 0) = j := by unfold ep; rcases f2 j with rfl | rfl <;> simp <;> omega
  unfold Bd; rw [if_neg (dF_dE d).2, (dF_dE d).1, v1, v2, v3, hj, smul_neg, neg_neg, sg_sq]
/-- the whole box as a family of one box, without crossings -/
def D1x (G : Gd) : Cx Unit := ⟨{()}, fun _ _ => 0, fun _ _ => G.M, G, fun _ _ _ _ => 0, fun _ _ _ _ => false⟩
theorem D1x_K (G : Gd) : IsEmpty (D1x G).K := ⟨fun κ => by
  have h := Cx.ltm κ; simp [D1x, portLetters] at h⟩
theorem tot0 (e : Letter → A) (e0 : e .e = 0) {G : Gd} {Q : Box} {ℓ : ℝ} (hG : G.Ok Q ℓ) {lam : Record} (hR : Ro Q lam (Sm3 G)) (Pal : Palette) (fit : ∀ c < G.N, G.T c + Pal.lo Pal.N ≤ G.T (c + 1))
    (hn : ∑ x ∈ Q.sites, e (lam.whi x) - ∑ x ∈ Q.sites, e (lam.wlo x) - (lam.acts.map fun a => e a.u.a' - e a.u.a).sum = 0) : ∑ c ∈ cel G.M, obd G.M (Bd e G lam) c = 0 := by
  classical
  have emp := D1x_K G
  have hG' : (D1x G).G.Ok Q ℓ := hG
  have hF : Fam (D1x G).I (D1x G).G.M (D1x G).lo (D1x G).hi := ⟨fun i _ k => ⟨hG.M0, le_rfl⟩, fun c hc => ⟨(), ⟨Finset.mem_singleton_self _, fun k => ⟨Nat.zero_le _, mem_cel.1 hc k⟩⟩, fun _ _ => rfl⟩⟩
  have hT : (D1x G).Tim Pal (fun _ => 0) := ⟨fun κ => (emp.false κ).elim, fit, fun κ => (emp.false κ).elim, fun κ => (emp.false κ).elim⟩
  have hL : IsLx (D1x G) (fun _ => 0) [] := by unfold IsLx; rw [Finset.univ_eq_empty]; rfl
  let W : ℝ → Word := fun t => if t = Q.t0 then lam.wlo else if t = Q.t1 then lam.whi else fun _ => .e
  let F := ext3 G.M (Bd e G lam) fun _ => 0
  have FB : ∀ d c, c d = 0 ∨ c d = G.M → F d c = Bd e G lam d c := fun d c h => if_pos h
  have FI : ∀ d c, ¬ (c d = 0 ∨ c d = G.M) → F d c = 0 := fun d c h => if_neg h
  have epb : ∀ j : Fin 2, ep G.M j = 0 ∨ ep G.M j = G.M := fun j => by unfold ep; split_ifs <;> simp
  have T1 : Q.t1 ≠ Q.t0 := by unfold Box.t1; linarith [Q.hlen]
  have tl : ∀ {a b}, a < b → b ≤ G.M → G.T (a * G.R) < G.T (b * G.R) := fun h h' => hG.lt 2 h h'
  have e00 : G.T (0 * G.R) = Q.t0 := by rw [zero_mul]; exact hG.t0
  have eM : G.T (G.M * G.R) = Q.t1 := hG.t1
  have hC : Con e (D1x G) lam W (fun _ _ _ _ => 0) F := by
    refine ⟨fun d p b c => by simp [D1x, portLetters], fun d p h0 (h1 : p < G.M) b' _ c' _ => ?_, fun d j b' _ c' _ => ?_, fun p (hp : p ≤ G.M) a _ b _ => ?_⟩
    · rw [FI _ _ (by rw [(fv_v d p b' c').1]; push_neg; exact ⟨h0.ne', h1.ne⟩)]; simp
    · rw [FB _ _ (by rw [(fv_v d _ b' c').1]; exact epb j)]; exact Bd_lat e hG.M0 lam d j b' c'
    · show ∑ x ∈ mS G a b, e (W (G.T (p * G.R)) x) = _
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · rw [FB _ _ (Or.inl rfl)]; unfold Bd; rw [if_pos rfl, if_pos (by rfl)]
        have : W (G.T (0 * G.R)) = lam.wlo := if_pos e00
        rw [this]; rfl
      · rcases Nat.lt_or_eq_of_le hp with hp1 | rfl
        · rw [FI _ _ (by show ¬ (p = 0 ∨ p = G.M); omega)]
          have : W (G.T (p * G.R)) = fun _ => .e := by
            have a := tl hp0 hp; have b := tl hp1 le_rfl; rw [e00] at a; rw [eM] at b
            show (if _ then _ else if _ then _ else _) = _; rw [if_neg a.ne', if_neg b.ne]
          rw [this]; exact Finset.sum_eq_zero fun _ _ => e0
        · show ∑ x ∈ mS G a b, e (W (G.T (G.M * G.R)) x) = F 2 ![a, b, G.M]
          rw [FB _ _ (Or.inr rfl)]; unfold Bd; rw [if_pos rfl, if_neg (by show ¬ G.M = 0; omega)]
          have : W (G.T (G.M * G.R)) = lam.whi := by
            show (if _ then _ else if _ then _ else _) = _; rw [eM, if_neg T1, if_pos rfl]
          rw [this]; rfl
  have N := net_gen (ph := ph0) (sd := fun _ => 1) hG' hF hT hL hR hC (Finset.mem_singleton_self ())
  have sQ : ((D1x G).V ph0 (fun _ => 1) ()).sites = Q.sites := by
    ext x; rw [mem_QQ hG]; refine (mem_bx hG fun k => ⟨hG.M0, le_rfl⟩).trans ?_; rw [zero_mul]; exact Iff.rfl
  have t0Q : ((D1x G).V ph0 (fun _ => 1) ()).t0 = Q.t0 := e00
  have t1Q : ((D1x G).V ph0 (fun _ => 1) ()).t1 = Q.t1 := (bx_x hG fun k => ⟨hG.M0, le_rfl⟩).2.2.2.trans eM
  have ea : (rr (D1x G) ph0 (fun _ => 1) lam W [] ()).acts = lam.acts := by
    show lam.acts.filter _ ++ [] = _
    rw [List.append_nil, List.filter_eq_self]; intro a ha
    obtain ⟨w1, w2, w3, -⟩ := hR.wf a ha
    exact decide_eq_true ⟨by rw [sQ]; exact w1, by rw [t0Q]; exact w2, by rw [t1Q]; exact w3⟩
  have e0' : (rr (D1x G) ph0 (fun _ => 1) lam W [] ()).wlo = lam.wlo := by show W _ = _; rw [t0Q]; exact if_pos rfl
  have e1' : (rr (D1x G) ph0 (fun _ => 1) lam W [] ()).whi = lam.whi := by show W _ = _; rw [t1Q]; show (if _ then _ else if _ then _ else _) = _; rw [if_neg T1, if_pos rfl]
  rw [ea, e0', e1', sQ, hn] at N
  -- the sum over the cells
  have tr : tri F (fun _ => 0) (fun _ => G.M) = ∑ c ∈ cel G.M, ofl F c := by
    unfold tri; simp only [Finset.range_eq_Ico.symm]
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_nbij' (fun x => ![x.1.1, x.1.2, x.2]) (fun c => ((c 0, c 1), c 2)) (fun x hx => ?_) (fun c hc => ?_) (fun x _ => rfl) (fun c _ => by funext k; fin_cases k <;> rfl) fun _ _ => rfl
    · simp only [Finset.mem_product, Finset.mem_range] at hx
      exact mem_cel.2 fun k => by fin_cases k; exacts [hx.1.1, hx.1.2, hx.2]
    · have := mem_cel.1 hc; simp only [Finset.mem_product, Finset.mem_range]; exact ⟨⟨this 0, this 1⟩, this 2⟩
  have N' : tri F (fun _ => 0) (fun _ => G.M) = 0 := N.symm
  rw [tr] at N'; rw [← N']
  refine Finset.sum_congr rfl fun c hc => ?_
  show _ = ofl (ext3 G.M (Bd e G lam) fun _ => 0) c
  rw [ofl_ext _ _ hc, dv3 _ hc]; simp
end bd
/-! ### ports -/
theorem blk (f : ℕ → ℝ) (R b : ℕ) (hR : 0 < R) : ∑ k ∈ Finset.range (b * R), f (k / R) = R * ∑ i ∈ Finset.range b, f i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]; congr 1
    rw [Finset.sum_congr rfl fun k hk => by rw [show (b * R + k) / R = b by rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt (Finset.mem_range.1 hk), add_zero]]]
    simp
/-- prefix sums of a function constant on the mesh faces -/
def gz (R : ℕ) (u : ℕ → ℕ → ℝ) (b c : ℕ) : ℝ := ∑ b' ∈ Finset.range b, ∑ c' ∈ Finset.range c, u (b' / R) (c' / R) / R ^ 2
theorem gz_c {R : ℕ} (hR : 0 < R) (u : ℕ → ℕ → ℝ) (b c : ℕ) : gz R u (b * R) (c * R) = ∑ i ∈ Finset.range b, ∑ k ∈ Finset.range c, u i k := by
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  unfold gz
  have : ∀ b', ∑ c' ∈ Finset.range (c * R), u (b' / R) (c' / R) / R ^ 2 = (fun i => (∑ k ∈ Finset.range c, u i k) / R) (b' / R) := fun b' => by
    rw [blk (fun k => u (b' / R) k / R ^ 2) R c hR, ← Finset.sum_div]; simp only; field_simp
  rw [Finset.sum_congr rfl fun b' _ => this b', blk (fun i => (∑ k ∈ Finset.range c, u i k) / R) R b hR]; simp only [← Finset.sum_div]; field_simp
theorem mx_pre (u : ℕ → ℕ → ℝ) {b b' c c' : ℕ} (hb : b ≤ b') (hc : c ≤ c') : mx (fun b c => ∑ i ∈ Finset.range b, ∑ k ∈ Finset.range c, u i k) b b' c c' = ∑ i ∈ Finset.Ico b b', ∑ k ∈ Finset.Ico c c', u i k := by
  unfold mx; simp only
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_Ico_eq_sub (fun k => u i k) hc, Finset.sum_sub_distrib, Finset.sum_Ico_eq_sub _ hb, Finset.sum_Ico_eq_sub _ hb]
/-- rounded elementary fluxes -/
def rd (g : ℕ → ℕ → ℝ) (b c : ℕ) : ℤ := mx (fun b c => round (g b c)) b (b + 1) c (c + 1)
theorem rd_sum (g : ℕ → ℕ → ℝ) {b b' c c' : ℕ} (hb : b ≤ b') (hc : c ≤ c') : ∑ i ∈ Finset.Ico b b', ∑ k ∈ Finset.Ico c c', rd g i k = mx (fun b c => round (g b c)) b b' c c' := sum_mx _ hb hc
theorem rd_int (g : ℕ → ℕ → ℝ) {b b' c c' : ℕ} (hb : b ≤ b') (hc : c ≤ c') (z : ℕ → ℕ → ℤ) (h : ∀ i k, (i = b ∨ i = b') → (k = c ∨ k = c') → g i k = z i k) : ∑ i ∈ Finset.Ico b b', ∑ k ∈ Finset.Ico c c', rd g i k = mx z b b' c c' := by
  rw [rd_sum g hb hc]; unfold mx; simp only
  rw [h b' c' (Or.inr rfl) (Or.inr rfl), h b c' (Or.inl rfl) (Or.inr rfl), h b' c (Or.inr rfl) (Or.inl rfl), h b c (Or.inl rfl) (Or.inl rfl)]; simp only [round_intCast]
def fnF (R : ℕ) (F : Fin 3 → N3 → ℤ) (d : Fin 2) (p b c : ℕ) : ℤ := rd (gz R fun i k => (F (dE d) (fv d p i k) : ℝ)) b c
/-- the parity sits in the first elementary tile -/
def btF (R : ℕ) (Fp : Fin 3 → N3 → ZMod 2) (d : Fin 2) (p b c : ℕ) : Bool := decide ((b % R = 0 ∧ c % R = 0) ∧ Fp (dE d) (fv d p (b / R) (c / R)) = 1)
theorem mxc {A : Type*} [AddCommGroup A] (u : ℕ → ℕ → A) (b c : ℕ) : mx (fun b c => ∑ i ∈ Finset.range b, ∑ k ∈ Finset.range c, u i k) b (b + 1) c (c + 1) = u b c := by
  unfold mx; simp only [Finset.sum_range_succ, Finset.sum_add_distrib]; abel
theorem mesh_z (R : ℕ) (hR : 0 < R) (g : ℕ → ℕ → ℝ) (u : ℕ → ℕ → ℤ) (h : ∀ b c, g (b * R) (c * R) = ∑ i ∈ Finset.range b, ∑ k ∈ Finset.range c, (u i k : ℝ)) (b c : ℕ) :
    ∑ i ∈ Finset.Ico (b * R) ((b + 1) * R), ∑ k ∈ Finset.Ico (c * R) ((c + 1) * R), rd g i k = u b c := by
  rw [rd_sum g (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_right _ (Nat.le_succ _)), ← mxc u b c]
  unfold mx; simp only
  have : ∀ b c, round (g (b * R) (c * R)) = ∑ i ∈ Finset.range b, ∑ k ∈ Finset.range c, u i k := fun b c => by
    rw [h]; rw [show ∑ i ∈ Finset.range b, ∑ k ∈ Finset.range c, (u i k : ℝ) = ((∑ i ∈ Finset.range b, ∑ k ∈ Finset.range c, u i k : ℤ) : ℝ) by push_cast; rfl, round_intCast]
  rw [this, this, this, this]
theorem first_sum {A : Type*} [AddCommMonoid A] (R : ℕ) (hR : 0 < R) (x : A) (b c : ℕ) : ∑ i ∈ Finset.Ico (b * R) ((b + 1) * R), ∑ k ∈ Finset.Ico (c * R) ((c + 1) * R), (if i % R = 0 ∧ k % R = 0 then x else 0) = x := by
  have u : ∀ {n i : ℕ}, i ∈ Finset.Ico (n * R) ((n + 1) * R) → i % R = 0 → i = n * R := fun {n i} h h' => by
    rw [Finset.mem_Ico] at h
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h'
    have a : n ≤ q := by by_contra hh; have := Nat.mul_le_mul_left R (show q + 1 ≤ n by omega); rw [Nat.mul_succ] at this; rw [Nat.mul_comm n R] at h; omega
    have b : q < n + 1 := by by_contra hh; have := Nat.mul_le_mul_left R (show n + 1 ≤ q by omega); rw [Nat.mul_comm (n+1) R] at h; omega
    have : q = n := by omega
    rw [this, Nat.mul_comm]
  have m : ∀ n, n * R ∈ Finset.Ico (n * R) ((n + 1) * R) := fun n => Finset.mem_Ico.2 ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) hR⟩
  rw [Finset.sum_eq_single_of_mem _ (m b), Finset.sum_eq_single_of_mem _ (m c), if_pos ⟨Nat.mul_mod_left _ _, Nat.mul_mod_left _ _⟩]
  · intro k hk hne; exact if_neg fun h => hne (u hk h.2)
  · intro i hi hne; exact Finset.sum_eq_zero fun k _ => if_neg fun h => hne (u hi h.1)
/-! ### seam words -/
def el (G : Gd) (a b : ℕ) : Finset Site := Finset.Ico (G.X 0 a) (G.X 0 (a + 1)) ×ˢ Finset.Ico (G.X 1 b) (G.X 1 (b + 1))
/-- prefix sums for the counts of a seam word -/
def hz (G : Gd) (ν : ℝ) (u : ℕ → ℕ → ℤ) (a b : ℕ) : ℝ := gz G.R (fun i k => (u i k : ℝ) - ν * (mS G i k).card) a b + ν * ((G.X 0 a - G.X 0 0 : ℤ) * (G.X 1 b - G.X 1 0 : ℤ))
def cn (G : Gd) (ν : ℝ) (F : Fin 3 → N3 → ℤ) (p a b : ℕ) : ℤ := rd (hz G ν fun i k => F 2 ![i, k, p]) a b
def pn (G : Gd) (Fp : Fin 3 → N3 → ZMod 2) (p a b : ℕ) : ZMod 2 := if a % G.R = 0 ∧ b % G.R = 0 then Fp 2 ![a / G.R, b / G.R, p] else 0
open Classical in
def sW (G : Gd) (Pal : Palette) (ν : ℝ) (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) (p : ℕ) : Word := fun x =>
  if h : ∃ q : ℕ × ℕ, (q.1 < G.N ∧ q.2 < G.N) ∧ x ∈ el G q.1 q.2 then Pal.tw (el G h.choose.1 h.choose.2) (cn G ν F p h.choose.1 h.choose.2) (pn G Fp p h.choose.1 h.choose.2) x else .e
open Classical in
/-- **the seam words** at all times -/
def WW (G : Gd) (Q : Box) (lam : Record) (Pal : Palette) (ν : ℝ) (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) (t : ℝ) : Word :=
  if t = Q.t0 then lam.wlo else if t = Q.t1 then lam.whi else if h : ∃ p : ℕ, p < G.M ∧ G.T (p * G.R) = t then sW G Pal ν F Fp h.choose else fun _ => .e
section
variable {G : Gd} {Q : Box} {ℓ : ℝ} {lam : Record} {Pal : Palette} {ν : ℝ} {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2}
theorem Xm (hG : G.Ok Q ℓ) (d : Fin 2) {a : ℕ} (h : a < G.N) : G.X d a + 16 ≤ G.X d (a + 1) := by
  have := (hG.gr (dE d)).gap a h; have h16 := hG.l16
  have e : ∀ k, G.P (dE d) k = G.X d k := fun k => by rcases f2 d with rfl | rfl <;> rfl
  rw [e, e] at this
  have : ((G.X d a + 16 : ℤ) : ℝ) ≤ (G.X d (a + 1) : ℤ) := by push_cast; linarith
  exact Int.cast_le.1 this
theorem el_u (hG : G.Ok Q ℓ) {a b a' b' : ℕ} (ha : a < G.N) (hb : b < G.N) (ha' : a' < G.N) (hb' : b' < G.N) {x : Site} (h : x ∈ el G a b) (h' : x ∈ el G a' b') : a = a' ∧ b = b' := by
  simp only [el, Finset.mem_product, Finset.mem_Ico] at h h'
  have g : ∀ (d : Fin 2) (y : ℤ) (k : ℕ), (G.X d k ≤ y ∧ y < G.X d (k + 1)) → (G.P (dE d) k ≤ (y : ℝ) ∧ (y : ℝ) < G.P (dE d) (k + 1)) := fun d y k h => by
    have e : ∀ k, G.P (dE d) k = G.X d k := fun k => by rcases f2 d with rfl | rfl <;> rfl
    rw [e, e]; exact ⟨Int.cast_le.2 h.1, Int.cast_lt.2 h.2⟩
  exact ⟨(hG.gr _).uniq ha ha' (g 0 _ _ h.1) (g 0 _ _ h'.1), (hG.gr _).uniq hb hb' (g 1 _ _ h.2) (g 1 _ _ h'.2)⟩
theorem sW_on (hG : G.Ok Q ℓ) {a b : ℕ} (ha : a < G.N) (hb : b < G.N) (p : ℕ) {x : Site} (h : x ∈ el G a b) : sW G Pal ν F Fp p x = Pal.tw (el G a b) (cn G ν F p a b) (pn G Fp p a b) x := by
  have hh : ∃ q : ℕ × ℕ, (q.1 < G.N ∧ q.2 < G.N) ∧ x ∈ el G q.1 q.2 := ⟨(a, b), ⟨ha, hb⟩, h⟩
  unfold sW; rw [dif_pos hh]
  obtain ⟨e1, e2⟩ := el_u hG hh.choose_spec.1.1 hh.choose_spec.1.2 ha hb hh.choose_spec.2 h
  rw [e1, e2]
theorem WW_p (hG : G.Ok Q ℓ) {p : ℕ} (h0 : 0 < p) (h1 : p < G.M) : WW G Q lam Pal ν F Fp (G.T (p * G.R)) = sW G Pal ν F Fp p := by
  have a : G.T (0 * G.R) < G.T (p * G.R) := hG.lt 2 h0 h1.le
  have b : G.T (p * G.R) < G.T (G.M * G.R) := hG.lt 2 h1 le_rfl
  rw [zero_mul, hG.t0] at a; rw [show G.T (G.M * G.R) = Q.t1 from hG.t1] at b
  have hh : ∃ q : ℕ, q < G.M ∧ G.T (q * G.R) = G.T (p * G.R) := ⟨p, h1, rfl⟩
  unfold WW; rw [if_neg a.ne', if_neg b.ne, dif_pos hh]
  congr 1
  obtain ⟨c1, c2⟩ := hh.choose_spec
  rcases lt_trichotomy hh.choose p with h | h | h
  · exact absurd c2 (hG.lt 2 h h1.le).ne
  · exact h
  · exact absurd c2 (hG.lt 2 h c1.le).ne'
theorem WW_0 : WW G Q lam Pal ν F Fp Q.t0 = lam.wlo := if_pos rfl
theorem WW_1 : WW G Q lam Pal ν F Fp Q.t1 = lam.whi := by
  have T1 : Q.t1 ≠ Q.t0 := by unfold Box.t1; linarith [Q.hlen]
  unfold WW; rw [if_neg T1, if_pos rfl]
theorem icoS {A : Type*} [AddCommMonoid A] (X : ℕ → ℤ) (a n : ℕ) (h : ∀ k, a ≤ k → k < a + n → X k ≤ X (k + 1)) (g : ℤ → A) : X a ≤ X (a + n) ∧ ∑ x ∈ Finset.Ico (X a) (X (a + n)), g x = ∑ k ∈ Finset.Ico a (a + n), ∑ x ∈ Finset.Ico (X k) (X (k + 1)), g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih fun k h1 h2 => h k h1 (by omega)
    have h3 := h (a + n) (by omega) (by omega)
    refine ⟨i1.trans h3, ?_⟩
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ← i2, ← Finset.Ico_union_Ico_eq_Ico i1 h3, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
theorem mS_sum {A : Type*} [AddCommMonoid A] (hG : G.Ok Q ℓ) {a b : ℕ} (ha : a < G.M) (hb : b < G.M) (g : Site → A) : ∑ x ∈ mS G a b, g x = ∑ i ∈ Finset.Ico (a * G.R) ((a + 1) * G.R), ∑ k ∈ Finset.Ico (b * G.R) ((b + 1) * G.R), ∑ x ∈ el G i k, g x := by
  have ma := mulR hG (show a + 1 ≤ G.M from ha); have mb := mulR hG (show b + 1 ≤ G.M from hb)
  unfold mS el
  rw [Finset.sum_product]
  have i1 := fun g' : ℤ → A => (icoS (G.X 0) (a * G.R) G.R (fun k _ h => by have := Xm hG 0 (show k < G.N by rw [Nat.succ_mul] at ma; omega); omega) g').2
  have i2 := fun g' : ℤ → A => (icoS (G.X 1) (b * G.R) G.R (fun k _ h => by have := Xm hG 1 (show k < G.N by rw [Nat.succ_mul] at mb; omega); omega) g').2
  rw [← Nat.succ_mul] at i1 i2
  simp only [Nat.succ_eq_add_one] at i1 i2
  rw [i1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun x _ => i2 fun y => g (x, y), Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => (Finset.sum_product _ _ _).symm
theorem mS_card (hG : G.Ok Q ℓ) {a b : ℕ} (ha : a < G.M) (hb : b < G.M) : ((mS G a b).card : ℝ) = (G.X 0 ((a + 1) * G.R) - G.X 0 (a * G.R) : ℤ) * (G.X 1 ((b + 1) * G.R) - G.X 1 (b * G.R) : ℤ) := by
  have h0 := hG.lt 0 (Nat.lt_succ_self a) ha; have h1 := hG.lt 1 (Nat.lt_succ_self b) hb
  have h0 : G.X 0 (a * G.R) < G.X 0 ((a + 1) * G.R) := Int.cast_lt.1 h0
  have h1 : G.X 1 (b * G.R) < G.X 1 ((b + 1) * G.R) := Int.cast_lt.1 h1
  unfold mS; rw [Finset.card_product, Int.card_Ico, Int.card_Ico, Nat.cast_mul]
  congr 1
  · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
theorem el_card (hG : G.Ok Q ℓ) {a b : ℕ} (ha : a < G.N) (hb : b < G.N) : ((el G a b).card : ℝ) = (G.X 0 (a + 1) - G.X 0 a : ℤ) * (G.X 1 (b + 1) - G.X 1 b : ℤ) := by
  have h0 := Xm hG 0 ha; have h1 := Xm hG 1 hb
  unfold el; rw [Finset.card_product, Int.card_Ico, Int.card_Ico, Nat.cast_mul]
  congr 1
  · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
/-- the prefix sums at the mesh corners -/
theorem hz_c (hG : G.Ok Q ℓ) (u : ℕ → ℕ → ℤ) {a b : ℕ} (ha : a ≤ G.M) (hb : b ≤ G.M) : hz G ν u (a * G.R) (b * G.R) = ∑ i ∈ Finset.range a, ∑ k ∈ Finset.range b, (u i k : ℝ) := by
  unfold hz; rw [gz_c hG.R0]
  have e : ∑ i ∈ Finset.range a, ∑ k ∈ Finset.range b, ((u i k : ℝ) - ν * (mS G i k).card) = ∑ i ∈ Finset.range a, ∑ k ∈ Finset.range b, (u i k : ℝ) - ν * ((G.X 0 (a * G.R) - G.X 0 0 : ℤ) * (G.X 1 (b * G.R) - G.X 1 0 : ℤ)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 2
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => mS_card hG (by rw [Finset.mem_range] at hi; omega) (by rw [Finset.mem_range] at hk; omega)]
    rw [← Finset.sum_mul_sum]
    have t : ∀ d n, ∑ i ∈ Finset.range n, ((G.X d ((i + 1) * G.R) - G.X d (i * G.R) : ℤ) : ℝ) = (G.X d (n * G.R) - G.X d 0 : ℤ) := fun d n => by
      rw [← Int.cast_sum, Finset.sum_range_sub (fun i => G.X d (i * G.R)), zero_mul]
    rw [t, t]
  rw [e]; ring
/-- the elementary counts are near the density times the area -/
def Near4 (G : Gd) (ν : ℝ) (F : Fin 3 → N3 → ℤ) : Prop := ∀ p, 0 < p → p < G.M → ∀ a < G.N, ∀ b < G.N, |(cn G ν F p a b : ℝ) - (el G a b).card| ≤ (el G a b).card / 2
theorem sW_t (hG : G.Ok Q ℓ) (hN : Near4 G ν F) {p a b : ℕ} (h0 : 0 < p) (h1 : p < G.M) (ha : a < G.N) (hb : b < G.N) :
    count (el G a b) (sW G Pal ν F Fp p) = cn G ν F p a b ∧ parity (el G a b) (sW G Pal ν F Fp p) = pn G Fp p a b ∧ Mobile (el G a b) (sW G Pal ν F Fp p) := by
  have x0 := Xm hG 0 ha; have x1 := Xm hG 1 hb
  have T := Pal.tw_ok (G.X 0 a, G.X 1 b) (G.X 0 (a + 1) - G.X 0 a).toNat (G.X 1 (b + 1) - G.X 1 b).toNat (cn G ν F p a b) (pn G Fp p a b) (by omega) (by omega)
  have eR : Finset.Ico (G.X 0 a) (G.X 0 a + (G.X 0 (a + 1) - G.X 0 a).toNat) ×ˢ Finset.Ico (G.X 1 b) (G.X 1 b + (G.X 1 (b + 1) - G.X 1 b).toNat) = el G a b := by
    unfold el; congr 2 <;> omega
  simp only at T; rw [eR] at T
  obtain ⟨c1, c2, c3⟩ := T (hN p h0 h1 a ha b hb)
  have on : ∀ x ∈ el G a b, sW G Pal ν F Fp p x = Pal.tw (el G a b) (cn G ν F p a b) (pn G Fp p a b) x := fun x hx => sW_on hG ha hb p hx
  refine ⟨?_, ?_, ?_⟩
  · rw [← c1]; exact Finset.sum_congr rfl fun x hx => by rw [on x hx]
  · rw [← c2]; exact Finset.sum_congr rfl fun x hx => by rw [on x hx]
  · rcases c3 with ⟨x, hx, h⟩ | ⟨x, hx, y, hy, h, h', h''⟩
    · exact Or.inl ⟨x, hx, by rw [on x hx]; exact h⟩
    · exact Or.inr ⟨x, hx, y, hy, h, by rw [on x hx]; exact h', by rw [on x hx, on y hy]; exact h''⟩
/-! ### the consistency conditions -/
def mkCx {ι : Type} (I : Finset ι) (lo hi : ι → N3) (G : Gd) (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) : Cx ι := ⟨I, lo, hi, G, fnF G.R F, btF G.R Fp⟩
variable {ι : Type} {I : Finset ι} {lo hi : ι → N3}
theorem ep_b (M : ℕ) (j : Fin 2) : ep M j = 0 ∨ ep M j = M := by unfold ep; split_ifs <;> simp
theorem tem_gen {A : Type} [AddCommGroup A] (e : Letter → A) (hG : G.Ok Q ℓ) (F' : Fin 3 → N3 → A) (hB : ∀ d c, c d = 0 ∨ c d = G.M → F' d c = Bd e G lam d c)
    (hI : ∀ p, 0 < p → p < G.M → ∀ a < G.M, ∀ b < G.M, ∑ x ∈ mS G a b, e (sW G Pal ν F Fp p x) = F' 2 ![a, b, p]) :
    ∀ p ≤ G.M, ∀ a < G.M, ∀ b < G.M, ∑ x ∈ mS G a b, e (WW G Q lam Pal ν F Fp (G.T (p * G.R)) x) = F' 2 ![a, b, p] := fun p hp a ha b hb => by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [hB _ _ (Or.inl rfl), zero_mul, hG.t0, WW_0]; unfold Bd; rw [if_pos rfl, if_pos (by rfl)]; rfl
  · rcases Nat.lt_or_eq_of_le hp with hp1 | rfl
    · rw [WW_p hG hp0 hp1]; exact hI p hp0 hp1 a ha b hb
    · rw [hB _ _ (Or.inr rfl), show G.T (G.M * G.R) = Q.t1 from hG.t1, WW_1]; unfold Bd; rw [if_pos rfl, if_neg (by show ¬ G.M = 0; omega)]; rfl
theorem con_z (hG : G.Ok Q ℓ) (hN : Near4 G ν F) (hB : ∀ d c, c d = 0 ∨ c d = G.M → F d c = Bd Letter.n G lam d c) :
    Con Letter.n (mkCx I lo hi G F Fp) lam (WW G Q lam Pal ν F Fp) (fnF G.R F) F := by
  refine ⟨fun d p b c => port_dn _ _ _, fun d p _ _ b' _ c' _ => ?_, fun d j b' _ c' _ => ?_, tem_gen _ hG F hB fun p h0 h1 a ha b hb => ?_⟩
  · exact mesh_z G.R hG.R0 _ (fun i k => F (dE d) (fv d p i k)) (fun b c => gz_c hG.R0 _ b c) b' c'
  · rw [hB _ _ (by rw [(fv_v d _ b' c').1]; exact ep_b _ j)]; exact Bd_lat _ hG.M0 lam d j b' c'
  · rw [mS_sum hG ha hb]
    have ma := mulR hG (show a + 1 ≤ G.M from ha); have mb := mulR hG (show b + 1 ≤ G.M from hb)
    have : ∀ i ∈ Finset.Ico (a * G.R) ((a + 1) * G.R), ∀ k ∈ Finset.Ico (b * G.R) ((b + 1) * G.R), ∑ x ∈ el G i k, (sW G Pal ν F Fp p x).n = rd (hz G ν fun i k => F 2 ![i, k, p]) i k := fun i hi k hk => by
      rw [Finset.mem_Ico] at hi hk; exact (sW_t hG hN h0 h1 (by omega) (by omega)).1
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => this i hi k hk]
    -- corners only up to `M`
    rw [rd_int _ (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_right _ (Nat.le_succ _)) (fun x y => ∑ i ∈ Finset.range (x / G.R), ∑ k ∈ Finset.range (y / G.R), F 2 ![i, k, p]) ?_]
    · have := mxc (fun i k => F 2 ![i, k, p]) a b
      unfold mx at this ⊢; simp only [Nat.mul_div_cancel _ hG.R0] at this ⊢; exact this
    · intro i k hi hk
      have h1 : ∃ a' ≤ G.M, i = a' * G.R := by rcases hi with rfl | rfl; exacts [⟨a, ha.le, rfl⟩, ⟨a + 1, ha, rfl⟩]
      have h2 : ∃ b' ≤ G.M, k = b' * G.R := by rcases hk with rfl | rfl; exacts [⟨b, hb.le, rfl⟩, ⟨b + 1, hb, rfl⟩]
      obtain ⟨a', h1, rfl⟩ := h1; obtain ⟨b', h2, rfl⟩ := h2
      rw [hz_c hG _ h1 h2]; simp only [Nat.mul_div_cancel _ hG.R0]; push_cast; rfl
theorem z2 (x : ZMod 2) : (if x = 1 then (1 : ZMod 2) else 0) = x := by revert x; decide
theorem fpsum (hG : G.Ok Q ℓ) (u : ℕ → ℕ → ZMod 2) (a b : ℕ) : ∑ i ∈ Finset.Ico (a * G.R) ((a + 1) * G.R), ∑ k ∈ Finset.Ico (b * G.R) ((b + 1) * G.R), (if i % G.R = 0 ∧ k % G.R = 0 then u (i / G.R) (k / G.R) else 0) = u a b := by
  rw [← first_sum G.R hG.R0 (u a b) a b]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hi hk
  have q : ∀ {n i}, n * G.R ≤ i ∧ i < (n + 1) * G.R → i / G.R = n := fun {n i} h => by
    have h1 := (Nat.le_div_iff_mul_le hG.R0).2 h.1; have h2 := (Nat.div_lt_iff_lt_mul hG.R0).2 h.2; omega
  rw [q hi, q hk]
theorem con_2 (hG : G.Ok Q ℓ) (hN : Near4 G ν F) (hB : ∀ d c, c d = 0 ∨ c d = G.M → Fp d c = Bd Letter.par G lam d c) :
    Con Letter.par (mkCx I lo hi G F Fp) lam (WW G Q lam Pal ν F Fp) (fun d p b c => if btF G.R Fp d p b c then 1 else 0) Fp := by
  refine ⟨fun d p b c => (port_dp _ _ _).trans (by have : ∀ x : ZMod 2, x = -x := by decide
                                                   exact this _), fun d p _ _ b' _ c' _ => ?_, fun d j b' _ c' _ => ?_, tem_gen _ hG Fp hB fun p h0 h1 a ha b hb => ?_⟩
  · rw [← fpsum hG (fun i k => Fp (dE d) (fv d p i k)) b' c']
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    unfold btF; simp only [decide_eq_true_eq, ite_and]
    split_ifs <;> first | rfl | simp_all
    rename_i h1 h2 h3
    have := z2 (Fp (dE d) (fv d p (i / G.R) (k / G.R))); rw [if_neg h3] at this; exact this
  · rw [hB _ _ (by rw [(fv_v d _ b' c').1]; exact ep_b _ j)]; exact Bd_lat _ hG.M0 lam d j b' c'
  · rw [mS_sum hG ha hb]
    have ma := mulR hG (show a + 1 ≤ G.M from ha); have mb := mulR hG (show b + 1 ≤ G.M from hb)
    rw [← fpsum hG (fun i k => Fp 2 ![i, k, p]) a b]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hi hk; exact (sW_t hG hN h0 h1 (by omega) (by omega)).2.1
end
end FH.QF
#print axioms FH.QF.tot0
#print axioms FH.QF.con_z
#print axioms FH.QF.con_2
