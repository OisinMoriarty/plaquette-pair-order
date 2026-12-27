/-
FH.QF_Net: **net count and parity of every box of the division vanish** (Theorem D.14, Construction; Gauss' law on the mesh). One statement `net_gen` for an additive function `e` of a letter (occupation number, or parity). No axioms, no `sorry`.
-/
import FH.QF_Cross
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG
variable {ι : Type}
/-- what is used of the inherited record -/
structure Ro (Q : Box) (lam : Record) (S : Set ℝ) : Prop where
  wf : WellFormed Q lam
  half : ∀ a ∈ lam.acts, a.kind = .half
  tm : ∀ a ∈ lam.acts, a.t ∉ S
/-- the plane of the box `Q` on side `j` -/
def ep (M : ℕ) (j : Fin 2) : ℕ := if j = 0 then M else 0
theorem face_Fc {f : Face} (h : f.temporal = false) : ∃ d j, f = QG.Fc d j := by
  cases f
  exacts [⟨0, 1, rfl⟩, ⟨0, 0, rfl⟩, ⟨1, 1, rfl⟩, ⟨1, 0, rfl⟩, by simp [Face.temporal] at h, by simp [Face.temporal] at h]
def co (d : Fin 2) (x : Site) : ℤ := if d = 0 then x.1 else x.2
section
variable {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {s : D.K → ℝ} {lam : Record}
/-- the inherited actions of a box: those on its faces in the faces of `Q` -/
theorem inh_iff (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hR : Ro Q lam (Sm3 D.G)) {a : Action} (ha : a ∈ lam.acts) {d j : Fin 2} (hf : a.f = QG.Fc d j) {i : ι} (hi : i ∈ D.I) :
    inB (D.V ph sd i) a ↔ fp D i d j = ep D.G.M j ∧ (Ap D i (dE (ot d)) 0 ≤ a.foot.1 ∧ a.foot.1 < Ap D i (dE (ot d)) (nn D i (dE (ot d)))) ∧ Ap D i 2 0 ≤ a.foot.2 ∧ a.foot.2 < Ap D i 2 (nn D i 2) := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := hR.wf a ha
  have w5 := w5 (by rw [hR.half a ha]; simp)
  have hk := hR.half a ha
  have l := hF.lt i hi
  have hS := hR.tm a ha
  unfold inB Ap
  rw [show (D.V ph sd i) = D.G.bx ph (sd i) (D.lo i) (D.hi i) from rfl, mem_bx hG l, (bx_x hG l).2.2.2, nn_e (l _).1, nn_e (l _).1]
  have tt : (D.G.bx ph (sd i) (D.lo i) (D.hi i)).t0 < a.t ↔ D.G.T (D.lo i 2 * D.G.R) ≤ a.t := by
    refine ⟨le_of_lt, fun h => lt_of_le_of_ne h fun e => ?_⟩
    have e : D.G.T (D.lo i 2 * D.G.R) = a.t := e
    rcases Nat.eq_zero_or_pos (D.lo i 2) with h0 | h0
    · rw [h0, zero_mul, hG.t0] at e; exact w2.ne e
    · exact hS ⟨D.lo i 2, ⟨h0, (l 2).1.trans_le (l 2).2⟩, e⟩
  rw [tt, add_zero, add_zero]
  have key : ∀ dd : Fin 2, (∀ k, k < D.G.M → D.G.X dd (k * D.G.R) < D.G.X dd ((k + 1) * D.G.R)) := fun dd k hk => by
    have := hG.lt (dE dd) (Nat.lt_succ_self k) hk; rw [PdE, PdE] at this; exact Int.cast_lt.1 this
  have mo : ∀ dd : Fin 2, ∀ {p q : ℕ}, p ≤ q → q ≤ D.G.M → D.G.X dd (p * D.G.R) ≤ D.G.X dd (q * D.G.R) := fun dd p q h h' => by
    have := hG.le (dE dd) h h'; rw [PdE, PdE] at this; exact Int.cast_le.1 this
  -- position in the normal direction
  have nor : ∀ dd : Fin 2, ∀ y : ℤ, (y = D.G.X dd D.G.N - 1 → (D.G.X dd (D.lo i (dE dd) * D.G.R) ≤ y ∧ y < D.G.X dd (D.hi i (dE dd) * D.G.R) ↔ D.hi i (dE dd) = D.G.M)) ∧
      (y = D.G.X dd 0 → (D.G.X dd (D.lo i (dE dd) * D.G.R) ≤ y ∧ y < D.G.X dd (D.hi i (dE dd) * D.G.R) ↔ D.lo i (dE dd) = 0)) := fun dd y => by
    have ll := l (dE dd)
    have k1 := key dd; have m := @mo dd
    constructor
    · intro hy
      have eN : D.G.N = D.G.M * D.G.R := rfl
      constructor
      · rintro ⟨-, h2⟩; by_contra hne
        have a1 := m (show D.hi i (dE dd) ≤ D.G.M by omega) le_rfl
        have a2 := k1 (D.hi i (dE dd)) (by omega); have a3 := m (show D.hi i (dE dd) + 1 ≤ D.G.M by omega) le_rfl
        rw [eN] at hy; omega
      · intro h; rw [h, hy, eN]
        have a2 := k1 (D.lo i (dE dd)) (by omega); have a3 := m (show D.lo i (dE dd) + 1 ≤ D.G.M by omega) le_rfl
        omega
    · intro hy
      constructor
      · rintro ⟨h1, -⟩; by_contra hne
        have a2 := k1 0 hG.M0; have a3 := m (show 0 + 1 ≤ D.lo i (dE dd) by omega) (by omega); rw [zero_mul] at a2; omega
      · intro h; rw [h, hy, zero_mul]
        have a2 := k1 0 hG.M0; have a3 := m (show 0 + 1 ≤ D.hi i (dE dd) by omega) ll.2; rw [zero_mul] at a2; omega
  have n0 := nor 0 a.u.x.1; have n1 := nor 1 a.u.x.2
  simp only [dE, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide)] at n0 n1
  have c0 : ∀ (dd : Fin 2) (n : ℕ) (y : ℤ), ((D.G.X dd n ≤ y) ↔ ((D.G.X dd n : ℤ) : ℝ) ≤ (y : ℝ)) ∧ ((y < D.G.X dd n) ↔ (y : ℝ) < ((D.G.X dd n : ℤ) : ℝ)) := fun dd n y => ⟨Int.cast_le.symm, Int.cast_lt.symm⟩
  rcases f2 d with rfl | rfl <;> rcases f2 j with rfl | rfl <;>
    simp only [QG.Fc, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide)] at hf <;> rw [hf] at w5 <;>
    simp only [ot, dE, fp, ep, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide), w5.1]
  · rw [n0.1 (by rw [hG.x1]; exact w5.2 hk), (c0 1 _ _).1, (c0 1 _ _).2]; exact and_assoc
  · rw [n0.2 (by rw [hG.x0]; exact w5.2 hk), (c0 1 _ _).1, (c0 1 _ _).2]; exact and_assoc
  · rw [n1.1 (by rw [hG.y1]; exact w5.2 hk), (c0 0 _ _).1, (c0 0 _ _).2]; exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
  · rw [n1.2 (by rw [hG.y0]; exact w5.2 hk), (c0 0 _ _).1, (c0 0 _ _).2]; exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
end
/-! ### sums over lists -/
theorem lsum {A B : Type*} [AddCommMonoid B] (l : List A) (p : A → Prop) [DecidablePred p] (g : A → B) : ((l.filter fun a => p a).map g).sum = ∑ n ∈ Finset.univ.filter fun n : Fin l.length => p (l.get n), g (l.get n) := by
  rw [Finset.sum_filter, sum_get l fun a => if p a then g a else 0]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filter_cons]; by_cases h : p a <;> simp [h, ih]
theorem msum {A B κ : Type*} [AddCommMonoid B] (S : Finset κ) (h : κ → A) (g : A → B) {l : List A} (e : (l : Multiset A) = ∑ k ∈ S, {h k}) : (l.map g).sum = ∑ k ∈ S, g (h k) := by
  have : (l.map g).sum = ((l : Multiset A).map g).sum := by rw [Multiset.map_coe, Multiset.sum_coe]
  rw [this, e, map_sum']
  classical
  clear this e
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih]; simp
/-- mesh faces from elementary tiles -/
theorem regr {A : Type*} [AddCommMonoid A] (g : ℕ → A) (R lo n : ℕ) : ∑ b ∈ Finset.range (n * R), g (lo * R + b) = ∑ b' ∈ Finset.Ico lo (lo + n), ∑ b ∈ Finset.Ico (b' * R) ((b' + 1) * R), g b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range]; rw [Nat.succ_mul, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
def fv (d : Fin 2) (p b c : ℕ) : N3 := if d = 0 then ![p, b, c] else ![b, p, c]
/-- outflow of all cells of a box -/
def tri {A : Type*} [AddCommGroup A] (F : Fin 3 → N3 → A) (lo hi : N3) : A := ∑ a ∈ Finset.Ico (lo 0) (hi 0), ∑ b ∈ Finset.Ico (lo 1) (hi 1), ∑ c ∈ Finset.Ico (lo 2) (hi 2), ofl F ![a, b, c]
theorem tri_0 {A : Type*} [AddCommGroup A] {M : ℕ} {F : Fin 3 → N3 → A} (hF : ∀ c ∈ cel M, ofl F c = 0) {lo hi : N3} (h : ∀ k, lo k ≤ hi k ∧ hi k ≤ M) : tri F lo hi = 0 :=
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => hF _ (mem_cel.2 fun k => by
      rw [Finset.mem_Ico] at ha hb hc
      fin_cases k
      · exact ha.2.trans_le (h 0).2
      · exact hb.2.trans_le (h 1).2
      · exact hc.2.trans_le (h 2).2)
/-- Gauss' law for a box of cells -/
theorem gauss {A : Type*} [AddCommGroup A] (F : Fin 3 → N3 → A) {lo hi : N3} (h : ∀ k, lo k ≤ hi k) :
    (∑ d : Fin 2, (∑ b ∈ Finset.Ico (lo (dE (ot d))) (hi (dE (ot d))), ∑ c ∈ Finset.Ico (lo 2) (hi 2), (F (dE d) (fv d (hi (dE d)) b c) - F (dE d) (fv d (lo (dE d)) b c)))) +
      ∑ a ∈ Finset.Ico (lo 0) (hi 0), ∑ b ∈ Finset.Ico (lo 1) (hi 1), (F 2 ![a, b, hi 2] - F 2 ![a, b, lo 2]) = tri F lo hi := by
  have e : ∀ a b c : ℕ, ofl F ![a, b, c] = (F 0 ![a + 1, b, c] - F 0 ![a, b, c]) + (F 1 ![a, b + 1, c] - F 1 ![a, b, c]) + (F 2 ![a, b, c + 1] - F 2 ![a, b, c]) := fun a b c => by
    have n0 : nx 0 ![a, b, c] = ![a + 1, b, c] := by funext k; fin_cases k <;> simp [nx]
    have n1 : nx 1 ![a, b, c] = ![a, b + 1, c] := by funext k; fin_cases k <;> simp [nx]
    have n2 : nx 2 ![a, b, c] = ![a, b, c + 1] := by funext k; fin_cases k <;> simp [nx]
    unfold ofl; rw [Fin.sum_univ_three, n0, n1, n2]
  unfold tri
  simp only [e, Finset.sum_add_distrib]
  rw [Fin.sum_univ_two]
  congr 1
  · congr 1
    · show ∑ b ∈ Finset.Ico (lo 1) (hi 1), ∑ c ∈ Finset.Ico (lo 2) (hi 2), (F 0 ![hi 0, b, c] - F 0 ![lo 0, b, c]) = _
      refine Eq.trans ?_ Finset.sum_comm
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Eq.trans ?_ Finset.sum_comm
      exact Finset.sum_congr rfl fun c _ => (Finset.sum_Ico_sub (fun a => F 0 ![a, b, c]) (h 0)).symm
    · show ∑ a ∈ Finset.Ico (lo 0) (hi 0), ∑ c ∈ Finset.Ico (lo 2) (hi 2), (F 1 ![a, hi 1, c] - F 1 ![a, lo 1, c]) = _
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Eq.trans ?_ Finset.sum_comm
      exact Finset.sum_congr rfl fun c _ => (Finset.sum_Ico_sub (fun b => F 1 ![a, b, c]) (h 1)).symm
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (Finset.sum_Ico_sub (fun c => F 2 ![a, b, c]) (h 2)).symm
/-! ### the law -/
/-- mesh rectangle of sites -/
def mS (G : Gd) (a b : ℕ) : Finset Site := Finset.Ico (G.X 0 (a * G.R)) (G.X 0 ((a + 1) * G.R)) ×ˢ Finset.Ico (G.X 1 (b * G.R)) (G.X 1 ((b + 1) * G.R))
open Classical in
/-- inherited actions on a mesh face of `Q` -/
def mA (G : Gd) (lam : Record) (d j : Fin 2) (b c : ℕ) : List Action := lam.acts.filter fun a => a.f = QG.Fc d j ∧ (G.P (dE (ot d)) (b * G.R) ≤ a.foot.1 ∧ a.foot.1 < G.P (dE (ot d)) ((b + 1) * G.R)) ∧ G.T (c * G.R) ≤ a.foot.2 ∧ a.foot.2 < G.T ((c + 1) * G.R)
/-- **the fluxes `F` on the mesh faces are those of the ports, of the inherited data and of the seam words**; `e` is an additive function of a letter -/
structure Con {A : Type*} [AddCommGroup A] (e : Letter → A) (D : Cx ι) (lam : Record) (W : ℝ → Word) (fa : Fin 2 → ℕ → ℕ → ℕ → A) (F : Fin 3 → N3 → A) : Prop where
  port : ∀ d p b c, ((portLetters (D.fn d p b c) (D.bt d p b c) true).map fun l => e l.2 - e l.1).sum = -fa d p b c
  int : ∀ d p, 0 < p → p < D.G.M → ∀ b' < D.G.M, ∀ c' < D.G.M, ∑ b ∈ Finset.Ico (b' * D.G.R) ((b' + 1) * D.G.R), ∑ c ∈ Finset.Ico (c' * D.G.R) ((c' + 1) * D.G.R), fa d p b c = F (dE d) (fv d p b' c')
  bdl : ∀ (d j : Fin 2), ∀ b' < D.G.M, ∀ c' < D.G.M, ((mA D.G lam d j b' c').map fun a => e a.u.a' - e a.u.a).sum = -(sg j • F (dE d) (fv d (ep D.G.M j) b' c'))
  tem : ∀ p ≤ D.G.M, ∀ a < D.G.M, ∀ b < D.G.M, ∑ x ∈ mS D.G a b, e (W (D.G.T (p * D.G.R)) x) = F 2 ![a, b, p]
section
variable {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {s : D.K → ℝ} {lam : Record} {W : ℝ → Word} {L : List Ev}
/-- the record of a box -/
def rr (D : Cx ι) (ph : Phase) (sd : ι → ℝ) (lam : Record) (W : ℝ → Word) (L : List Ev) (i : ι) : Record := recP (D.V ph sd i) lam L (W (D.V ph sd i).t0) (W (D.V ph sd i).t1)
theorem gmesh (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) {i : ι} (hi : i ∈ D.I) (k : Fin 3) : Gr (fun a => D.G.P k ((D.lo i k + a) * D.G.R)) (D.hi i k - D.lo i k) ℓ :=
  ⟨(hG.gr k).pos, fun a ha => by
    have l := hF.lt i hi k
    have := (hG.gr k).dist (show (D.lo i k + a) * D.G.R ≤ (D.lo i k + (a + 1)) * D.G.R from Nat.mul_le_mul_right _ (by omega)) (mulR hG (by omega))
    have r : (1:ℝ) ≤ ((D.lo i k + (a + 1)) * D.G.R - (D.lo i k + a) * D.G.R : ℕ) := by rw [← Nat.sub_mul, show D.lo i k + (a + 1) - (D.lo i k + a) = 1 by omega, one_mul]; exact_mod_cast hG.R0
    have := (hG.gr k).pos; nlinarith⟩
theorem Apm {i : ι} (hF : Fam D.I D.G.M D.lo D.hi) (hi : i ∈ D.I) (k : Fin 3) : Ap D i k 0 = D.G.P k ((D.lo i k + 0) * D.G.R) ∧ Ap D i k (nn D i k) = D.G.P k ((D.lo i k + (D.hi i k - D.lo i k)) * D.G.R) := by
  have l := hF.lt i hi k
  unfold Ap; rw [nn_e l.1, add_zero, add_zero]; exact ⟨rfl, by congr 2; omega⟩
theorem shift {A : Type*} [AddCommMonoid A] (g : ℕ → A) {lo hi : ℕ} (h : lo ≤ hi) : ∑ a ∈ Finset.range (hi - lo), g (lo + a) = ∑ a ∈ Finset.Ico lo hi, g a := by rw [Finset.sum_Ico_eq_sum_range]
theorem sg_e {A : Type*} [AddCommGroup A] (e : Letter → A) (j : Fin 2) (l : List (Letter × Letter)) : (l.map fun x => e (sw j x).2 - e (sw j x).1).sum = sg j • (l.map fun x => e x.2 - e x.1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]; congr 1; rcases f2 j with rfl | rfl <;> simp [sw, sg]
open Classical in
/-- **total on one face of a box** -/
theorem face_sum {A : Type*} [AddCommGroup A] {e : Letter → A} {fa F} (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) (hL : IsLx D s L) (hR : Ro Q lam (Sm3 D.G)) (hC : Con e D lam W fa F) {i : ι} (hi : i ∈ D.I) (d j : Fin 2) :
    (((rr D ph sd lam W L i).acts.filter fun a => a.f = QG.Fc d j).map fun a => e a.u.a' - e a.u.a).sum = -(sg j • ∑ b ∈ Finset.Ico (D.lo i (dE (ot d))) (D.hi i (dE (ot d))), ∑ c ∈ Finset.Ico (D.lo i 2) (D.hi i 2), F (dE d) (fv d (fp D i d j) b c)) := by
  have l := hF.lt i hi
  have es : (((rr D ph sd lam W L i).acts.filter fun a => a.f = QG.Fc d j).map fun a => e a.u.a' - e a.u.a).sum =
      (((lam.acts.filter fun a => inB (D.V ph sd i) a).filter fun a => a.f = QG.Fc d j).map fun a => e a.u.a' - e a.u.a).sum + (((hv (D.V ph sd i) L).filter fun a => a.f = QG.Fc d j).map fun a => e a.u.a' - e a.u.a).sum := by
    unfold rr recP; rw [List.filter_append, List.map_append, List.sum_append]
  have h1 := hv_face (ph := ph) (sd := sd) hG hF hT hL hi d j fun _ => True
  simp only [and_true] at h1
  have h2 := (msum _ _ (fun a : Action => e a.u.a' - e a.u.a) h1).trans (Finset.sum_congr (s₂ := KK D i d j) (by ext; simp) fun _ _ => rfl)
  have h3 : ((lam.acts.filter fun a => inB (D.V ph sd i) a).filter fun a => a.f = QG.Fc d j) = lam.acts.filter fun a => a.f = QG.Fc d j ∧ inB (D.V ph sd i) a := by
    rw [List.filter_filter]; exact List.filter_congr fun a _ => by rw [Bool.eq_iff_iff]; simp
  rw [es, h3, h2]
  by_cases hp : Inn D i d j
  · have z : (lam.acts.filter fun a => a.f = QG.Fc d j ∧ inB (D.V ph sd i) a) = [] := List.filter_eq_nil_iff.2 fun a ha => by
      simp only [decide_eq_true_eq]; rintro ⟨hf, hb⟩
      have := ((inh_iff hG hF hR ha hf hi).1 hb).1
      have q := hp.1; have q' := hp.2; rw [this] at q q'; unfold ep at q q'; split_ifs at q q' <;> omega
    rw [z, List.map_nil, List.sum_nil, zero_add]
    have f1 := fib (s := KK D i d j) (p := pos D) (q := s) (Ap_g hG hF hi (dE (ot d))) (Ap_g hG hF hi 2) (fun κ hκ => KK_in hG hF hT hi hκ) (fun _ => True) fun κ => e (D.aK s j κ).u.a' - e (D.aK s j κ).u.a
    simp only [Finset.filter_true_of_mem fun _ _ => trivial] at f1
    rw [f1]
    have f2 : ∀ b ∈ Finset.range (nn D i (dE (ot d))), ∀ c ∈ Finset.range (nn D i 2), ∑ κ ∈ tl (KK D i d j) (pos D) s (Ap D i (dE (ot d))) (Ap D i 2) b c, (e (D.aK s j κ).u.a' - e (D.aK s j κ).u.a) = -(sg j • fa d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) := fun b hb c hc => by
      rw [tl_sum hG hF hT hi hp (Finset.mem_range.1 hb) (Finset.mem_range.1 hc) (fun κ => e (D.aK s j κ).u.a' - e (D.aK s j κ).u.a) (fun l => e (sw j l).2 - e (sw j l).1) fun κ => rfl, sg_e, hC.port, smul_neg]
    rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => f2 b hb c hc]
    simp only [Finset.sum_neg_distrib, ← Finset.smul_sum]
    congr 2
    unfold nn
    rw [regr (fun b => ∑ c ∈ Finset.range ((D.hi i 2 - D.lo i 2) * D.G.R), fa d (fp D i d j) b (D.lo i 2 * D.G.R + c)), Nat.add_sub_cancel' (l _).1.le]
    refine Finset.sum_congr rfl fun b' hb' => ?_
    have : ∀ b, ∑ c ∈ Finset.range ((D.hi i 2 - D.lo i 2) * D.G.R), fa d (fp D i d j) b (D.lo i 2 * D.G.R + c) = ∑ c' ∈ Finset.Ico (D.lo i 2) (D.hi i 2), ∑ c ∈ Finset.Ico (c' * D.G.R) ((c' + 1) * D.G.R), fa d (fp D i d j) b c := fun b => by
      rw [regr (fun c => fa d (fp D i d j) b c), Nat.add_sub_cancel' (l _).1.le]
    simp only [this]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    rw [Finset.mem_Ico] at hb' hc'
    exact hC.int d _ hp.1 hp.2 b' (hb'.2.trans_le (l _).2) c' (hc'.2.trans_le (l _).2)
  · have z : KK D i d j = ∅ := Finset.eq_empty_of_forall_notMem fun κ hκ => hp (by
      have := KK_p hi hκ; have h := (Cx.sepK κ).1; unfold Inn; rw [← this]; exact ⟨h.1, h.2.1⟩)
    have pe : fp D i d j = ep D.G.M j := by
      unfold Inn at hp; have ll := l (dE d); unfold fp at hp ⊢; unfold ep
      split_ifs at hp ⊢ <;> omega
    rw [z, Finset.sum_empty, add_zero, lsum]
    have a1 := Apm hF hi (dE (ot d)); have a2 := Apm hF hi 2
    have f1 := fib (s := Finset.univ.filter fun n : Fin lam.acts.length => (lam.acts.get n).f = QG.Fc d j ∧ inB (D.V ph sd i) (lam.acts.get n)) (p := fun n => (lam.acts.get n).foot.1) (q := fun n => (lam.acts.get n).foot.2) (gmesh hG hF hi (dE (ot d))) (gmesh hG hF hi 2) (fun n hn => by
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hn
      have := (inh_iff hG hF hR (List.get_mem _ _) h1 hi).1 h2
      rw [a1.1, a1.2, a2.1, a2.2] at this; exact this.2) (fun _ => True) fun n => e (lam.acts.get n).u.a' - e (lam.acts.get n).u.a
    simp only [Finset.filter_true_of_mem fun _ _ => trivial] at f1
    rw [f1, pe]
    have f2 : ∀ b ∈ Finset.range (D.hi i (dE (ot d)) - D.lo i (dE (ot d))), ∀ c ∈ Finset.range (D.hi i 2 - D.lo i 2), ∑ n ∈ tl (Finset.univ.filter fun n : Fin lam.acts.length => (lam.acts.get n).f = QG.Fc d j ∧ inB (D.V ph sd i) (lam.acts.get n)) (fun n => (lam.acts.get n).foot.1) (fun n => (lam.acts.get n).foot.2)
        (fun a => D.G.P (dE (ot d)) ((D.lo i (dE (ot d)) + a) * D.G.R)) (fun a => D.G.P 2 ((D.lo i 2 + a) * D.G.R)) b c, (e (lam.acts.get n).u.a' - e (lam.acts.get n).u.a) = -(sg j • F (dE d) (fv d (ep D.G.M j) (D.lo i (dE (ot d)) + b) (D.lo i 2 + c))) := fun b hb c hc => by
      rw [Finset.mem_range] at hb hc
      rw [← hC.bdl d j _ (by have := (l (dE (ot d))).2; omega) _ (by have := (l 2).2; omega)]
      unfold mA; rw [lsum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [tl, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h3, h4⟩
      · rintro ⟨h1, h3, h4⟩
        refine ⟨⟨h1, (inh_iff hG hF hR (List.get_mem _ _) h1 hi).2 ⟨pe, ?_⟩⟩, h3, h4⟩
        rw [a1.1, a1.2, a2.1, a2.2]
        have g1 := gmesh hG hF hi (dE (ot d)); have g2 := gmesh hG hF hi 2
        exact ⟨⟨(g1.mono (Nat.zero_le b) hb.le).trans h3.1, h3.2.trans_le (g1.mono (show b + 1 ≤ _ from hb) le_rfl)⟩, (g2.mono (Nat.zero_le c) hc.le).trans h4.1, h4.2.trans_le (g2.mono (show c + 1 ≤ _ from hc) le_rfl)⟩
    rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => f2 b hb c hc]
    simp only [Finset.sum_neg_distrib, ← Finset.smul_sum]
    congr 2
    rw [← shift _ (l (dE (ot d))).1.le]
    exact Finset.sum_congr rfl fun b _ => shift (fun c => F (dE d) (fv d (ep D.G.M j) (D.lo i (dE (ot d)) + b) c)) (l 2).1.le
/-- total of a word on the sites of a box -/
theorem word_sum {A : Type*} [AddCommMonoid A] (g : Site → A) (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) {i : ι} (hi : i ∈ D.I) :
    ∑ x ∈ (D.V ph sd i).sites, g x = ∑ a ∈ Finset.Ico (D.lo i 0) (D.hi i 0), ∑ b ∈ Finset.Ico (D.lo i 1) (D.hi i 1), ∑ x ∈ mS D.G a b, g x := by
  classical
  have l := hF.lt i hi
  have a1 := Apm hF hi 0; have a2 := Apm hF hi 1
  have m : ∀ x, x ∈ (D.V ph sd i).sites ↔ ((D.G.P 0 ((D.lo i 0 + 0) * D.G.R) ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < D.G.P 0 ((D.lo i 0 + (D.hi i 0 - D.lo i 0)) * D.G.R)) ∧ D.G.P 1 ((D.lo i 1 + 0) * D.G.R) ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) < D.G.P 1 ((D.lo i 1 + (D.hi i 1 - D.lo i 1)) * D.G.R)) := fun x => by
    rw [Nat.add_sub_cancel' (l 0).1.le, Nat.add_sub_cancel' (l 1).1.le]
    refine (mem_bx hG l).trans ?_
    show _ ↔ (((D.G.X 0 _ : ℤ) : ℝ) ≤ _ ∧ _ < ((D.G.X 0 _ : ℤ) : ℝ)) ∧ ((D.G.X 1 _ : ℤ) : ℝ) ≤ _ ∧ _ < ((D.G.X 1 _ : ℤ) : ℝ)
    simp only [Int.cast_le, Int.cast_lt, add_zero]
  have f1 := fib (s := (D.V ph sd i).sites) (p := fun x => (x.1 : ℝ)) (q := fun x => (x.2 : ℝ)) (gmesh hG hF hi 0) (gmesh hG hF hi 1) (fun x hx => (m x).1 hx) (fun _ => True) g
  simp only [Finset.filter_true_of_mem fun _ _ => trivial] at f1
  rw [f1, ← shift _ (l 0).1.le]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← shift _ (l 1).1.le]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr ?_ fun _ _ => rfl
  rw [Finset.mem_range] at ha hb
  have g1 := gmesh hG hF hi 0; have g2 := gmesh hG hF hi 1
  ext x; simp only [tl, Finset.mem_filter, mS, Finset.mem_product, Finset.mem_Ico]
  have c : ((D.G.P 0 ((D.lo i 0 + a) * D.G.R) ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < D.G.P 0 ((D.lo i 0 + (a + 1)) * D.G.R)) ∧ D.G.P 1 ((D.lo i 1 + b) * D.G.R) ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) < D.G.P 1 ((D.lo i 1 + (b + 1)) * D.G.R)) ↔
      (D.G.X 0 ((D.lo i 0 + a) * D.G.R) ≤ x.1 ∧ x.1 < D.G.X 0 ((D.lo i 0 + a + 1) * D.G.R)) ∧ D.G.X 1 ((D.lo i 1 + b) * D.G.R) ≤ x.2 ∧ x.2 < D.G.X 1 ((D.lo i 1 + b + 1) * D.G.R) := by
    show (((D.G.X 0 _ : ℤ) : ℝ) ≤ _ ∧ _ < ((D.G.X 0 _ : ℤ) : ℝ)) ∧ ((D.G.X 1 _ : ℤ) : ℝ) ≤ _ ∧ _ < ((D.G.X 1 _ : ℤ) : ℝ) ↔ _
    simp only [Int.cast_le, Int.cast_lt]; rfl
  rw [← c]
  refine ⟨fun h => h.2, fun h => ⟨(m x).2 ⟨⟨(g1.mono (Nat.zero_le a) ha.le).trans h.1.1, h.1.2.trans_le (g1.mono (show a + 1 ≤ _ from ha) le_rfl)⟩, (g2.mono (Nat.zero_le b) hb.le).trans h.2.1, h.2.2.trans_le (g2.mono (show b + 1 ≤ _ from hb) le_rfl)⟩, h⟩⟩
theorem split4 {A B : Type*} [AddCommMonoid B] (l : List Action) (h : ∀ a ∈ l, a.f.temporal = false) (g : Action → B) : (l.map g).sum = ∑ d : Fin 2, ∑ j : Fin 2, ((l.filter fun a => a.f = QG.Fc d j).map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨d, j, hd⟩ := face_Fc (h a List.mem_cons_self)
    rw [List.map_cons, List.sum_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    have : ∀ d' j', (((a :: l).filter fun a => a.f = QG.Fc d' j').map g).sum = (if d' = d ∧ j' = j then g a else 0) + ((l.filter fun a => a.f = QG.Fc d' j').map g).sum := fun d' j' => by
      rw [List.filter_cons]
      by_cases hh : d' = d ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := hh; simp [hd]
      · rw [if_neg hh, if_neg (by simp only [decide_eq_true_eq]; rw [hd]; exact fun h => hh ⟨(Fc_inj h).1.symm, (Fc_inj h).2.symm⟩), zero_add]
    simp only [this, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _) fun d' _ hne => Finset.sum_eq_zero fun j' _ => if_neg fun h => hne h.1, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun j' _ hne => if_neg fun h => hne h.2, if_pos ⟨rfl, rfl⟩]
theorem hv_lat (B : Box) (L : List Ev) : ∀ a ∈ hv B L, a.f.temporal = false ∧ a.kind = .half := fun a ha => by
  obtain ⟨y, -, h⟩ := List.mem_flatMap.1 ha
  unfold hv1 at h; split at h
  · split_ifs at h <;> simp at h <;> rw [h] <;> simp [Face.temporal]
  · simp at h
/-- **net flux: the outflow of the table** -/
theorem net_gen {A : Type} [AddCommGroup A] {e : Letter → A} {fa F} (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) (hL : IsLx D s L) (hR : Ro Q lam (Sm3 D.G)) (hC : Con e D lam W fa F) {i : ι} (hi : i ∈ D.I) :
    ∑ x ∈ (D.V ph sd i).sites, e ((rr D ph sd lam W L i).whi x) - ∑ x ∈ (D.V ph sd i).sites, e ((rr D ph sd lam W L i).wlo x) - ((rr D ph sd lam W L i).acts.map fun a => e a.u.a' - e a.u.a).sum = tri F (D.lo i) (D.hi i) := by
  classical
  have l := hF.lt i hi
  have hl : ∀ a ∈ (rr D ph sd lam W L i).acts, a.f.temporal = false := fun a ha => by
    rcases List.mem_append.1 ha with h | h
    · have := List.mem_of_mem_filter h; exact ((hR.wf a this).2.2.2.1 (hR.half a this)).1
    · exact (hv_lat _ _ a h).1
  have G := gauss F (lo := D.lo i) (hi := D.hi i) fun k => (l k).1.le
  rw [split4 (A := A) _ hl]
  simp only [face_sum hG hF hT hL hR hC hi]
  have t0 : (rr D ph sd lam W L i).wlo = W (D.G.T (D.lo i 2 * D.G.R)) := rfl
  have t1 : (rr D ph sd lam W L i).whi = W (D.G.T (D.hi i 2 * D.G.R)) := by unfold rr recP; rw [show (D.V ph sd i).t1 = _ from (bx_x hG l).2.2.2]
  rw [t0, t1, word_sum _ hG hF hi, word_sum _ hG hF hi]
  have w : ∀ p ≤ D.G.M, ∑ a ∈ Finset.Ico (D.lo i 0) (D.hi i 0), ∑ b ∈ Finset.Ico (D.lo i 1) (D.hi i 1), ∑ x ∈ mS D.G a b, e (W (D.G.T (p * D.G.R)) x) = ∑ a ∈ Finset.Ico (D.lo i 0) (D.hi i 0), ∑ b ∈ Finset.Ico (D.lo i 1) (D.hi i 1), F 2 ![a, b, p] := fun p hp =>
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
      rw [Finset.mem_Ico] at ha hb; exact hC.tem p hp a (ha.2.trans_le (l 0).2) b (hb.2.trans_le (l 1).2)
  rw [w _ (l 2).2, w _ ((l 2).1.le.trans (l 2).2), ← G]
  simp only [Fin.sum_univ_two, Finset.sum_sub_distrib]
  have f0 : ∀ d, fp D i d 0 = D.hi i (dE d) := fun d => if_pos rfl
  have f1 : ∀ d, fp D i d 1 = D.lo i (dE d) := fun d => if_neg (by decide)
  have s0 : sg 0 = 1 := rfl
  have s1 : sg 1 = -1 := rfl
  simp only [f0, f1, s0, s1, one_smul, neg_smul, neg_neg]; abel
end
end FH.QF
#print axioms FH.QF.net_gen
