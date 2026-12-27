/-
FH.QF_Rec: the record of a box of the division is well-formed, and two actions at one site are separated. No axioms, no `sorry`.
-/
import FH.QF_Tem
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
variable {ι : Type} {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {s : D.K → ℝ} {lam : Record} {W : ℝ → Word} {L : List Ev}
theorem let2 {F : ℤ} {π : Bool} {l : Letter × Letter} (hl : l ∈ portLetters F π true) : |l.2.n - l.1.n| = 1 := by
  unfold portLetters at hl
  rcases List.mem_append.1 hl with hl | hl
  · have := (List.mem_replicate.1 hl).2; split_ifs at this <;> rw [this] <;> norm_num [Letter.n]
  · cases π <;> simp at hl; rcases hl with hl | hl <;> rw [hl] <;> norm_num [Letter.n]
/-- members of the new half-actions -/
theorem mem_hv1 (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) {i : ι} (hi : i ∈ D.I) (κ : D.K) (a : Action) :
    a ∈ hv1 (D.V ph sd i) (s κ, D.evK κ) ↔ ∃ j : Fin 2, D.InB i (cS D.G.R (D.tt κ.1) j) ∧ a = D.aK s j κ := by
  classical
  have m := hT.mid κ; have g := Pal.hgap
  have h := hv1_x (ph := ph) (sd := sd) hG hF (Cx.sepK κ) (D.lt κ) (t := s κ) ⟨by show D.G.T κ.1.2.2.2 < _; linarith, by show _ < D.G.T (κ.1.2.2.2 + 1); linarith⟩ hi
  rw [← Multiset.mem_coe, show hv1 (D.V ph sd i) (s κ, D.evK κ) = hv1 (D.V ph sd i) (s κ, D.ev (D.tt κ.1) (D.lt κ)) from rfl, h, Multiset.mem_sum]
  constructor
  · rintro ⟨j, -, hj⟩; split_ifs at hj with c
    · exact ⟨j, c, Multiset.mem_singleton.1 hj⟩
    · simp at hj
  · rintro ⟨j, c, rfl⟩; exact ⟨j, Finset.mem_univ _, by rw [if_pos c]; exact Multiset.mem_singleton_self _⟩
theorem hv1_len (V : Box) (y : Ev) : (hv1 V y).length ≤ 1 := by unfold hv1; split <;> (try split_ifs) <;> simp
theorem Lperm (hL : IsLx D s L) : L.Perm ((Finset.univ : Finset D.K).toList.map fun κ => (s κ, D.evK κ)) := by
  refine Multiset.coe_eq_coe.1 ?_
  rw [hL, ← Multiset.map_coe, Finset.coe_toList]
theorem mem_hv (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) (hL : IsLx D s L) {i : ι} (hi : i ∈ D.I) (a : Action) :
    a ∈ hv (D.V ph sd i) L ↔ ∃ (κ : D.K) (j : Fin 2), D.InB i (cS D.G.R (D.tt κ.1) j) ∧ a = D.aK s j κ := by
  unfold hv; rw [((Lperm hL).flatMap_right _).mem_iff, List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨κ, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨j, h⟩ := (mem_hv1 hG hF hT hi κ a).1 h; exact ⟨κ, j, h⟩
  · rintro ⟨κ, j, h⟩
    exact ⟨_, List.mem_map.2 ⟨κ, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩, (mem_hv1 hG hF hT hi κ a).2 ⟨j, h⟩⟩
theorem half_rr (hR : Ro Q lam (Sm3 D.G)) (i : ι) : ∀ a ∈ (rr D ph sd lam W L i).acts, a.kind = .half := fun a ha => by
  rcases List.mem_append.1 ha with h | h
  · exact hR.half a (List.mem_of_mem_filter h)
  · exact (hv_lat _ _ a h).2
theorem lat_rr (hR : Ro Q lam (Sm3 D.G)) (i : ι) : ∀ a ∈ (rr D ph sd lam W L i).acts, a.f.temporal = false := fun a ha => by
  rcases List.mem_append.1 ha with h | h
  · have := List.mem_of_mem_filter h; exact ((hR.wf a this).2.2.2.1 (hR.half a this)).1
  · exact (hv_lat _ _ a h).1
theorem KKm {i : ι} {κ : D.K} {j : Fin 2} (h : D.InB i (cS D.G.R (D.tt κ.1) j)) : κ ∈ KK D i κ.1.1 j := by
  classical
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, h⟩
/-- **the records are well-formed** -/
theorem wf_rr (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) (hL : IsLx D s L) (hR : Ro Q lam (Sm3 D.G)) {i : ι} (hi : i ∈ D.I) : WellFormed (D.V ph sd i) (rr D ph sd lam W L i) := fun a ha => by
  classical
  have l := hF.lt i hi
  have DD := (lay_of (ph := ph) (sd := sd) hG hF).D
  obtain ⟨ex, ey, -, et⟩ := bx_x (ph := ph) (s := sd i) hG l
  have ex : (D.V ph sd i).x1 + (D.V ph sd i).L1 = D.G.X 0 (D.hi i 0 * D.G.R) := ex
  have ey : (D.V ph sd i).x2 + (D.V ph sd i).L2 = D.G.X 1 (D.hi i 1 * D.G.R) := ey
  have mo : ∀ (d : Fin 2) {p q : ℕ}, p ≤ q → q ≤ D.G.N → D.G.X d p ≤ D.G.X d q := fun d p q h h' => by
    have := (hG.gr (dE d)).mono h h'; rw [PdE, PdE] at this; exact Int.cast_le.1 this
  have qx0 : Q.x1 ≤ (D.V ph sd i).x1 := by rw [← hG.x0]; exact mo 0 (Nat.zero_le _) (mulR hG ((l 0).1.le.trans (l 0).2))
  have qy0 : Q.x2 ≤ (D.V ph sd i).x2 := by rw [← hG.y0]; exact mo 1 (Nat.zero_le _) (mulR hG ((l 1).1.le.trans (l 1).2))
  have qx1 : (D.V ph sd i).x1 + (D.V ph sd i).L1 ≤ Q.x1 + Q.L1 := by rw [ex, ← hG.x1]; exact mo 0 (mulR hG (l 0).2) le_rfl
  have qy1 : (D.V ph sd i).x2 + (D.V ph sd i).L2 ≤ Q.x2 + Q.L2 := by rw [ey, ← hG.y1]; exact mo 1 (mulR hG (l 1).2) le_rfl
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨m, hb⟩ := List.mem_filter.1 h
    obtain ⟨b1, b2, b3⟩ := of_decide_eq_true hb
    obtain ⟨w1, w2, w3, w4, w5⟩ := hR.wf a m
    refine ⟨b1, b2, b3, w4, fun hk => ?_⟩
    have w5 := w5 hk
    simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at b1
    generalize a.f = f at w5 ⊢
    cases f <;> simp only at w5 ⊢ <;> first | exact w5 | exact ⟨w5.1, fun hh => by have := w5.2 hh; omega⟩
  · obtain ⟨κ, j, hc, rfl⟩ := (mem_hv hG hF hT hL hi a).1 h
    have mm := hT.mid κ; have gg := Pal.hgap
    have S := (st_in (ph := ph) (sd := sd) hG hF (Cx.sepK κ).1 (t := s κ) ⟨by show D.G.T κ.1.2.2.2 < _; linarith, by show _ < D.G.T (κ.1.2.2.2 + 1); linarith⟩ hi j).1.1 hc
    refine ⟨S.1, S.2.1, S.2.2, fun _ => ⟨by show (QG.Fc κ.1.1 j).temporal = false; exact Fc_lat _ _, ?_⟩, fun _ => ?_⟩
    · have := let2 (Cx.ltm κ)
      show |(sw j (D.lt κ)).2.n - (sw j (D.lt κ)).1.n| = 1
      rcases f2 j with rfl | rfl
      · exact this
      · simp only [sw, one_ne_zero, if_false, Prod.fst_swap, Prod.snd_swap]; rw [abs_sub_comm]; exact this
    · have hp : κ ∈ KK D i κ.1.1 j := KKm hc
      have hp := KK_p hi hp
      have ux : (D.aK s j κ).u.x = D.st (D.tt κ.1) j := rfl
      have uf : (D.aK s j κ).f = QG.Fc κ.1.1 j := rfl
      have ut : (D.aK s j κ).foot = faceFoot (QG.Fc κ.1.1 j) (D.st (D.tt κ.1) j) (s κ) := rfl
      have u3 : (D.aK s j κ).t = s κ := rfl
      rw [ux, uf, ut, u3]
      unfold Cx.st mk2; simp only [Cx.tt]; rw [hp]
      rcases f2 κ.1.1 with h | h <;> rw [h] <;> rcases f2 j with rfl | rfl <;> simp only [QG.Fc, fp, dE, faceFoot, if_true, one_ne_zero, if_false, true_and, Fin.val_zero, Fin.val_one] <;> intro _
      · rw [ex]; push_cast; ring
      · show D.G.X 0 (D.lo i 0 * D.G.R) - 1 + ((1:ℕ):ℤ) = D.G.X 0 (D.lo i 0 * D.G.R); push_cast; ring
      · rw [ey]; push_cast; ring
      · show D.G.X 1 (D.lo i 1 * D.G.R) - 1 + ((1:ℕ):ℤ) = D.G.X 1 (D.lo i 1 * D.G.R); push_cast; ring
open Classical in
/-- **separation of the actions of a box** for any relation that holds between the inherited actions, between new and inherited ones, and between new ones -/
theorem pw_rr (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) (hL : IsLx D s L) {i : ι} (hi : i ∈ D.I) (r : Action → Action → Prop) (rs : ∀ a b, r a b → r b a)
    (h1 : (lam.acts.filter fun a => inB (D.V ph sd i) a).Pairwise r) (h2 : ∀ κ j, D.InB i (cS D.G.R (D.tt κ.1) j) → ∀ b ∈ lam.acts.filter fun a => inB (D.V ph sd i) a, r (D.aK s j κ) b)
    (h3 : ∀ κ κ' j j', κ ≠ κ' → D.InB i (cS D.G.R (D.tt κ.1) j) → D.InB i (cS D.G.R (D.tt κ'.1) j') → r (D.aK s j κ) (D.aK s j' κ')) : (rr D ph sd lam W L i).acts.Pairwise r := by
  refine List.pairwise_append.2 ⟨h1, ?_, fun a ha b hb => ?_⟩
  · have p := (Lperm hL).flatMap_right (hv1 (D.V ph sd i))
    unfold hv; rw [p.pairwise_iff fun {a b} h => rs a b h, List.pairwise_flatMap]
    refine ⟨fun y _ => ?_, ?_⟩
    · have := hv1_len (D.V ph sd i) y
      match hv1 (D.V ph sd i) y, this with
      | [], _ => exact List.Pairwise.nil
      | [a], _ => exact List.pairwise_singleton _ _
    · refine List.pairwise_map.2 ((Finset.nodup_toList _).imp fun {κ κ'} hne a ha b hb => ?_)
      obtain ⟨j, c, rfl⟩ := (mem_hv1 hG hF hT hi κ a).1 ha
      obtain ⟨j', c', rfl⟩ := (mem_hv1 hG hF hT hi κ' b).1 hb
      exact h3 κ κ' j j' hne c c'
  · obtain ⟨κ, j, c, rfl⟩ := (mem_hv hG hF hT hL hi b).1 hb
    exact rs _ _ (h2 κ j c a ha)
/-- two new actions at one site of a box have different slots or different elementary intervals -/
theorem gap_new (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) {i : ι} (hi : i ∈ D.I) {κ κ' : D.K} {j j' : Fin 2} (hne : κ ≠ κ') (hc : D.InB i (cS D.G.R (D.tt κ.1) j)) (hc' : D.InB i (cS D.G.R (D.tt κ'.1) j')) (hx : D.st (D.tt κ.1) j = D.st (D.tt κ'.1) j') : Pal.gap ≤ |s κ - s κ'| := by
  have g := Pal.hgap; have len := Pal.hlen
  have m := hT.mid κ; have m' := hT.mid κ'
  rcases lt_trichotomy (κ.1.2.2.2 : ℕ) κ'.1.2.2.2 with h | h | h
  · have := (hG.gr 2).mono (show (κ.1.2.2.2 : ℕ) + 1 ≤ κ'.1.2.2.2 by omega) κ'.1.2.2.2.2.le
    have : D.G.T (κ.1.2.2.2 + 1) ≤ D.G.T κ'.1.2.2.2 := this
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · -- one interval: the slots differ
    have sl : D.slot κ ≠ D.slot κ' := fun e => by
      unfold Cx.slot at e
      have b1 := κ.1.1.2; have b2 := κ'.1.1.2
      have ed : κ.1.1 = κ'.1.1 := Fin.ext (by omega)
      have e2 : (κ.2 : ℕ) = κ'.2 := by omega
      have p1 : (κ.1.2.1 : ℕ) = fp D i κ.1.1 j := KK_p hi (KKm hc)
      have p2 : (κ'.1.2.1 : ℕ) = fp D i κ'.1.1 j' := KK_p hi (KKm hc')
      have co : D.G.X κ.1.1 (κ.1.2.1 * D.G.R) + (j : ℤ) = D.G.X κ.1.1 (κ'.1.2.1 * D.G.R) + (j' : ℤ) ∧ D.G.X (ot κ.1.1) κ.1.2.2.1 = D.G.X (ot κ.1.1) κ'.1.2.2.1 := by
        unfold Cx.st mk2 at hx; simp only [Cx.tt] at hx; rw [← ed] at hx
        rcases f2 κ.1.1 with h | h <;> rw [h] at hx ⊢ <;> simp only [if_true, one_ne_zero, if_false, Prod.mk.injEq] at hx <;> constructor <;> first | exact hx.2 | exact hx.1 | (have := hx.1; omega) | (have := hx.2; omega)
      have inj : ∀ (d : Fin 2) {p q : ℕ}, p < D.G.N + 1 → q < D.G.N + 1 → p < q → D.G.X d p + 16 ≤ D.G.X d q := fun d p q h1 h2 h3 => by
        have a := Xm hG d (show p < D.G.N by omega)
        have := (hG.gr (dE d)).mono (show p + 1 ≤ q by omega) (by omega); rw [PdE, PdE] at this
        exact a.trans (Int.cast_le.1 this)
      have eb : (κ.1.2.2.1 : ℕ) = κ'.1.2.2.1 := by
        have h1 := κ.1.2.2.1.2; have h2 := κ'.1.2.2.1.2
        rcases lt_trichotomy (κ.1.2.2.1 : ℕ) κ'.1.2.2.1 with h | h | h
        · have := inj (ot κ.1.1) (by omega) (by omega) h; omega
        · exact h
        · have := inj (ot κ.1.1) (by omega) (by omega) h; omega
      have ep : (κ.1.2.1 : ℕ) = κ'.1.2.1 := by
        have h1 := mulR hG κ.1.2.1.2.le; have h2 := mulR hG κ'.1.2.1.2.le
        have j1 := j.2; have j2 := j'.2
        rcases lt_trichotomy (κ.1.2.1 : ℕ) κ'.1.2.1 with h | h | h
        · have := inj κ.1.1 (by omega) (by omega) (Nat.mul_lt_mul_of_pos_right h hG.R0); omega
        · exact h
        · have := inj κ.1.1 (by omega) (by omega) (Nat.mul_lt_mul_of_pos_right h hG.R0); omega
      have eq : κ.1 = κ'.1 := Prod.ext ed (Prod.ext (Fin.ext ep) (Prod.ext (Fin.ext eb) (Fin.ext h)))
      obtain ⟨τ, r⟩ := κ; obtain ⟨τ', r'⟩ := κ'; simp only at eq e2; subst eq
      exact hne (by rw [Fin.ext e2])
    have a := hT.s1 κ; have b := hT.s2 κ; have a' := hT.s1 κ'; have b' := hT.s2 κ'
    rw [← h] at a' b'
    have mono : ∀ {x y : ℕ}, x < y → Pal.lo x + Pal.len + Pal.gap ≤ Pal.lo y := fun {x y} hxy => lo_mono Pal hxy
    rcases Nat.lt_or_gt_of_ne sl with q | q
    · have := mono q; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · have := mono q; exact le_trans (by linarith) (le_abs_self _)
  · have := (hG.gr 2).mono (show (κ'.1.2.2.2 : ℕ) + 1 ≤ κ.1.2.2.2 by omega) κ.1.2.2.2.2.le
    have : D.G.T (κ'.1.2.2.2 + 1) ≤ D.G.T κ.1.2.2.2 := this
    exact le_trans (by linarith) (le_abs_self _)
end FH.QF
#print axioms FH.QF.wf_rr
#print axioms FH.QF.pw_rr
#print axioms FH.QF.gap_new
