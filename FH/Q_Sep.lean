/-
FH.Q_Sep: distances of the crossing times: from the elementary planes, from each other at one site (`SiteGap`), from the inherited times. No axioms, no `sorry`.
-/
import FH.Q_Child
import FH.X_D8
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {Pal : Palette} {Q : Box} {lam : Record} {D : PD} {s : D.K → ℝ}
theorem gap_plane (hT : Tim D Pal Q s) (κ : D.K) (m : ℕ) : Pal.gap ≤ |s κ - tplane Q (D.J + 1) m| := by
  obtain ⟨a, b⟩ := hT.mid κ
  unfold base at a
  rcases Nat.lt_or_ge (2 ^ D.J * (κ.1.1.2.2 : ℕ) + κ.1.2.2) m with h | h
  · have := tplane_le Q (D.J + 1) (show 2 ^ D.J * (κ.1.1.2.2 : ℕ) + κ.1.2.2 + 1 ≤ m from h)
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have := tplane_le Q (D.J + 1) h
    exact le_trans (by linarith) (le_abs_self _)
theorem gap_site (h : Big Q) (hW : Wid Q D.J) (hT : Tim D Pal Q s) {κ κ' : D.K} (hne : κ ≠ κ') {i i' : Fin 2} (hv : cv κ.1.1 i = cv κ'.1.1 i') (hs : site Q D.J (lo2 D κ.1) i = site Q D.J (lo2 D κ'.1) i') :
    Pal.gap ≤ |s κ - s κ'| := by
  have g := Pal.hgap
  have far : ∀ κ κ' : D.K, 2 ^ D.J * (κ.1.1.2.2 : ℕ) + κ.1.2.2 < 2 ^ D.J * (κ'.1.1.2.2 : ℕ) + κ'.1.2.2 → Pal.gap ≤ |s κ - s κ'| := fun κ κ' hlt => by
    have a := (hT.mid κ).2; have b := (hT.mid κ').1
    have c := tplane_le Q (D.J + 1) (show 2 ^ D.J * (κ.1.1.2.2 : ℕ) + κ.1.2.2 + 1 ≤ _ from hlt)
    unfold base at b
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  rcases lt_trichotomy (2 ^ D.J * (κ.1.1.2.2 : ℕ) + κ.1.2.2) (2 ^ D.J * (κ'.1.1.2.2 : ℕ) + κ'.1.2.2) with hm | hm | hm
  · exact far _ _ hm
  swap
  · rw [abs_sub_comm]; exact far _ _ hm
  have hb : base D Q κ = base D Q κ' := by unfold base; rw [hm]
  have near : ∀ κ κ' : D.K, base D Q κ = base D Q κ' → slot D κ < slot D κ' → Pal.gap ≤ |s κ - s κ'| := fun κ κ' hb hlt => by
    have a := hT.s2 κ; have b := hT.s1 κ'; have c := lo_mono Pal hlt
    rw [hb] at a; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  rcases lt_trichotomy (slot D κ) (slot D κ') with hl | hl | hl
  · exact near _ _ hb hl
  swap
  · rw [abs_sub_comm]; exact near _ _ hb.symm hl
  exfalso
  obtain ⟨⟨⟨d, p, q⟩, k1, k2⟩, r⟩ := κ; obtain ⟨⟨⟨d', p', q'⟩, l1, l2⟩, r'⟩ := κ'
  simp only [slot] at hl; simp only at hm
  have dd : d = d' := by ext; have := d.2; have := d'.2; omega
  subst dd
  have rr : (r : ℕ) = r' := by omega
  have q0 := congrArg (fun v : V8 => v.2.2) hv; simp only [cv_c] at q0; subst q0
  have kk : k2 = l2 := by ext; omega
  subst kk
  have pi : p = p' ∧ i = i' := by unfold cv at hv; split_ifs at hv <;> simpa [and_comm] using hv
  obtain ⟨rfl, rfl⟩ := pi
  have cc : cor Q D.J ((d, p, q), (k1 : ℕ)) = cor Q D.J ((d, p, q), (l1 : ℕ)) := by
    simp only [site, lo2] at hs; split_ifs at hs <;> simpa using hs
  have k11 : k1 = l1 := by
    have st : ∀ k l : Fin (2 ^ D.J), k < l → cor Q D.J ((d, p, q), (k : ℕ)) < cor Q D.J ((d, p, q), (l : ℕ)) := fun k l hkl => by
      have hle : 2 ^ D.J * (p : ℕ) + k + 1 ≤ 2 ^ D.J * p + l := by have : (k : ℕ) < l := hkl; omega
      unfold cor; simp only
      split_ifs
      · have H : Halving fun j k => (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k : ℝ) := halving_x _ _ _ _ h.lat.2.1 h.lat.2.2.2
        have := Int.cast_le.1 (H.monotone (D.J + 1) hle); have w := hW.y _ (ix_lt p k.2); omega
      · have H : Halving fun j k => (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k : ℝ) := halving_x _ _ _ _ h.lat.1 h.lat.2.2.1
        have := Int.cast_le.1 (H.monotone (D.J + 1) hle); have w := hW.x _ (ix_lt p k.2); omega
    rcases lt_trichotomy k1 l1 with h1 | h1 | h1
    · exact absurd cc (st _ _ h1).ne
    · exact h1
    · exact absurd cc (st _ _ h1).ne'
  subst k11
  exact hne (by rw [Fin.ext rr])
/-- the list of the crossings in an order `eq` -/
def lK (Q : Box) (s : D.K → ℝ) {m : ℕ} (eq : Fin m ≃ D.K) : List Ev := lst (fun i => s (eq i)) fun i => evK D Q (eq i)
theorem lK_isL {m : ℕ} (eq : Fin m ≃ D.K) : IsL D Q s (lK Q s eq) := by
  unfold IsL lK
  rw [lst_ms]; unfold ms
  have : (Finset.univ : Finset D.K).val = (Finset.univ : Finset (Fin m)).val.map eq := by
    rw [← Finset.map_univ_equiv eq]; rfl
  rw [this, Multiset.map_map]; rfl
/-- a relation between any two new actions of a child -/
theorem new_pair (h : Big Q) (hW : Wid Q D.J) (hT : Tim D Pal Q s) {m : ℕ} (eq : Fin m ≃ D.K) (v : V8) {R : Action → Action → Prop}
    (hR : ∀ κ κ' : D.K, κ ≠ κ' → ∀ i i', v = cv κ.1.1 i → v = cv κ'.1.1 i' → R (aK D Q s i κ) (aK D Q s i' κ')) : (hv (ch Q v) (lK Q s eq)).Pairwise R := by
  classical
  have el : ∀ κ : D.K, ∀ a ∈ hv1 (ch Q v) (s κ, evK D Q κ), ∃ i, v = cv κ.1.1 i ∧ a = aK D Q s i κ := fun κ a ha => by
    have : a ∈ ((hv1 (ch Q v) (s κ, evK D Q κ) : List Action) : Multiset Action) := ha
    have e := hv1_ev h hW (τ := lo2 D κ.1) κ.1.2.1.2 (lt' D κ) (hT.lay κ) v
    rw [show ((hv1 (ch Q v) (s κ, evK D Q κ) : List Action) : Multiset Action) = _ from e, Multiset.mem_sum] at this
    obtain ⟨i, -, h2⟩ := this
    split_ifs at h2 with h3
    · exact ⟨i, h3, Multiset.mem_singleton.1 h2⟩
    · simp at h2
  unfold hv lK
  rw [List.pairwise_flatMap]
  refine ⟨fun y _ => ?_, ?_⟩
  · have : (hv1 (ch Q v) y).length ≤ 1 := by unfold hv1; split <;> (try split_ifs) <;> simp
    rcases hc : hv1 (ch Q v) y with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
    · rw [hc] at this; simp at this
  · rw [List.pairwise_ofFn]
    intro i j hij a ha a' ha'
    obtain ⟨x, h1, rfl⟩ := el _ a ha; obtain ⟨x', h1', rfl⟩ := el _ a' ha'
    exact hR _ _ (fun h => hij.ne (eq.injective h)) x x' h1 h1'
theorem site_gap (h : Big Q) (hR : Rok Q lam) (hW : Wid Q D.J) (hT : Tim D Pal Q s) {m : ℕ} (eq : Fin m ≃ D.K) (wm : Word) (v : V8) : FH.X.SiteGap Pal (rc Q lam wm (lK Q s eq) v) (IF v) := by
  unfold FH.X.SiteGap
  rw [rc_acts, List.pairwise_append]
  refine ⟨List.pairwise_of_forall_mem_list fun a ha a' _ h1 => absurd (mem_IF.2 (inh_face h hR v ha)) h1, new_pair h hW hT eq v fun κ κ' hne i i' h1 h2 _ _ hs => ?_, fun a ha a' _ h1 => absurd (mem_IF.2 (inh_face h hR v ha)) h1⟩
  exact gap_site h hW hT hne (h1.symm.trans h2) hs
/-- all the distances at once -/
theorem sep_all (h : Big Q) (hR : Rok Q lam) (hW : Wid Q D.J) (hT : Tim D Pal Q s) {m : ℕ} (eq : Fin m ≃ D.K) (wm : Word) (v : V8) {ρ : ℝ} (hρ : ρ ≤ Pal.gap)
    (h1 : ∀ a ∈ lam.acts, ∀ k ≤ 2 ^ (D.J + 1), ρ ≤ |a.t - tplane Q (D.J + 1) k|) (h2 : lam.acts.Pairwise fun a a' => a.u.x = a'.u.x → ρ ≤ |a.t - a'.t|) (h3 : ∀ κ, ∀ a ∈ lam.acts, ρ ≤ |s κ - a.t|) :
    (∀ a ∈ (rc Q lam wm (lK Q s eq) v).acts, ∀ k ≤ 2 ^ D.J, ρ ≤ |a.t - tplane (ch Q v) D.J k|) ∧ (rc Q lam wm (lK Q s eq) v).acts.Pairwise fun a a' => a.u.x = a'.u.x → ρ ≤ |a.t - a'.t| := by
  classical
  have lL := lK_isL (Q := Q) (s := s) eq
  constructor
  · intro a ha k hk
    rw [rc_acts] at ha; rw [ch_pt]
    rcases List.mem_append.1 ha with g | g
    · refine h1 a (mem_inh.1 g).1 _ ?_
      have := Nat.mul_le_mul_left (2 ^ D.J) (fin2_le v.2.2); rw [pow_succ]; omega
    · obtain ⟨κ, i, -, rfl⟩ := new_face h hW hT lL g
      exact hρ.trans (gap_plane hT κ _)
  · rw [rc_acts, List.pairwise_append]
    refine ⟨h2.sublist List.filter_sublist, new_pair h hW hT eq v fun κ κ' hne i i' h1 h2 hs => hρ.trans (gap_site h hW hT hne (h1.symm.trans h2) hs), fun a ha a' ha' _ => ?_⟩
    obtain ⟨κ, i, -, rfl⟩ := new_face h hW hT lL ha'
    rw [abs_sub_comm]; exact h3 κ a (mem_inh.1 ha).1
end FH.QG
