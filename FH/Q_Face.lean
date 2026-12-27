/-
FH.Q_Face: the internal lateral faces of the children with the ports of FH.Q_Port: the actions on an elementary tile are exactly the port of that tile (`on_new`), so the port is standard and its flux is the prescribed integer.
No axioms, no `sorry`.
-/
import FH.Q_Port
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {Q : Box} (D : PD)
/-- start of the elementary time interval of a crossing -/
def base (Q : Box) (κ : D.K) : ℝ := tplane Q (D.J + 1) (2 ^ D.J * κ.1.1.2.2 + κ.1.2.2)
def lt' (κ : D.K) : Letter × Letter := (D.lets κ.1).get κ.2
/-- palette slot of a crossing -/
def slot (κ : D.K) : ℕ := 2 * κ.2 + κ.1.1.1
def lo2 (τ : TI (2 ^ D.J)) : LE × ℕ := (τ.1, τ.2.1)
def evK (Q : Box) (κ : D.K) : FreeEvent := evT Q D.J (lo2 D κ.1) (lt' D κ)
def aK (Q : Box) (s : D.K → ℝ) (i : Fin 2) (κ : D.K) : Action := actT Q D.J (lo2 D κ.1) (lt' D κ) i (s κ)
/-- the crossing times lie in their slots -/
structure Tim (Pal : Palette) (Q : Box) (s : D.K → ℝ) : Prop where
  num : ∀ κ, slot D κ < Pal.N
  fit : Pal.lo Pal.N ≤ Q.len / 2 ^ (D.J + 1)
  s1 : ∀ κ, base D Q κ + Pal.lo (slot D κ) ≤ s κ
  s2 : ∀ κ, s κ ≤ base D Q κ + Pal.lo (slot D κ) + Pal.len
variable {D} {Pal : Palette} {s : D.K → ℝ}
theorem lo_mono (Pal : Palette) {i j : ℕ} (h : i < j) : Pal.lo i + Pal.len + Pal.gap ≤ Pal.lo j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := Pal.step j; have a := Pal.hlen; have b := Pal.hgap
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · linarith [ih h]
    · exact this
theorem lo_ge (Pal : Palette) (i : ℕ) : Pal.gap ≤ Pal.lo i := by
  have a := Pal.hlen; have b := Pal.hgap; have c := Pal.first
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact c
  · linarith [lo_mono Pal h]
theorem base_succ (κ : D.K) : tplane Q (D.J + 1) (2 ^ D.J * κ.1.1.2.2 + κ.1.2.2 + 1) = base D Q κ + Q.len / 2 ^ (D.J + 1) := by unfold base tplane; push_cast; ring
/-- the crossing is at distance `gap` from the ends of its elementary interval -/
theorem Tim.mid (h : Tim D Pal Q s) (κ : D.K) : base D Q κ + Pal.gap ≤ s κ ∧ s κ + Pal.gap ≤ tplane Q (D.J + 1) (2 ^ D.J * κ.1.1.2.2 + κ.1.2.2 + 1) := by
  rw [base_succ]
  have := lo_ge Pal (slot D κ); have a := lo_mono Pal (h.num κ); have b := h.s1 κ; have c := h.s2 κ; have d := h.fit
  constructor <;> linarith
theorem tplane_lt (Q : Box) (j : ℕ) {k l : ℕ} (h : k < l) : tplane Q j k + Q.len / 2 ^ j ≤ tplane Q j l := by
  have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
  have h0 : 0 ≤ Q.len / 2 ^ j := div_nonneg Q.hlen.le (by positivity)
  unfold tplane; rw [mul_div_right_comm, mul_div_right_comm]; nlinarith
theorem tplane_le (Q : Box) (j : ℕ) {k l : ℕ} (h : k ≤ l) : tplane Q j k ≤ tplane Q j l := (halving_t Q).monotone j h
theorem pt_J (Q : Box) (J k : ℕ) : tplane Q (J + 1) (2 ^ J * k) = pt Q k := by
  have : (2 : ℝ) ^ J ≠ 0 := by positivity
  unfold pt tplane; push_cast; rw [pow_succ]; field_simp
theorem Tim.lay (h : Tim D Pal Q s) (κ : D.K) : pt Q κ.1.1.2.2 < s κ ∧ s κ < pt Q (κ.1.1.2.2 + 1) := by
  have := h.mid κ; have g := Pal.hgap
  have a := tplane_le Q (D.J + 1) (show 2 ^ D.J * (κ.1.1.2.2 : ℕ) ≤ 2 ^ D.J * κ.1.1.2.2 + κ.1.2.2 by omega)
  have b := tplane_le Q (D.J + 1) (show 2 ^ D.J * (κ.1.1.2.2 : ℕ) + κ.1.2.2 + 1 ≤ 2 ^ D.J * (κ.1.1.2.2 + 1) by have := κ.1.2.2.2; rw [mul_add, mul_one]; omega)
  rw [pt_J] at a b
  unfold base at this
  constructor <;> linarith
theorem f_uniq {p : ℕ → ℝ} (hp : Monotone p) {y : ℝ} {k l : ℕ} (h : p k ≤ y ∧ y < p (k + 1)) (h' : p l ≤ y ∧ y < p (l + 1)) : k = l := by
  rcases lt_trichotomy k l with g | g | g
  · have := hp (show k + 1 ≤ l from g); linarith [h.2, h'.1]
  · exact g
  · have := hp (show l + 1 ≤ k from g); linarith [h.1, h'.2]
theorem cv_c (e : LE) (i : Fin 2) : (cv e i).2.2 = e.2.2 := by unfold cv; split_ifs <;> rfl
/-- the foot of a crossing is on its own elementary tile only -/
theorem foot_tile (h : Big Q) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (κ : D.K) (i : Fin 2) {k1 k2 : ℕ} (h1 : k1 < 2 ^ D.J) (h2 : k2 < 2 ^ D.J) :
    (aK D Q s i κ).foot ∈ (⟨Fc κ.1.1.1 i, D.J, k1, k2⟩ : Tile).region (ch Q (cv κ.1.1 i)) ↔ (κ.1.2.1 : ℕ) = k1 ∧ (κ.1.2.2 : ℕ) = k2 := by
  obtain ⟨⟨⟨d, p, q⟩, a, b⟩, r⟩ := κ
  have hm := hT.mid ⟨⟨⟨d, p, q⟩, a, b⟩, r⟩
  have g := Pal.hgap
  unfold base at hm; simp only at hm
  set t := s ⟨⟨⟨d, p, q⟩, a, b⟩, r⟩ with ht
  have T : ∀ k, tplane (ch Q (cv (d, p, q) i)) D.J k = tplane Q (D.J + 1) (2 ^ D.J * q + k) := fun k => by rw [ch_pt, cv_c]
  have mt : Monotone fun k => tplane Q (D.J + 1) (2 ^ D.J * q + k) := fun x y hxy => tplane_le Q _ (by omega)
  have t0 : tplane Q (D.J + 1) (2 ^ D.J * q + b) ≤ t ∧ t < tplane Q (D.J + 1) (2 ^ D.J * q + (b + 1)) := ⟨by linarith, by rw [← Nat.add_assoc]; linarith⟩
  rcases f2 d with rfl | rfl
  · have ex : ∀ k, k ≤ 2 ^ D.J → xplane Q.ph.o.2 Q.ph.up2 (ch Q (cv (0, p, q) i)).x2 ((ch Q (cv (0, p, q) i)).x2 + (ch Q (cv (0, p, q) i)).L2) D.J k = xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (D.J + 1) (2 ^ D.J * p + k) := fun k hk => ch_py h _ D.J k hk
    have H : Halving fun j k => (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k : ℝ) := halving_x _ _ _ _ h.lat.2.1 h.lat.2.2.2
    have w := hW.y _ (ix_lt p a.2)
    have my : Monotone fun k => (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (D.J + 1) (2 ^ D.J * p + k) : ℝ) := fun x y hxy => H.monotone (D.J + 1) (by omega)
    have c0 : ((xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (D.J + 1) (2 ^ D.J * p + a) : ℤ) : ℝ) ≤ (cor Q D.J ((0, p, q), a) : ℝ) ∧ (cor Q D.J ((0, p, q), a) : ℝ) < ((xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (D.J + 1) (2 ^ D.J * p + (a + 1)) : ℤ) : ℝ) := by
      constructor
      · simp [cor]
      · rw [← Nat.add_assoc]; exact_mod_cast (by simp only [cor, if_true]; omega : cor Q D.J ((0, p, q), a) < _)
    have key : (aK D Q s i ⟨⟨⟨0, p, q⟩, a, b⟩, r⟩).foot ∈ (⟨Fc 0 i, D.J, k1, k2⟩ : Tile).region (ch Q (cv (0, p, q) i)) ↔
        (((xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (D.J + 1) (2 ^ D.J * p + k1) : ℤ) : ℝ) ≤ (cor Q D.J ((0, p, q), a) : ℝ) ∧ (cor Q D.J ((0, p, q), a) : ℝ) < ((xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (D.J + 1) (2 ^ D.J * p + (k1 + 1)) : ℤ) : ℝ)) ∧
          tplane Q (D.J + 1) (2 ^ D.J * q + k2) ≤ t ∧ t < tplane Q (D.J + 1) (2 ^ D.J * q + (k2 + 1)) := by
      rcases f2 i with rfl | rfl <;> (simp only [aK, actT, lo2, Fc, faceFoot, site, Tile.region, ivl2, ivlt, ch_ph, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide), ex _ h1.le, ex _ h1, T, Set.mem_prod, Set.mem_Ico]; exact Iff.rfl)
    rw [key]
    exact ⟨fun hh => ⟨f_uniq my c0 hh.1, f_uniq mt t0 hh.2⟩, fun hh => by obtain ⟨e1, e2⟩ := hh; simp only at e1 e2; rw [← e1, ← e2]; exact ⟨c0, t0⟩⟩
  · have ex : ∀ k, k ≤ 2 ^ D.J → xplane Q.ph.o.1 Q.ph.up1 (ch Q (cv (1, p, q) i)).x1 ((ch Q (cv (1, p, q) i)).x1 + (ch Q (cv (1, p, q) i)).L1) D.J k = xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (D.J + 1) (2 ^ D.J * p + k) := fun k hk => ch_px h _ D.J k hk
    have H : Halving fun j k => (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k : ℝ) := halving_x _ _ _ _ h.lat.1 h.lat.2.2.1
    have w := hW.x _ (ix_lt p a.2)
    have my : Monotone fun k => (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (D.J + 1) (2 ^ D.J * p + k) : ℝ) := fun x y hxy => H.monotone (D.J + 1) (by omega)
    have c0 : ((xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (D.J + 1) (2 ^ D.J * p + a) : ℤ) : ℝ) ≤ (cor Q D.J ((1, p, q), a) : ℝ) ∧ (cor Q D.J ((1, p, q), a) : ℝ) < ((xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (D.J + 1) (2 ^ D.J * p + (a + 1)) : ℤ) : ℝ) := by
      constructor
      · simp [cor]
      · rw [← Nat.add_assoc]; exact_mod_cast (by simp only [cor, if_neg (show ¬ (1 : Fin 2) = 0 by decide)]; omega : cor Q D.J ((1, p, q), a) < _)
    have key : (aK D Q s i ⟨⟨⟨1, p, q⟩, a, b⟩, r⟩).foot ∈ (⟨Fc 1 i, D.J, k1, k2⟩ : Tile).region (ch Q (cv (1, p, q) i)) ↔
        (((xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (D.J + 1) (2 ^ D.J * p + k1) : ℤ) : ℝ) ≤ (cor Q D.J ((1, p, q), a) : ℝ) ∧ (cor Q D.J ((1, p, q), a) : ℝ) < ((xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (D.J + 1) (2 ^ D.J * p + (k1 + 1)) : ℤ) : ℝ)) ∧
          tplane Q (D.J + 1) (2 ^ D.J * q + k2) ≤ t ∧ t < tplane Q (D.J + 1) (2 ^ D.J * q + (k2 + 1)) := by
      rcases f2 i with rfl | rfl <;> (simp only [aK, actT, lo2, Fc, faceFoot, site, Tile.region, ivl1, ivlt, ch_ph, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide), ex _ h1.le, ex _ h1, T, Set.mem_prod, Set.mem_Ico]; exact Iff.rfl)
    rw [key]
    exact ⟨fun hh => ⟨f_uniq my c0 hh.1, f_uniq mt t0 hh.2⟩, fun hh => by obtain ⟨e1, e2⟩ := hh; simp only at e1 e2; rw [← e1, ← e2]; exact ⟨c0, t0⟩⟩
/-! ## lists as sums over the crossings -/
theorem hv_coe (B : Box) (L : List Ev) : ((hv B L : List Action) : Multiset Action) = (L : Multiset Ev).bind fun y => (hv1 B y : Multiset Action) := (Multiset.coe_bind L (hv1 B)).symm
/-- a list of the crossings, in any order -/
def IsL (D : PD) (Q : Box) (s : D.K → ℝ) (L : List Ev) : Prop := (L : Multiset Ev) = (Finset.univ : Finset D.K).val.map fun κ => (s κ, evK D Q κ)
theorem hv_new (h : Big Q) (hW : Wid Q D.J) (hT : Tim D Pal Q s) {L : List Ev} (hL : IsL D Q s L) (v : V8) :
    ((hv (ch Q v) L : List Action) : Multiset Action) = ∑ κ : D.K, ∑ i : Fin 2, if v = cv κ.1.1 i then {aK D Q s i κ} else 0 := by
  classical
  rw [hv_coe, hL, Multiset.bind_map]
  show Multiset.sum (Multiset.map _ _) = _
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun κ _ => ?_)
  exact (hv1_ev h hW (τ := lo2 D κ.1) κ.1.2.1.2 (lt' D κ) (hT.lay κ) v).trans (Finset.sum_congr rfl fun i _ => by
    by_cases hh : v = cv κ.1.1 i
    · rw [if_pos hh]; exact if_pos hh
    · rw [if_neg hh]; exact if_neg hh)
theorem filter_sum {ι α : Type*} (S : Finset ι) (f : ι → Multiset α) (p : α → Prop) [DecidablePred p] : (∑ i ∈ S, f i).filter p = ∑ i ∈ S, (f i).filter p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]
theorem map_sum' {ι α β : Type*} (S : Finset ι) (f : ι → Multiset α) (g : α → β) : (∑ i ∈ S, f i).map g = ∑ i ∈ S, (f i).map g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]
theorem Fc_inj {d d' i i' : Fin 2} (h : Fc d i = Fc d' i') : d = d' ∧ i = i' := by
  revert h; rcases f2 d with rfl | rfl <;> rcases f2 d' with rfl | rfl <;> rcases f2 i with rfl | rfl <;> rcases f2 i' with rfl | rfl <;> simp [Fc]
theorem cv_inj {d p q p' q' i : Fin 2} (h : cv (d, p, q) i = cv (d, p', q') i) : p = p' ∧ q = q' := by
  unfold cv at h; split_ifs at h <;> simpa using h
open Classical in
/-- **the actions on an elementary tile of an internal face are the port of that tile** -/
theorem on_new (h : Big Q) (hW : Wid Q D.J) (hT : Tim D Pal Q s) {L : List Ev} (hL : IsL D Q s L) (e : LE) (i : Fin 2) (k1 k2 : Fin (2 ^ D.J)) :
    (((hv (ch Q (cv e i)) L).filter fun a => a.f = Fc e.1 i ∧ a.foot ∈ (⟨Fc e.1 i, D.J, k1, k2⟩ : Tile).region (ch Q (cv e i)) : List Action) : Multiset Action) =
      ∑ r : Fin (D.lets (e, k1, k2)).length, {aK D Q s i ⟨(e, k1, k2), r⟩} := by
  rw [← Multiset.filter_coe, hv_new h hW hT hL, filter_sum, Fintype.sum_sigma, Finset.sum_eq_single_of_mem (e, k1, k2) (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [filter_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [if_pos rfl, Multiset.filter_singleton, if_pos ⟨rfl, (foot_tile h hW hT ⟨(e, k1, k2), r⟩ i k1.2 k2.2).2 ⟨rfl, rfl⟩⟩]
    · intro i' _ hne
      split_ifs with hc
      · rw [Multiset.filter_singleton, if_neg fun h' => hne (Fc_inj h'.1).2]; rfl
      · rfl
  · rintro τ _ hne
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [filter_sum]
    refine Finset.sum_eq_zero fun i' _ => ?_
    split_ifs with hc
    · rw [Multiset.filter_singleton, if_neg]; · rfl
      rintro ⟨h1, h2⟩
      obtain ⟨e1, rfl⟩ := Fc_inj h1
      obtain ⟨⟨d, p, q⟩, a, b⟩ := τ
      obtain ⟨d', p', q'⟩ := e
      simp only [lo2] at e1 hc h2; subst e1
      obtain ⟨rfl, rfl⟩ := cv_inj hc
      obtain ⟨g1, g2⟩ := (foot_tile h hW hT ⟨((d, p', q'), a, b), r⟩ i' k1.2 k2.2).1 h2
      simp only at g1 g2
      exact hne (by rw [Fin.ext g1, Fin.ext g2])
    · rfl
end FH.QG
