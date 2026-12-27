/-
FH.Q_Near: (1) the children of a near-cube are near-cubes (`K(s)/2 + 128 ≤ K(s/2)`) and have positive sides; (2) choice of crossing times: in given slots of length `ℓ`, away from finitely many given times and from each other;
(3) exact integer and parity balance on the eight children with twelve internal faces (Lemma D.6(1),(2)). No axioms, no `sorry`.
-/
import FH.Q_Geo
import FH.Fin_Balance
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Q : Box}
theorem kn_le (hd : D1 P c) (hQ : 8192 ≤ Q.s) (hB : (P.B : ℝ) ≤ Q.s) : Kn c Q.s ≤ Q.s / 8 := by
  have h1 := hd.BcP
  refine (min_le_right _ _).trans ?_; linarith
theorem big_of (hd : D1 P c) (hQ : 8192 ≤ Q.s) (hB : (P.B : ℝ) ≤ Q.s) (hN : Near c Q) : Big Q := by
  obtain ⟨h0, h1, h2, h3⟩ := hN
  have hk := kn_le hd hQ hB
  obtain ⟨l1, l2, l3, l4⟩ := h0
  have key : ∀ (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ), (b₀ : ℤ) ∣ lo - o → b₀ ∣ L → |(L : ℝ) - Q.s| ≤ Kn c Q.s → ∀ k < 2, xplane o up lo (lo + L) 1 k + 256 ≤ xplane o up lo (lo + L) 1 (k + 1) := fun o up lo L a b e k hk' => by
    have := (abs_lt.1 (tile_width o up lo L a b Q.s _ e 1 k (by simpa using hk'))).1
    norm_num at this
    have h : (256 : ℝ) ≤ ((xplane o up lo (lo + L) 1 (k + 1) : ℤ) : ℝ) - ((xplane o up lo (lo + L) 1 k : ℤ) : ℝ) := by linarith
    have h' : (256 : ℤ) ≤ xplane o up lo (lo + L) 1 (k + 1) - xplane o up lo (lo + L) 1 k := by exact_mod_cast h
    omega
  exact ⟨⟨l1, l2, l3, l4⟩, fun k hk => key _ _ _ _ l1 l3 h1 k hk, fun k hk => key _ _ _ _ l2 l4 h2 k hk⟩
theorem side_half (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ) (a : (b₀ : ℤ) ∣ lo - o) (b : b₀ ∣ L) (k : ℕ) (hk : k < 2) :
    |((xplane o up lo (lo + L) 1 (k + 1) - xplane o up lo (lo + L) 1 k : ℤ) : ℝ) - L / 2| ≤ 128 := by
  obtain ⟨α, hα⟩ := a
  obtain ⟨W, hW⟩ := b
  have hb : ((b₀ : ℕ) : ℤ) = 256 := rfl
  have e1 : lo = o + 256 * α := by rw [hb] at hα; omega
  have e2 : lo + L = o + 256 * (α + W) := by rw [hW]; push_cast; rw [hb]; omega
  have e3 : (L : ℤ) = 256 * W := by rw [hW]; push_cast; rfl
  rw [e2, e1, xplane_eq, xplane_eq]
  have hw := gplane_width (up := up) (α := α) (β := α + W) 1 k (by simpa using hk)
  set w := gplane up α (α + W) 1 (k + 1) - gplane up α (α + W) 1 k with hwd
  have h2 : -1 ≤ 2 * w - W ∧ 2 * w - W ≤ 1 := by obtain ⟨a, b⟩ := hw; norm_num at a b; constructor <;> omega
  have e4 : o + 256 * gplane up α (α + W) 1 (k + 1) - (o + 256 * gplane up α (α + W) 1 k) = 256 * w := by rw [hwd]; ring
  have h3 : -1 ≤ 2 * (w : ℝ) - W ∧ 2 * (w : ℝ) - W ≤ 1 := ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  have e5 : (L : ℝ) = 256 * W := by exact_mod_cast e3
  rw [e4, e5, abs_le]; push_cast; constructor <;> linarith [h3.1, h3.2]
theorem near_ch (hd : D1 P c) (hk : KOk P c c.k₀) (h : Big Q) (hN : Near c Q) (v : V8) : Near c (ch Q v) := by
  obtain ⟨⟨l1, l2, l3, l4⟩, h1, h2, h3⟩ := hN
  have hcP : (256 : ℝ) ≤ c.cP := by have := hd.cPb; norm_num [b₀] at this; exact this
  have hBn : (0 : ℝ) ≤ P.B := Nat.cast_nonneg _
  have kk : Kn c Q.s / 2 + 128 ≤ Kn c (Q.s / 2) := by
    unfold KOk at hk
    refine le_min ?_ ?_
    · have := min_le_left c.k₀ (Q.s / 16 + 2 * c.cP); unfold Kn; linarith
    · have := min_le_right c.k₀ (Q.s / 16 + 2 * c.cP); unfold Kn; linarith
  have e1 : (((ch Q v).L1 : ℕ) : ℝ) = ((px Q (v.1 + 1) - px Q v.1 : ℤ) : ℝ) := by
    have : (((ch Q v).L1 : ℕ) : ℤ) = px Q (v.1 + 1) - px Q v.1 := by have := ch_X1 h v; rw [ch_x1] at this; omega
    exact_mod_cast this
  have e2 : (((ch Q v).L2 : ℕ) : ℝ) = ((py Q (v.2.1 + 1) - py Q v.2.1 : ℤ) : ℝ) := by
    have : (((ch Q v).L2 : ℕ) : ℤ) = py Q (v.2.1 + 1) - py Q v.2.1 := by have := ch_X2 h v; rw [ch_x2] at this; omega
    exact_mod_cast this
  have s1 := side_half Q.ph.o.1 Q.ph.up1 Q.x1 Q.L1 l1 l3 v.1 v.1.2
  have s2 := side_half Q.ph.o.2 Q.ph.up2 Q.x2 Q.L2 l2 l4 v.2.1 v.2.1.2
  unfold Near
  rw [ch_s]
  rw [abs_le] at h1 h2 h3 s1 s2
  refine ⟨ch_lat h v, ?_, ?_, ?_⟩
  · rw [ch_s, e1, abs_le]; unfold px; constructor <;> linarith [s1.1, s1.2, h1.1, h1.2]
  · rw [ch_s, e2, abs_le]; unfold py; constructor <;> linarith [s2.1, s2.2, h2.1, h2.2]
  · rw [ch_s, ch_len, abs_le]; constructor <;> linarith [h3.1, h3.2]
/-! ## crossing times -/
/-- **choice of the crossing times** (Lemma D.8′, "Which slots": there are finitely many times to avoid) -/
theorem slots {K : Type} [Fintype K] [DecidableEq K] (σ : K → ℝ) {len : ℝ} (hl : 0 < len) (A : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) (h : 4 * δ * (A.card + Fintype.card K + 1) ≤ len) :
    ∃ c : K → ℝ, (∀ κ, σ κ ≤ c κ ∧ c κ + δ ≤ σ κ + len) ∧ (∀ κ, ∀ t ∈ A, 2 * δ ≤ |c κ - t|) ∧ ∀ κ κ', κ ≠ κ' → 2 * δ ≤ |c κ - c κ'| := by
  classical
  -- one step
  have step : ∀ (F : Finset ℝ) (x : ℝ), F.card ≤ A.card + Fintype.card K → ∃ y, x ≤ y ∧ y + δ ≤ x + len ∧ ∀ t ∈ F, 2 * δ ≤ |y - t| := fun F x hF => by
    by_contra hc
    push_neg at hc
    have h1 : ∀ i ∈ Finset.range (F.card + 1), ∃ t ∈ F, |x + 4 * δ * i - t| < 2 * δ := fun i hi => by
      refine hc _ (by have : (0:ℝ) ≤ i := Nat.cast_nonneg _; nlinarith) ?_
      have : (i : ℝ) ≤ A.card + Fintype.card K := by exact_mod_cast (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hF
      nlinarith
    choose! f f1 f2 using h1
    obtain ⟨i, hi, j, hj, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) f1
    have a := f2 i hi; have b := f2 j hj; rw [he] at a
    rw [abs_lt] at a b
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith [a.1, a.2, b.1, b.2]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      nlinarith [a.1, a.2, b.1, b.2]
  have main : ∀ S : Finset K, ∃ c : K → ℝ, (∀ κ ∈ S, σ κ ≤ c κ ∧ c κ + δ ≤ σ κ + len) ∧ (∀ κ ∈ S, ∀ t ∈ A, 2 * δ ≤ |c κ - t|) ∧ ∀ κ ∈ S, ∀ κ' ∈ S, κ ≠ κ' → 2 * δ ≤ |c κ - c κ'| := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨c, c1, c2, c3⟩ := ih
      obtain ⟨y, y1, y2, y3⟩ := step (A ∪ S.image c) (σ a) ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_le_univ _)) _))
      have ne : ∀ κ ∈ S, κ ≠ a := fun κ h h' => ha (h' ▸ h)
      refine ⟨Function.update c a y, fun κ h => ?_, fun κ h t ht => ?_, fun κ h κ' h' hne => ?_⟩
      · rcases Finset.mem_insert.1 h with rfl | h
        · rw [Function.update_self]; exact ⟨y1, y2⟩
        · rw [Function.update_of_ne (ne κ h)]; exact c1 κ h
      · rcases Finset.mem_insert.1 h with rfl | h
        · rw [Function.update_self]; exact y3 t (Finset.mem_union_left _ ht)
        · rw [Function.update_of_ne (ne κ h)]; exact c2 κ h t ht
      · rcases Finset.mem_insert.1 h with e | g <;> rcases Finset.mem_insert.1 h' with e' | g'
        · exact absurd (e.trans e'.symm) hne
        · rw [e, Function.update_self, Function.update_of_ne (ne κ' g')]; exact y3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem c g'))
        · rw [e', Function.update_self, Function.update_of_ne (ne κ g), abs_sub_comm]; exact y3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem c g))
        · rw [Function.update_of_ne (ne κ g), Function.update_of_ne (ne κ' g')]; exact c3 κ g κ' g' hne
  obtain ⟨c, c1, c2, c3⟩ := main Finset.univ
  exact ⟨c, fun κ => c1 κ (Finset.mem_univ _), fun κ => c2 κ (Finset.mem_univ _), fun κ κ' => c3 κ (Finset.mem_univ _) κ' (Finset.mem_univ _)⟩
/-! ## balance -/
/-- internal faces: axis and the two other indices; the lower child is the source -/
abbrev E12 := Fin 3 × Fin 2 × Fin 2
def es (i : Fin 2) (e : E12) : V8 := if e.1 = 0 then (i, e.2.1, e.2.2) else if e.1 = 1 then (e.2.1, i, e.2.2) else (e.2.1, e.2.2, i)
/-- outflow of a child -/
def out {A : Type*} [AddCommGroup A] (f : E12 → A) (v : V8) : A :=
  (if v.1 = 0 then f (0, v.2.1, v.2.2) else - f (0, v.2.1, v.2.2)) + (if v.2.1 = 0 then f (1, v.1, v.2.2) else - f (1, v.1, v.2.2)) + (if v.2.2 = 0 then f (2, v.1, v.2.1) else - f (2, v.1, v.2.1))
theorem out_dv {A : Type*} [AddCommGroup A] (f : E12 → A) (v : V8) : dv Finset.univ (es 0) (es 1) f v = out f v := by
  unfold dv out
  rw [Finset.sum_filter, Finset.sum_filter]
  obtain ⟨a, b, c⟩ := v
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, es]
  rcases f2 a with rfl | rfl <;> rcases f2 b with rfl | rfl <;> rcases f2 c with rfl | rfl <;> simp <;> abel
theorem conn8 : Conn (Finset.univ : Finset V8) (Finset.univ : Finset E12) (es 0) (es 1) := by
  refine ⟨Finset.univ_nonempty, fun _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _, fun u _ v _ => ?_⟩
  have sy : ∀ u v, Relation.ReflTransGen (Step (Finset.univ : Finset E12) (es 0) (es 1)) u v → Relation.ReflTransGen (Step Finset.univ (es 0) (es 1)) v u := fun u v h =>
    Relation.ReflTransGen.symmetric (fun x y ⟨e, he, h⟩ => ⟨e, he, h.symm⟩) h
  have key : ∀ v : V8, Relation.ReflTransGen (Step (Finset.univ : Finset E12) (es 0) (es 1)) (0, 0, 0) v := by
    rintro ⟨a, b, c⟩
    have s1 : Relation.ReflTransGen (Step (Finset.univ : Finset E12) (es 0) (es 1)) (0, 0, 0) (a, 0, 0) := by
      rcases f2 a with rfl | rfl
      · exact .refl
      · exact .single ⟨(0, 0, 0), Finset.mem_univ _, Or.inl ⟨by simp [es], by simp [es]⟩⟩
    have s2 : Relation.ReflTransGen (Step (Finset.univ : Finset E12) (es 0) (es 1)) (a, 0, 0) (a, b, 0) := by
      rcases f2 b with rfl | rfl
      · exact .refl
      · exact .single ⟨(1, a, 0), Finset.mem_univ _, Or.inl ⟨by simp [es], by simp [es]⟩⟩
    have s3 : Relation.ReflTransGen (Step (Finset.univ : Finset E12) (es 0) (es 1)) (a, b, 0) (a, b, c) := by
      rcases f2 c with rfl | rfl
      · exact .refl
      · exact .single ⟨(2, a, b), Finset.mem_univ _, Or.inl ⟨by simp [es], by simp [es]⟩⟩
    exact (s1.trans s2).trans s3
  exact (sy _ _ (key u)).trans (key v)
/-- **exact balance of the eight children** -/
theorem bal8 (d : V8 → ℤ) (hd : ∑ v, d v = 0) (a : E12 → ℝ) : ∃ f : E12 → ℤ, (∀ v, out f v = d v) ∧ ∀ e, |(f e : ℝ) - a e| ≤ 1 + ∑ v, |(d v : ℝ) - out a v| := by
  obtain ⟨f, f1, f2⟩ := balance conn8 d hd a
  exact ⟨f, fun v => by rw [← out_dv]; exact f1 v (Finset.mem_univ _), fun e => by simpa only [out_dv] using f2 e (Finset.mem_univ _)⟩
theorem par8 (d : V8 → ZMod 2) (hd : ∑ v, d v = 0) : ∃ b : E12 → ZMod 2, ∀ v, out b v = d v := by
  obtain ⟨b, h⟩ := parity_balance conn8 d hd
  exact ⟨b, fun v => by rw [← out_dv]; exact h v (Finset.mem_univ _)⟩
end FH.QG
