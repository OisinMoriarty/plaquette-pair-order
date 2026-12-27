/-
FH.HX_WV: **one history of a box cut along a division** (Lemma B.7(2)): its weight is at most `e^{2 ε₀ · boundary cells}` × (rates of the crossing moves) × the product of the weights of the pieces, with the words of the
history at the seams and the crossing moves as wall data (`cut_pt`). No axioms, no `sorry`.
-/
import FH.HX_WU
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FH.HX.Sh FH.R4 FH.BR
/-! ## weights of lists -/
def ampL (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (y : Ev) : ℝ := amplitude P g y.2 * Real.exp (mvE b y.2)
open Classical in
def wL (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Ψ : History → ℝ) (Q : Box) (w w' : Word) (pres : List Timed) (ℓ : List Ev) : ℝ≥0∞ :=
  let l := chron (pres ++ ℓ.map tmE)
  let occ := occupation Q w l
  if (∀ y ∈ ℓ, y.2.ok Q.sites) ∧ ∃ v, run l w = some v ∧ ∀ x ∈ Q.sites, v x = w' x then
    ENNReal.ofReal ((ℓ.map (ampL P g b)).prod * Real.exp (P.τ * P.μ * occ + b 2 * (occ - P.ν * Q.vol) + Ψ ⟨w, l⟩)) else 0
theorem cur_eq (P : Params) (Q : Box) (b : Fin 3 → ℝ) {n : ℕ} (ev : Fin n → FreeEvent) (occ : ℝ) :
    ∑ i, b i * current P Q ev occ i = (∑ i, mvE b (ev i)) + b 2 * (occ - P.ν * Q.vol) := by
  rw [Fin.sum_univ_three]
  have e0 : current P Q ev occ 0 = ∑ i, match ev i with
    | .move _ h a _ a' _ => if h = true then ((a.n - a'.n : ℤ) : ℝ) else 0
    | .pin .. => 0 := rfl
  have e1 : current P Q ev occ 1 = ∑ i, match ev i with
    | .move _ h a _ a' _ => if h = false then ((a.n - a'.n : ℤ) : ℝ) else 0
    | .pin .. => 0 := rfl
  have e2 : current P Q ev occ 2 = occ - P.ν * Q.vol := rfl
  rw [e0, e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ev i with
  | move x h a b1 a' b2 => cases h <;> simp [mvE]
  | pin => simp [mvE]
theorem weight_wL (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Ψ : History → ℝ) (Q : Box) (w w' : Word) (pres : List Timed) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g b Ψ Q w w' pres ts ev = wL P g b Ψ Q w w' pres (List.ofFn fun i => (ts i, ev i)) := by
  have e : allActs pres ts ev = chron (pres ++ (List.ofFn fun i => (ts i, ev i)).map tmE) := by unfold allActs; rw [List.map_ofFn]; rfl
  unfold weight wL
  dsimp only
  rw [e]
  have c : (∀ i, (ev i).ok Q.sites) ↔ ∀ y ∈ List.ofFn (fun i => (ts i, ev i)), y.2.ok Q.sites := by
    simp only [List.mem_ofFn', Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  by_cases h : (∀ i, (ev i).ok Q.sites) ∧ ∃ v, run (chron (pres ++ (List.ofFn fun i => (ts i, ev i)).map tmE)) w = some v ∧ ∀ x ∈ Q.sites, v x = w' x
  · rw [if_pos h, if_pos ⟨c.1 h.1, h.2⟩, cur_eq]
    congr 1
    have e1 : ((List.ofFn fun i => (ts i, ev i)).map (ampL P g b)).prod = ∏ i, amplitude P g (ev i) * Real.exp (mvE b (ev i)) := by rw [List.map_ofFn, List.prod_ofFn]; rfl
    rw [e1, Finset.prod_mul_distrib, ← Real.exp_sum]
    symm; refine (mul_assoc _ _ _).trans ?_
    rw [← Real.exp_add]; congr 2; ring
  · rw [if_neg h, if_neg fun h' => h ⟨c.2 h'.1, h'.2⟩]
/-! ## splitting along the pieces -/
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
/-- outside all pieces -/
def Cr (I : Finset ι) (B : ι → Box) (t : ℝ) (e : FreeEvent) : Prop := ∀ i ∈ I, ¬ inP (B i) t e
theorem units_ne (e : FreeEvent) : ∃ u, u ∈ e.units := by cases e <;> exact ⟨_, List.mem_cons_self⟩
theorem Dv.inj (D : Dv I B Q S) {i j} (hi : i ∈ I) (hj : j ∈ I) {t e} (h : inP (B i) t e) (h' : inP (B j) t e) : i = j := by
  obtain ⟨u, hu⟩ := units_ne e
  exact D.dis i hi j hj u.x t (h.1 u hu) h.2 (h'.1 u hu) h'.2
open Classical in
theorem split_prod (D : Dv I B Q S) (f : Ev → ℝ) (ℓ : List Ev) :
    (ℓ.map f).prod = ((ℓ.filter fun y => Cr I B y.1 y.2).map f).prod * ∏ i ∈ I, ((ℓ.filter fun y => inP (B i) y.1 y.2).map f).prod := by
  induction ℓ with
  | nil => simp
  | cons y ℓ ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : Cr I B y.1 y.2
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.prod_cons, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun i hi => by rw [List.filter_cons_of_neg (by simpa using h i hi)]
    · rw [List.filter_cons_of_neg (by simpa using h)]
      have h' := h
      unfold Cr at h'; push_neg at h'
      obtain ⟨i, hi, hin⟩ := h'
      rw [← Finset.mul_prod_erase I _ hi, ← Finset.mul_prod_erase I _ hi, List.filter_cons_of_pos (by simpa using hin), List.map_cons, List.prod_cons]
      have : ∏ x ∈ I.erase i, (((y :: ℓ).filter fun y => inP (B x) y.1 y.2).map f).prod = ∏ x ∈ I.erase i, ((ℓ.filter fun y => inP (B x) y.1 y.2).map f).prod :=
        Finset.prod_congr rfl fun j hj => by
          rw [List.filter_cons_of_neg]
          simp only [decide_eq_true_eq]
          exact fun h2 => Finset.ne_of_mem_erase hj (D.inj (Finset.mem_of_mem_erase hj) hi h2 hin)
      rw [this]; ring
theorem word_meas (w : Word) (l : List Timed) (R : Finset Site) : Measurable fun t : ℝ => (count R (wordAt w l t) : ℝ) :=
  (P.TameA.const (X := ℝ) l).word w measurable_id fun v => (count R v : ℝ)
theorem occ_set (Q : Box) (w : Word) (l : List Timed) : occupation Q w l = ∫ t in Set.Ioo Q.t0 Q.t1, (count Q.sites (wordAt w l t) : ℝ) := by
  unfold occupation
  rw [intervalIntegral.integral_of_le (by unfold Box.t1; linarith [Q.hlen]), MeasureTheory.integral_Ioc_eq_integral_Ioo]
theorem cnt_int (w : Word) (l : List Timed) (R : Finset Site) (a b : ℝ) : IntegrableOn (fun t : ℝ => (count R (wordAt w l t) : ℝ)) (Set.Ioo a b) := by
  refine Measure.integrableOn_of_bounded (M := 2 * R.card) (by simp) (word_meas w l R).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have h := count_bounds R (wordAt w l t)
  rw [Real.norm_eq_abs, abs_le]
  have a : (0 : ℝ) ≤ count R (wordAt w l t) := by exact_mod_cast h.1
  have b : (count R (wordAt w l t) : ℝ) ≤ 2 * R.card := by exact_mod_cast h.2
  constructor <;> linarith
open Classical in
/-- the occupation is additive -/
theorem occ_split (D : Dv I B Q S) (w : Word) (l : List Timed) {u : ι → Word} {l' : ι → List Timed}
    (h : ∀ i ∈ I, ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 → wordAt (u i) (l' i) t x = wordAt w l t x) : occupation Q w l = ∑ i ∈ I, occupation (B i) (u i) (l' i) := by
  have e1 : ∀ i ∈ I, occupation (B i) (u i) (l' i) = ∫ t in Set.Ioo Q.t0 Q.t1, (Set.Ioo (B i).t0 (B i).t1).indicator (fun t => (count (B i).sites (wordAt w l t) : ℝ)) t := fun i hi => by
    rw [occ_set, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo (D.sub i hi).2.1 (D.sub i hi).2.2)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    beta_reduce
    unfold count; congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [h i hi x hx t ht.1 ht.2]
  rw [Finset.sum_congr rfl e1, occ_set, ← integral_finset_sum _ fun i _ => ?_]
  · refine setIntegral_congr_ae measurableSet_Ioo ?_
    have : ∀ᵐ t : ℝ, t ∉ S := by rw [ae_iff]; simp only [not_not, Set.setOf_mem_eq]; exact D.cnt.measure_zero _
    refine this.mono fun t ht hQ => ?_
    have hs : Q.sites = (I.filter fun i => t ∈ Set.Ioo (B i).t0 (B i).t1).biUnion fun i => (B i).sites := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hx; obtain ⟨i, hi, a, b⟩ := D.cov x hx t hQ.1 hQ.2 ht; exact ⟨i, ⟨hi, b⟩, a⟩
      · rintro ⟨i, ⟨hi, _⟩, hx⟩; exact (D.sub i hi).1 hx
    unfold count
    have dj : ((I.filter fun i => t ∈ Set.Ioo (B i).t0 (B i).t1 : Finset ι) : Set ι).PairwiseDisjoint fun i => (B i).sites := fun i hi j hj hne => Finset.disjoint_left.2 fun x hx hx' =>
      hne (D.dis i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 x t hx (Finset.mem_filter.1 hi).2 hx' (Finset.mem_filter.1 hj).2)
    rw [hs, Finset.sum_biUnion dj, Finset.sum_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [Set.indicator_apply]
  · exact (cnt_int w l (B i).sites Q.t0 Q.t1).indicator measurableSet_Ioo
/-! ## one history -/
open Classical in
def rst (R : Finset Site) (w : Word) : Word := fun x => if x ∈ R then w x else .e
theorem ok_in {B : Box} {t : ℝ} {e : FreeEvent} (h : inP B t e) {R : Finset Site} (hk : e.ok R) : e.ok B.sites := by
  cases e with
  | move x o a b a' b' => exact ⟨h.1 ⟨x, a, a'⟩ (by simp [FreeEvent.units]), h.1 ⟨FH.nbr x o, b, b'⟩ (by simp [FreeEvent.units]), hk.2.2⟩
  | pin x a a' => exact ⟨h.1 ⟨x, a, a'⟩ (by simp [FreeEvent.units]), hk.2⟩
open Classical in
/-- **the cut of one history** -/
theorem cut_pt (D : Dv I B Q S) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (hg : 0 ≤ g) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM} {lam : Record} (hU : FHG.Unrestr Q lam)
    (he : FHGR.U.ExtOk e Q lam) {ℓ : List Ev} (hs : ℓ.Pairwise fun y z => y.1 < z.1) (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S) {L : List Ev}
    (hL : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) (h0 : wL P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed ℓ ≠ 0) :
    ∃ u v : ι → Word, (∀ i ∈ I, ∀ x, x ∉ (B i).sites → u i x = .e ∧ v i x = .e) ∧
      wL P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed ℓ ≤ ENNReal.ofReal (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) * ENNReal.ofReal (L.map (ampL P g b)).prod *
        ∏ i ∈ I, wL P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (v i) (recP (B i) lam L (u i) (v i)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) := by
  set l := chron (lam.timed ++ ℓ.map tmE) with hl
  have c : (∀ y ∈ ℓ, y.2.ok Q.sites) ∧ ∃ v, run l lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x := by
    by_contra h; apply h0; unfold wL; dsimp only; rw [if_neg h]
  obtain ⟨hok, v0, hr, hv⟩ := c
  have so := chron_so (lam.timed ++ ℓ.map tmE)
  let u : ι → Word := fun i => rst (B i).sites (wordAt lam.wlo l (B i).t0)
  let Fi : ι → List Timed := fun i => (ℓ.filter fun y => inP (B i) y.1 y.2).map tmE
  let li : ι → Word → List Timed := fun i v => chron ((recP (B i) lam L (u i) v).timed ++ Fi i)
  have liv : ∀ i v v', li i v = li i v' := fun i v v' => rfl
  have pd : ∀ {ℓ' : List Ev}, ℓ'.Sublist ℓ → (ℓ'.map tmE).Pairwise fun a b => a.t ≠ b.t := fun h => List.pairwise_map.2 ((hs.sublist h).imp fun h => h.ne)
  let Ml := ℓ.filter fun y => ¬ Cr I B y.1 y.2
  have pF : (ℓ.map tmE).Perm (L.map tmE ++ Ml.map tmE) := by
    refine ((List.filter_append_perm (fun y : Ev => decide (Cr I B y.1 y.2)) ℓ).symm.map tmE).trans ?_
    rw [List.map_append]
    refine (hL.symm.map tmE).append ?_
    simp only [Ml, decide_not]; exact List.Perm.refl _
  have pFi : ∀ i ∈ I, Fi i = (Ml.filter fun y => inP (B i) y.1 y.2).map tmE := fun i hi => by
    simp only [Fi, Ml]; rw [List.filter_filter]
    congr 1; refine List.filter_congr fun y _ => ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h, fun h' => h' i hi h⟩, fun h => h.1⟩
  have hL' : ∀ i ∈ I, ∀ y ∈ L, ¬ inP (B i) y.1 y.2 := fun i hi y hy => (of_decide_eq_true (List.mem_filter.1 (hL.mem_iff.1 hy)).2) i hi
  have hM : ∀ i ∈ I, ∀ y ∈ Ml, inP (B i) y.1 y.2 ∨ ((B i).t0 < y.1 ∧ y.1 < (B i).t1 → ∀ u ∈ y.2.units, u.x ∉ (B i).sites) := fun i hi y hy => by
    have h := of_decide_eq_true (List.mem_filter.1 hy).2
    unfold Cr at h; push_neg at h
    obtain ⟨j, hj, h⟩ := h
    by_cases hij : i = j
    · subst hij; exact Or.inl h
    · exact Or.inr fun ht u hu hx => hij (D.dis i hi j hj u.x y.1 hx ht (h.1 u hu) h.2)
  have hA : ∀ i ∈ I, ∀ v, ∀ x ∈ (B i).sites, alx x (li i v) = (alx x l).filter fun q => decide ((B i).t0 < q.1 ∧ q.1 < (B i).t1) := fun i hi v x hx =>
    al_piece hx (hL' i hi) (hM i hi) (u i) v pF (by rw [pFi i hi]) (pd (List.Sublist.refl _)) (pd List.filter_sublist)
  have hO : ∀ i ∈ I, ∀ v, ∀ x, x ∉ (B i).sites → alx x (li i v) = [] := fun i hi v x hx => al_out (Ml := Ml) hx (u i) v (by rw [pFi i hi])
  have hu : ∀ i, ∀ x ∈ (B i).sites, u i x = wordAt lam.wlo l (B i).t0 x := fun i x hx => if_pos hx
  have hlt : ∀ i, (B i).t0 < (B i).t1 := fun i => by unfold Box.t1; linarith [(B i).hlen]
  have ex : ∀ i, ∃ V, i ∈ I → run (li i (u i)) (u i) = some V := fun i => by
    by_cases hi : i ∈ I
    · obtain ⟨V, hV⟩ := piece_run so (chron_so _) hr (hlt i) (hu i) (hA i hi (u i)) (hO i hi (u i)); exact ⟨V, fun _ => hV⟩
    · exact ⟨u i, fun h => absurd h hi⟩
  choose V hV using ex
  have hVo : ∀ i ∈ I, ∀ x, x ∉ (B i).sites → V i x = .e := fun i hi x hx => by
    have := (run_ch _ _ _).1 (hV i hi) x
    rw [hO i hi (u i) x hx] at this
    have e : u i x = V i x := Option.some.inj this
    rw [← e]; exact if_neg hx
  refine ⟨u, V, fun i hi x hx => ⟨if_neg hx, hVo i hi x hx⟩, ?_⟩
  have hW : ∀ i ∈ I, ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 → wordAt (u i) (li i (V i)) t x = wordAt lam.wlo l t x := fun i hi x hx t h1 h2 =>
    piece_word so (chron_so _) hr (hlt i) (hu i) (hA i hi (u i)) (hO i hi (u i)) hx h1.le h2
  have hocc := occ_split D lam.wlo l hW
  have hin : ∀ a ∈ l, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites := fun a ha => by
    rcases List.mem_append.1 ((chron_perm _).mem_iff.1 ha) with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      obtain ⟨-, h1, h2, h3, -⟩ := hU c hc
      exact ⟨h2, h3, fun u hu => by rw [List.mem_singleton.1 hu]; exact h1⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      refine ⟨(ht y hy).1, (ht y hy).2.1, fun u hu => ?_⟩
      have := hok y hy
      cases h' : y.2 with
      | move x o a b a' b' =>
        rw [h'] at this; simp only [tmE, h', FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl; exacts [this.1, this.2.1]
      | pin x a a' =>
        rw [h'] at this; simp only [tmE, h', FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
        rw [hu]; exact this.1
  obtain ⟨x1, x2⟩ := ext_agree he so hin hr hv
  have ph := phi_cut D hΦ (e := e) (h := ⟨lam.wlo, l⟩) (h' := fun i => ⟨u i, li i (V i)⟩) (fun i hi X hX => piece_agree so (chron_so _) hr (hlt i) (hu i) (hA i hi (u i)) (hO i hi (u i)) hX) x1 x2
  have a0 : ∀ y : Ev, 0 ≤ ampL P g b y := fun y => mul_nonneg (by have := P.hτ; cases y.2 <;> simp only [amplitude] <;> positivity) (Real.exp_pos _).le
  have pr0 : ∀ ℓ' : List Ev, 0 ≤ (ℓ'.map (ampL P g b)).prod := fun ℓ' => by
    induction ℓ' with
    | nil => simp
    | cons y ℓ' ih => rw [List.map_cons, List.prod_cons]; exact mul_nonneg (a0 y) ih
  have wi : ∀ i ∈ I, wL P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (V i) (recP (B i) lam L (u i) (V i)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) =
      ENNReal.ofReal (((ℓ.filter fun y => inP (B i) y.1 y.2).map (ampL P g b)).prod * Real.exp (P.τ * P.μ * occupation (B i) (u i) (li i (V i)) + b 2 * (occupation (B i) (u i) (li i (V i)) - P.ν * (B i).vol) +
        FHG.PhiOnM Φ (B i) .open_ [] ⟨u i, li i (V i)⟩)) := fun i hi => by
    unfold wL; dsimp only
    rw [if_pos ⟨fun y hy => ok_in (of_decide_eq_true (List.mem_filter.1 hy).2) (hok y (List.mem_filter.1 hy).1), V i, hV i hi, fun x _ => rfl⟩]
  rw [Finset.prod_congr rfl wi, ← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (pr0 _) (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pr0 _))]
  unfold wL; dsimp only
  rw [if_pos ⟨hok, v0, hr, hv⟩]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [split_prod D (ampL P g b) ℓ, (hL.map _).prod_eq, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hp := (abs_le.1 ph).2
  have E : P.τ * P.μ * occupation Q lam.wlo l + b 2 * (occupation Q lam.wlo l - P.ν * Q.vol) + FHG.PhiOnM Φ Q e [] ⟨lam.wlo, l⟩ ≤ 2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀) +
      ∑ i ∈ I, (P.τ * P.μ * occupation (B i) (u i) (li i (V i)) + b 2 * (occupation (B i) (u i) (li i (V i)) - P.ν * (B i).vol) + FHG.PhiOnM Φ (B i) .open_ [] ⟨u i, li i (V i)⟩) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, D.vol, ← hocc]
    linarith
  have E' := Real.exp_le_exp.2 E
  rw [Real.exp_add (2 * _)] at E'
  calc _ ≤ _ := mul_le_mul_of_nonneg_left E' (mul_nonneg (pr0 _) (Finset.prod_nonneg fun i _ => pr0 _))
    _ = _ := by rw [mul_mul_mul_comm]; congr 1; exact mul_comm _ _
end FH.HX.Cu
#print axioms FH.HX.Cu.weight_wL
#print axioms FH.HX.Cu.cut_pt
