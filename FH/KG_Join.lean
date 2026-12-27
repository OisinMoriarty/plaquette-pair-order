/-
FH.KG_Join: `join_ch`: the converse direction of the cut (`FH.QG.join_pt`) for a division with ANY number of time seams, when the word at every seam is the initial word (the case of Lemma D.12, "at temporal interfaces use the
matching end words"). The third direction needs no induction over boxes, so the loss is the boundary of the pieces, once. The proof is that of `join_pt`, with an induction over the time level of a piece. No axioms, no `sorry`.
-/
import FH.Q_Glue
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.KG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
/-- a division in time layers: under every piece that does not start at `Q.t0` there are pieces of lower level that end where it starts, and the seam times are in `S` -/
structure Lay (I : Finset ι) (B : ι → Box) (Q : Box) (S : Set ℝ) (lev : ι → ℕ) : Prop where
  D : Dv I B Q S
  prev : ∀ i ∈ I, (B i).t0 = Q.t0 ∨ ((B i).t0 ∈ S ∧ ∀ x ∈ (B i).sites, ∃ j ∈ I, x ∈ (B j).sites ∧ (B j).t1 = (B i).t0 ∧ lev j < lev i)
  last : ∀ x ∈ Q.sites, ∃ j ∈ I, x ∈ (B j).sites ∧ (B j).t1 = Q.t1
/-- the potential of the box against the open potentials of the pieces, up to `Cb` (B.7(1) for the division) -/
def Cutb (I : Finset ι) (B : ι → Box) (Q : Box) (Φ : Potential) (e : Ext) (Cb : ℝ) : Prop := ∀ (h : History) (h' : ι → History),
  (∀ i ∈ I, ∀ X, Str (B i) X → AgreeOn X h (h' i)) → (∀ X, Str Q X → AgreeOn X (hst e h) h) → |PhiOn Φ Q e h - ∑ i ∈ I, PhiOn Φ (B i) .open_ (h' i)| ≤ Cb
/-- with connected supports the boundary cells suffice -/
theorem cutb_supp (D : Dv I B Q S) {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (hE : Supp Φ) (e : Ext) : Cutb I B Q Φ e (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * P.ε₀)) :=
  fun h h' h1 h2 => phi_cutQ D hΦ hE h1 h2
open Classical in
/-- **one glued history** -/
theorem join_ch {lev : ι → ℕ} (T : Lay I B Q S lev) {P : Params} {Φ : Potential} {e : Ext} {Cb : ℝ} (hcut : Cutb I B Q Φ e Cb) {lam : Record} (hw : lam.whi = lam.wlo)
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ∉ S) (he : e.ok Q lam) {ℓ : List Ev} (hs : ℓ.Pairwise fun y z => y.1 < z.1)
    (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S) {L : List Ev} (hL : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) (hok : ∀ y ∈ L, y.2.ok Q.sites) :
    ENNReal.ofReal (Real.exp (-Cb)) * ENNReal.ofReal (L.map (ampL P 0 z3)).prod *
        ∏ i ∈ I, wL P 0 z3 (PhiOn Φ (B i) .open_) (B i) lam.wlo lam.wlo (recP (B i) lam L lam.wlo lam.wlo).timed (ℓ.filter fun y => inP (B i) y.1 y.2) ≤
      wL P 0 z3 (PhiOn Φ Q e) Q lam.wlo lam.whi lam.timed ℓ := by
  have D := T.D
  let u : ι → Word := fun _ => lam.wlo
  let v : ι → Word := fun _ => lam.wlo
  by_cases hz : ∃ i ∈ I, wL P 0 z3 (PhiOn Φ (B i) .open_) (B i) (u i) (v i) (recP (B i) lam L lam.wlo lam.wlo).timed (ℓ.filter fun y => inP (B i) y.1 y.2) = 0
  · obtain ⟨i, hi, h⟩ := hz
    rw [Finset.prod_eq_zero hi h, mul_zero]; exact zero_le _
  push_neg at hz
  set l := chron (lam.timed ++ ℓ.map HX.Cu.tmE) with hl
  let Fi : ι → List Timed := fun i => (ℓ.filter fun y => inP (B i) y.1 y.2).map HX.Cu.tmE
  let li : ι → List Timed := fun i => chron ((recP (B i) lam L lam.wlo lam.wlo).timed ++ Fi i)
  have c : ∀ i ∈ I, (∀ y ∈ ℓ.filter fun y => inP (B i) y.1 y.2, y.2.ok (B i).sites) ∧ ∃ V, run (li i) (u i) = some V ∧ ∀ x ∈ (B i).sites, V x = v i x := fun i hi => by
    by_contra h; apply hz i hi; unfold wL; dsimp only; rw [if_neg h]
  have so := chron_so (lam.timed ++ ℓ.map HX.Cu.tmE)
  have pd : ∀ {ℓ' : List Ev}, ℓ'.Sublist ℓ → (ℓ'.map HX.Cu.tmE).Pairwise fun a b => a.t ≠ b.t := fun h => List.pairwise_map.2 ((hs.sublist h).imp fun h => h.ne)
  let Ml := ℓ.filter fun y => ¬ Cr I B y.1 y.2
  have pF : (ℓ.map HX.Cu.tmE).Perm (L.map HX.Cu.tmE ++ Ml.map HX.Cu.tmE) := by
    refine ((List.filter_append_perm (fun y : Ev => decide (Cr I B y.1 y.2)) ℓ).symm.map HX.Cu.tmE).trans ?_
    rw [List.map_append]
    refine (hL.symm.map HX.Cu.tmE).append ?_
    simp only [Ml, decide_not]; exact List.Perm.refl _
  have pFi : ∀ i ∈ I, Fi i = (Ml.filter fun y => inP (B i) y.1 y.2).map HX.Cu.tmE := fun i hi => by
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
  have hA : ∀ i ∈ I, ∀ x ∈ (B i).sites, alx x (li i) = (alx x l).filter fun q => decide ((B i).t0 < q.1 ∧ q.1 < (B i).t1) := fun i hi x hx =>
    al_piece hx (hL' i hi) (hM i hi) (u i) (v i) pF (by rw [pFi i hi]) (pd (List.Sublist.refl _)) (pd List.filter_sublist)
  have hO : ∀ i ∈ I, ∀ x, x ∉ (B i).sites → alx x (li i) = [] := fun i hi x hx => al_out (Ml := Ml) hx (u i) (v i) (by rw [pFi i hi])
  -- all events are admissible
  have hokQ : ∀ y ∈ ℓ, y.2.ok Q.sites := fun y hy => by
    by_cases h : Cr I B y.1 y.2
    · exact hok y (hL.mem_iff.2 (List.mem_filter.2 ⟨hy, by simpa using h⟩))
    · unfold Cr at h; push_neg at h
      obtain ⟨i, hi, h⟩ := h
      have := (c i hi).1 y (List.mem_filter.2 ⟨hy, by simpa using h⟩)
      have sb := (D.sub i hi).1
      cases h' : y.2 with
      | move x o a b a' b' => rw [h'] at this; exact ⟨sb this.1, sb this.2.1, this.2.2⟩
      | pin x a a' => rw [h'] at this; exact ⟨sb this.1, this.2⟩
  have hin' : ∀ a ∈ l, (Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites) ∧ a.t ∉ S := fun a ha => by
    rcases List.mem_append.1 ((chron_perm _).mem_iff.1 ha) with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2, h3, h4⟩ := hU c hc
      exact ⟨⟨h2, h3, fun u hu => by rw [List.mem_singleton.1 hu]; exact h1⟩, h4⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      refine ⟨⟨(ht y hy).1, (ht y hy).2.1, fun u hu => ?_⟩, (ht y hy).2.2⟩
      have := hokQ y hy
      cases h' : y.2 with
      | move x o a b a' b' =>
        rw [h'] at this; simp only [HX.Cu.tmE, h', FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl; exacts [this.1, this.2.1]
      | pin x a a' =>
        rw [h'] at this; simp only [HX.Cu.tmE, h', FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
        rw [hu]; exact this.1
  have hin : ∀ a ∈ l, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites := fun a ha => (hin' a ha).1
  have tq : ∀ x, ∀ q ∈ alx x l, Q.t0 < q.1 ∧ q.1 < Q.t1 ∧ q.1 ∉ S := fun x q hq => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    have := hin' a (List.mem_of_mem_filter ha)
    exact ⟨this.1.1, this.1.2.1, this.2⟩
  have half : ∀ i ∈ I, ∀ x ∈ (B i).sites, ch (alx x (li i)) (lam.wlo x) = some (lam.wlo x) := fun i hi x hx => by
    obtain ⟨V, h1, h2⟩ := (c i hi).2
    rw [(run_ch _ _ _).1 h1 x, h2 x hx]
  have hlt : ∀ i, (B i).t0 < (B i).t1 := fun i => by unfold Box.t1; linarith [(B i).hlen]
  -- from the start of a piece to its end
  have step : ∀ i ∈ I, ∀ x ∈ (B i).sites, ((B i).t1 ∈ S ∨ (B i).t1 = Q.t1) → ch ((alx x l).filter fun q => decide (q.1 ≤ (B i).t0)) (lam.wlo x) = some (lam.wlo x) →
      ch ((alx x l).filter fun q => decide (q.1 ≤ (B i).t1)) (lam.wlo x) = some (lam.wlo x) := fun i hi x hx h1 h => by
    have e : (alx x l).filter (fun q => decide (q.1 ≤ (B i).t1)) = (alx x l).filter (fun q => decide (q.1 ≤ (B i).t0)) ++ alx x (li i) := by
      rw [hA i hi x hx, split_at Prod.fst ((alx_sorted so x).filter _ : So' Prod.fst ((alx x l).filter fun q => decide (q.1 ≤ (B i).t1))) (B i).t0, List.filter_filter, List.filter_filter]
      congr 1
      · refine List.filter_congr fun q _ => ?_
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, h.trans (hlt i).le⟩⟩
      · refine List.filter_congr fun q hq => ?_
        obtain ⟨q1, q2, q3⟩ := tq x q hq
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 fun h2 => ?_⟩, fun h => ⟨h.1, h.2.le⟩⟩
        rcases h1 with h1 | h1
        · exact q3 (h2 ▸ h1)
        · rw [h2, h1] at q2; exact lt_irrefl _ q2
    rw [e, ch_append, h, Option.bind_some, half i hi x hx]
  have start : ∀ n, ∀ i ∈ I, lev i = n → ∀ x ∈ (B i).sites, ch ((alx x l).filter fun q => decide (q.1 ≤ (B i).t0)) (lam.wlo x) = some (lam.wlo x) := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hn x hx
      rcases T.prev i hi with h | ⟨h, h'⟩
      · rw [h, List.filter_eq_nil_iff.2 fun q hq => by have := (tq x q hq).1; simpa using this]; rfl
      · obtain ⟨j, hj, hxj, h1, h2⟩ := h' x hx
        rw [← h1]
        exact step j hj x hxj (Or.inl (h1 ▸ h)) (ih _ (hn ▸ h2) j hj rfl x hxj)
  -- the glued history runs
  have hr : run l lam.wlo = some lam.wlo := by
    refine (run_ch _ _ _).2 fun x => ?_
    by_cases hx : x ∈ Q.sites
    · obtain ⟨j, hj, hxj, h1⟩ := T.last x hx
      have := step j hj x hxj (Or.inr h1) (start _ j hj rfl x hxj)
      rwa [h1, List.filter_eq_self.2 fun q hq => by have := (tq x q hq).2.1.le; simpa using this] at this
    · have : alx x l = [] := by
        unfold alx; rw [List.filter_eq_nil_iff.2 fun a ha => ?_]; · rfl
        simp only [decide_eq_true_eq]; rintro ⟨u, hu, e⟩; exact hx (e ▸ (hin a ha).2.2 u hu)
      rw [this]; rfl
  let v0 : Word := lam.wlo
  have hv : ∀ x ∈ Q.sites, v0 x = lam.whi x := fun x hx => by rw [hw]
  have hu : ∀ i ∈ I, ∀ x ∈ (B i).sites, u i x = wordAt lam.wlo l (B i).t0 x := fun i hi x hx =>
    Option.some.inj ((start _ i hi rfl x hx).symm.trans (word_ch so hr (B i).t0 x))
  have hW : ∀ i ∈ I, ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 → wordAt (u i) (li i) t x = wordAt lam.wlo l t x := fun i hi x hx t h1 h2 =>
    piece_word so (chron_so _) hr (hlt i) (hu i hi) (hA i hi) (hO i hi) hx h1.le h2
  have hocc := occ_split D lam.wlo l hW
  have x1 := ext_agreeQ he so hin hr hv
  have ph := hcut ⟨lam.wlo, l⟩ (fun i => ⟨u i, li i⟩) (fun i hi X hX => piece_agree so (chron_so _) hr (hlt i) (hu i hi) (hA i hi) (hO i hi) hX) x1
  have wi : ∀ i ∈ I, wL P 0 z3 (PhiOn Φ (B i) .open_) (B i) (u i) (v i) (recP (B i) lam L lam.wlo lam.wlo).timed (ℓ.filter fun y => inP (B i) y.1 y.2) =
      ENNReal.ofReal (((ℓ.filter fun y => inP (B i) y.1 y.2).map (ampL P 0 z3)).prod * Real.exp (P.τ * P.μ * occupation (B i) (u i) (li i) + z3 2 * (occupation (B i) (u i) (li i) - P.ν * (B i).vol) +
        PhiOn Φ (B i) .open_ ⟨u i, li i⟩)) := fun i hi => by
    unfold wL; dsimp only
    rw [if_pos (c i hi)]
  rw [Finset.prod_congr rfl wi, ← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (pr0 P _) (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pr0 P _))]
  unfold wL; dsimp only
  rw [if_pos ⟨hokQ, v0, hr, hv⟩]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [split_prod D (ampL P 0 z3) ℓ, (hL.map _).prod_eq, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hp := (abs_le.1 ph).1
  have E : -Cb + ∑ i ∈ I, (P.τ * P.μ * occupation (B i) (u i) (li i) + z3 2 * (occupation (B i) (u i) (li i) - P.ν * (B i).vol) + PhiOn Φ (B i) .open_ ⟨u i, li i⟩) ≤
      P.τ * P.μ * occupation Q lam.wlo l + z3 2 * (occupation Q lam.wlo l - P.ν * Q.vol) + PhiOn Φ Q e ⟨lam.wlo, l⟩ := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hocc]
    simp only [z3, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  have E' := Real.exp_le_exp.2 E
  rw [Real.exp_add] at E'
  calc _ = ((ℓ.filter fun y => Cr I B y.1 y.2).map (ampL P 0 z3)).prod * (∏ i ∈ I, ((ℓ.filter fun y => inP (B i) y.1 y.2).map (ampL P 0 z3)).prod) *
        (Real.exp (-Cb) * Real.exp (∑ i ∈ I, (P.τ * P.μ * occupation (B i) (u i) (li i) + z3 2 * (occupation (B i) (u i) (li i) - P.ν * (B i).vol) + PhiOn Φ (B i) .open_ ⟨u i, li i⟩))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left E' (mul_nonneg (pr0 P _) (Finset.prod_nonneg fun i _ => pr0 P _))
end FH.KG
#print axioms FH.KG.join_ch
