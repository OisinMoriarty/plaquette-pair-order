/-
FH.QF_Join: `join_w`: `FH.QF.join_w` with an ARBITRARY word `W t` at every seam time `t` (gluing of D.14: a division of a box into boxes of different sizes; the seams need not cross the whole box). The proof is that of `join_ch`. No axioms, no `sorry`.
-/
import FH.KG_Glue
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG
local notation "er" => ENNReal.ofReal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
open Classical in
/-- **one glued history** -/
theorem join_w {lev : ι → ℕ} (T : Lay I B Q S lev) {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (hE : Supp Φ) {e : Ext} {lam : Record} {W : ℝ → Word} (w0 : ∀ x ∈ Q.sites, W Q.t0 x = lam.wlo x) (w1 : ∀ x ∈ Q.sites, W Q.t1 x = lam.whi x)
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ∉ S) (he : e.ok Q lam) {ℓ : List Ev} (hs : ℓ.Pairwise fun y z => y.1 < z.1)
    (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S) {L : List Ev} (hL : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) (hok : ∀ y ∈ L, y.2.ok Q.sites) :
    ENNReal.ofReal (Real.exp (-(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * P.ε₀)))) * ENNReal.ofReal (L.map (ampL P 0 z3)).prod *
        ∏ i ∈ I, wL P 0 z3 (PhiOn Φ (B i) .open_) (B i) (W (B i).t0) (W (B i).t1) (recP (B i) lam L (W (B i).t0) (W (B i).t1)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) ≤
      wL P 0 z3 (PhiOn Φ Q e) Q lam.wlo lam.whi lam.timed ℓ := by
  have D := T.D
  let u : ι → Word := fun i => W (B i).t0
  let v : ι → Word := fun i => W (B i).t1
  by_cases hz : ∃ i ∈ I, wL P 0 z3 (PhiOn Φ (B i) .open_) (B i) (u i) (v i) (recP (B i) lam L (W (B i).t0) (W (B i).t1)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) = 0
  · obtain ⟨i, hi, h⟩ := hz
    rw [Finset.prod_eq_zero hi h, mul_zero]; exact zero_le _
  push_neg at hz
  set l := chron (lam.timed ++ ℓ.map HX.Cu.tmE) with hl
  let Fi : ι → List Timed := fun i => (ℓ.filter fun y => inP (B i) y.1 y.2).map HX.Cu.tmE
  let li : ι → List Timed := fun i => chron ((recP (B i) lam L (W (B i).t0) (W (B i).t1)).timed ++ Fi i)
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
  have half : ∀ i ∈ I, ∀ x ∈ (B i).sites, ch (alx x (li i)) (W (B i).t0 x) = some (W (B i).t1 x) := fun i hi x hx => by
    obtain ⟨V, h1, h2⟩ := (c i hi).2
    rw [(run_ch _ _ _).1 h1 x, h2 x hx]
  have hlt : ∀ i, (B i).t0 < (B i).t1 := fun i => by unfold Box.t1; linarith [(B i).hlen]
  -- from the start of a piece to its end
  have step : ∀ i ∈ I, ∀ x ∈ (B i).sites, ((B i).t1 ∈ S ∨ (B i).t1 = Q.t1) → ch ((alx x l).filter fun q => decide (q.1 ≤ (B i).t0)) (lam.wlo x) = some (W (B i).t0 x) →
      ch ((alx x l).filter fun q => decide (q.1 ≤ (B i).t1)) (lam.wlo x) = some (W (B i).t1 x) := fun i hi x hx h1 h => by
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
  have start : ∀ n, ∀ i ∈ I, lev i = n → ∀ x ∈ (B i).sites, ch ((alx x l).filter fun q => decide (q.1 ≤ (B i).t0)) (lam.wlo x) = some (W (B i).t0 x) := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hn x hx
      rcases T.prev i hi with h | ⟨h, h'⟩
      · rw [h, List.filter_eq_nil_iff.2 fun q hq => by have := (tq x q hq).1; simpa using this, w0 x ((D.sub i hi).1 hx)]; rfl
      · obtain ⟨j, hj, hxj, h1, h2⟩ := h' x hx
        rw [← h1]
        exact step j hj x hxj (Or.inl (h1 ▸ h)) (ih _ (hn ▸ h2) j hj rfl x hxj)
  let v0 : Word := fun x => if x ∈ Q.sites then lam.whi x else lam.wlo x
  -- the glued history runs
  have hr : run l lam.wlo = some v0 := by
    refine (run_ch _ _ _).2 fun x => ?_
    by_cases hx : x ∈ Q.sites
    · obtain ⟨j, hj, hxj, h1⟩ := T.last x hx
      have := step j hj x hxj (Or.inr h1) (start _ j hj rfl x hxj)
      rw [h1, List.filter_eq_self.2 fun q hq => by have := (tq x q hq).2.1.le; simpa using this, w1 x hx] at this
      rw [this]; simp only [v0, if_pos hx]
    · have : alx x l = [] := by
        unfold alx; rw [List.filter_eq_nil_iff.2 fun a ha => ?_]; · rfl
        simp only [decide_eq_true_eq]; rintro ⟨u, hu, e⟩; exact hx (e ▸ (hin a ha).2.2 u hu)
      rw [this]; simp only [v0, if_neg hx]; rfl
  have hv : ∀ x ∈ Q.sites, v0 x = lam.whi x := fun x hx => if_pos hx
  have hu : ∀ i ∈ I, ∀ x ∈ (B i).sites, u i x = wordAt lam.wlo l (B i).t0 x := fun i hi x hx =>
    Option.some.inj ((start _ i hi rfl x hx).symm.trans (word_ch so hr (B i).t0 x))
  have hW : ∀ i ∈ I, ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 → wordAt (u i) (li i) t x = wordAt lam.wlo l t x := fun i hi x hx t h1 h2 =>
    piece_word so (chron_so _) hr (hlt i) (hu i hi) (hA i hi) (hO i hi) hx h1.le h2
  have hocc := occ_split D lam.wlo l hW
  have x1 := ext_agreeQ he so hin hr hv
  have ph := phi_cutQ D hΦ hE (e := e) (h := ⟨lam.wlo, l⟩) (h' := fun i => ⟨u i, li i⟩) (fun i hi X hX => piece_agree so (chron_so _) hr (hlt i) (hu i hi) (hA i hi) (hO i hi) hX) x1
  have wi : ∀ i ∈ I, wL P 0 z3 (PhiOn Φ (B i) .open_) (B i) (u i) (v i) (recP (B i) lam L (W (B i).t0) (W (B i).t1)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) =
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
  have E : -(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * P.ε₀)) + ∑ i ∈ I, (P.τ * P.μ * occupation (B i) (u i) (li i) + z3 2 * (occupation (B i) (u i) (li i) - P.ν * (B i).vol) + PhiOn Φ (B i) .open_ ⟨u i, li i⟩) ≤
      P.τ * P.μ * occupation Q lam.wlo l + z3 2 * (occupation Q lam.wlo l - P.ν * Q.vol) + PhiOn Φ Q e ⟨lam.wlo, l⟩ := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hocc]
    simp only [z3, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  have E' := Real.exp_le_exp.2 E
  rw [Real.exp_add] at E'
  calc _ = ((ℓ.filter fun y => Cr I B y.1 y.2).map (ampL P 0 z3)).prod * (∏ i ∈ I, ((ℓ.filter fun y => inP (B i) y.1 y.2).map (ampL P 0 z3)).prod) *
        (Real.exp (-(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * P.ε₀))) * Real.exp (∑ i ∈ I, (P.τ * P.μ * occupation (B i) (u i) (li i) + z3 2 * (occupation (B i) (u i) (li i) - P.ν * (B i).vol) + PhiOn Φ (B i) .open_ ⟨u i, li i⟩))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left E' (mul_nonneg (pr0 P _) (Finset.prod_nonneg fun i _ => pr0 P _))
variable {T₀ : Set ℝ}
open Classical in
/-- **gluing, integrated** -/
theorem glue_w {lev : ι → ℕ} (T : Lay I B Q T₀ lev) {S : State} (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ) (hE : Supp S.Φ) {e : Ext} {lam : Record} {W₀ : ℝ → Word} (w0 : ∀ x ∈ Q.sites, W₀ Q.t0 x = lam.wlo x) (w1 : ∀ x ∈ Q.sites, W₀ Q.t1 x = lam.whi x)
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ∉ T₀) (he : e.ok Q lam) {m : ℕ} (e1 : Fin m → FreeEvent) (ok : ∀ i, (e1 i).ok Q.sites) {Sl : Set (Fin m → ℝ)} (hSm : MeasurableSet Sl)
    (hSl : ∀ s ∈ Sl, StrictMono s ∧ ∀ i, Q.t0 < s i ∧ s i < Q.t1 ∧ s i ∉ T₀ ∧ Cr I B (s i) (e1 i)) {A : ℝ} (hA : 0 ≤ A) (hamp : ∀ i t, A ≤ ampL S.P 0 z3 (t, e1 i))
    (x : ι → ℝ) (hx : ∀ s ∈ Sl, ∀ i ∈ I, lower (x i) (Zfree S 0 .open_ (B i) (recP (B i) lam (lst s e1) (W₀ (B i).t0) (W₀ (B i).t1)))) :
    er (Real.exp (-(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * S.P.ε₀)))) * er (A ^ m) * er (Real.exp (∑ i ∈ I, x i)) * volume Sl ≤ Zfree S 0 e Q lam := by
  have D := T.D
  set W := up (Wk S.P 0 z3 (PhiOn S.Φ Q e) Q lam.wlo lam.whi lam.timed) with hW
  have mG : MM W := wk_mm hP hM e Q _ _ _
  set K := er (Real.exp (-(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * S.P.ε₀)))) with hK
  rw [zfree_J, shuffleT mG Q.t0 Q.t1 (Cr_meas I B)]
  refine le_trans ?_ (ENNReal.le_tsum m)
  refine le_trans ?_ (ENNReal.le_tsum e1)
  refine le_trans ?_ (lintegral_mono_set (s := Sl) fun s hs => ⟨(hSl s hs).1, fun i => ⟨((hSl s hs).2 i).1, ((hSl s hs).2 i).2.1⟩⟩)
  rw [← setLIntegral_const]
  refine setLIntegral_mono' hSm fun s hs => ?_
  obtain ⟨s1, s2⟩ := hSl s hs
  rw [ind_t fun i => (s2 i).2.2.2, one_mul]
  -- the pieces
  let H : ι → Multiset Ev → ℝ≥0∞ := fun i => up (Wk S.P 0 z3 (PhiOn S.Φ (B i) .open_) (B i) (W₀ (B i).t0) (W₀ (B i).t1) (recP (B i) lam (lst s e1) (W₀ (B i).t0) (W₀ (B i).t1)).timed)
  have mH : ∀ i, MM (H i) := fun i => wk_mm hP hM .open_ (B i) _ _ _
  have hI : ∀ ev, MeasurableSet {t : ℝ | ∃ i ∈ I, inP (B i) t ev} := fun ev => by
    rw [show {t : ℝ | ∃ i ∈ I, inP (B i) t ev} = ⋃ i ∈ I, {t | inP (B i) t ev} by ext; simp]
    exact Finset.measurableSet_biUnion _ fun i _ => inP_meas (B i) ev
  have fin : (T₀ ∪ Set.range s : Set ℝ).Finite := D.cnt.union (Set.finite_range _)
  have b1 : J Q.t0 Q.t1 (fun M => (K * er (A ^ m)) * (ind (∀ x ∈ M, ∃ i ∈ I, inP (B i) x.1 x.2) * ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2))) ≤
      J Q.t0 Q.t1 (fun M => ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * W (ms s e1 + M)) := by
    refine J_le fin.countable fun n t ev ht hS => ?_
    by_cases c3 : ∀ x ∈ ms t ev, ∃ i ∈ I, inP (B i) x.1 x.2
    swap; · rw [ind_f c3, zero_mul, mul_zero]; exact zero_le _
    have c3' : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2 := fun x hx h => by obtain ⟨i, hi, h1⟩ := c3 x hx; exact h i hi h1
    rw [ind_t c3, one_mul, ind_t c3', one_mul]
    have nd : ((ms s e1 + ms t ev).map Prod.fst).Nodup := by
      rw [Multiset.map_add]
      refine Multiset.nodup_add.2 ⟨ms_nodup.2 s1.injective, ms_nodup.2 ht.1.injective, ?_⟩
      refine Multiset.disjoint_left.2 fun {r} h3 h4 => ?_
      have me : ∀ {n : ℕ} (t : Fin n → ℝ) (ev : Fin n → FreeEvent) (r : ℝ), r ∈ (ms t ev).map Prod.fst → ∃ i, t i = r := fun t ev r hr => by
        unfold ms at hr; rw [Multiset.map_map] at hr
        obtain ⟨i, -, h⟩ := Multiset.mem_map.1 hr; exact ⟨i, h⟩
      obtain ⟨i, rfl⟩ := me _ _ _ h3; obtain ⟨j, hj⟩ := me _ _ _ h4
      exact hS j (Or.inr ⟨i, hj.symm⟩)
    obtain ⟨n', ts', ev', st, hms⟩ := srt_ex nd
    set ℓ : List Ev := lst ts' ev' with hℓ
    have sℓ : Srt ℓ := srt_ofFn ev' st
    have eℓ : ((ℓ : List Ev) : Multiset Ev) = ms s e1 + ms t ev := by rw [hℓ, lst_ms, hms]
    have mem : ∀ y ∈ ℓ, y ∈ ms s e1 ∨ y ∈ ms t ev := fun y hy => Multiset.mem_add.1 (eℓ ▸ (Multiset.mem_coe.2 hy))
    have crS : ∀ y ∈ ms s e1, Cr I B y.1 y.2 := (ms_forall (p := fun t e => Cr I B t e)).2 fun i => (s2 i).2.2.2
    have fC : (ℓ.filter fun y => Cr I B y.1 y.2 : List Ev).Perm (lst s e1) := by
      refine Multiset.coe_eq_coe.1 ?_
      rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_eq_self.2 crS, Multiset.filter_eq_nil.2 c3', add_zero, lst_ms]
    have fP : ∀ i ∈ I, H i ((ms t ev).filter fun x => inP (B i) x.1 x.2) = wL S.P 0 z3 (PhiOn S.Φ (B i) .open_) (B i) (W₀ (B i).t0) (W₀ (B i).t1) (recP (B i) lam (lst s e1) (W₀ (B i).t0) (W₀ (B i).t1)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) := fun i hi => by
      have : ((ms t ev).filter fun x => inP (B i) x.1 x.2) = ((ℓ.filter fun y => inP (B i) y.1 y.2 : List Ev) : Multiset Ev) := by
        rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_eq_nil.2 fun y hy => crS y hy i hi, zero_add]
      rw [this]; exact up_wk S.P 0 z3 _ (B i) _ _ _ (sℓ.filter _)
    have tℓ : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ T₀ := fun y hy => by
      rcases mem y hy with h | h
      · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ T₀)).2 (fun i => ⟨(s2 i).1, (s2 i).2.1, (s2 i).2.2.1⟩) y h
      · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ T₀)).2 (fun i => ⟨(ht.2 i).1, (ht.2 i).2, fun h => hS i (Or.inl h)⟩) y h
    have key := join_w T hP hE w0 w1 hU he sℓ tℓ fC.symm (lst_forall (p := fun y => y.2.ok Q.sites) |>.2 ok)
    rw [Finset.prod_congr rfl fP]
    have e2 : W (ms s e1 + ms t ev) = wL S.P 0 z3 (PhiOn S.Φ Q e) Q lam.wlo lam.whi lam.timed ℓ := by rw [← eℓ]; exact up_wk _ _ _ _ _ _ _ _ sℓ
    rw [e2]
    refine le_trans (mul_le_mul_right' (mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_) _) _) key
    rw [List.map_ofFn, List.prod_ofFn]
    calc A ^ m = ∏ _i : Fin m, A := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hA) fun i _ => hamp i (s i)
  refine le_trans ?_ b1
  rw [J_mul (MM.indmul (G := fun M => ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2)) (fun n ev => Finset.measurable_prod _ fun i _ => ((mH i).filt (inP_meas (B i))) n ev) (p := fun t ev => ∃ i ∈ I, inP (B i) t ev) hI),
    J_classes Q.t0 Q.t1 (fun i => inP_meas (B i)) mH I fun i hi j hj t ev h h' => D.inj hi hj h h']
  refine mul_le_mul_left' ?_ _
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod' fun i hi => (of_lower (hx s hs i hi)).trans ?_
  rw [zfree_J]
  refine J_grow (D.sub i hi).2.1 (D.sub i hi).2.2 fun n ts ev hts hn => ?_
  have sl : Srt (lst ts ev) := srt_ofFn ev hts.1
  show up _ (ms ts ev) = 0
  rw [← lst_ms]
  refine (up_wk S.P 0 z3 _ (B i) _ _ _ sl).trans ?_
  unfold wL; dsimp only
  refine if_neg fun h => hn fun j => ?_
  exact ⟨ok_units (h.1 (ts j, ev j) (by rw [List.mem_ofFn']; exact ⟨j, rfl⟩)), (hts.2 j).1, (hts.2 j).2⟩
end FH.QF
#print axioms FH.QF.glue_w
