/-
FH.Q_Join: `join_pt`, the converse direction of `FH.HX.Cu.cut_pt` for a division with ONE time seam `tm` (one step of Operation A: two time layers). Histories of the pieces whose words match at the seam (`wm`) and given
crossing moves `L` glue to a history of the box; its weight is at least `e^{-2 ε₀ · boundary cells}` × rates of the crossing moves × the product of the weights of the pieces (l. 3198). No axioms, no `sorry`.
-/
import FH.Q_Cut
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {tm : ℝ}
/-- two time layers -/
structure Two (I : Finset ι) (B : ι → Box) (Q : Box) (tm : ℝ) : Prop where
  D : Dv I B Q {tm}
  lt : Q.t0 < tm ∧ tm < Q.t1
  two : ∀ i ∈ I, ((B i).t0 = Q.t0 ∧ (B i).t1 = tm) ∨ ((B i).t0 = tm ∧ (B i).t1 = Q.t1)
/-- initial and final word of a piece: those of the box, and `wm` at the seam -/
def wl (B : ι → Box) (Q : Box) (lam : Record) (wm : Word) (i : ι) : Word := if (B i).t0 = Q.t0 then lam.wlo else wm
def wr (B : ι → Box) (Q : Box) (lam : Record) (wm : Word) (i : ι) : Word := if (B i).t0 = Q.t0 then wm else lam.whi
open Classical in
/-- the record of a piece: inherited actions and half-actions of the crossing moves -/
def rP (B : ι → Box) (Q : Box) (lam : Record) (wm : Word) (L : List Ev) (i : ι) : Record := recP (B i) lam L (wl B Q lam wm i) (wr B Q lam wm i)
abbrev z3 : Fin 3 → ℝ := 0
theorem ampL0 (P : Params) (y : Ev) : 0 ≤ ampL P 0 z3 y := ampL_nn le_rfl y
theorem pr0 (P : Params) (l : List Ev) : 0 ≤ (l.map (ampL P 0 z3)).prod := by
  induction l with
  | nil => simp
  | cons y l ih => rw [List.map_cons, List.prod_cons]; exact mul_nonneg (ampL0 P y) ih
open Classical in
/-- **one glued history** -/
theorem join_pt (T : Two I B Q tm) {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (hE : Supp Φ) {e : Ext} {lam : Record} {wm : Word}
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ≠ tm) (he : e.ok Q lam) {ℓ : List Ev} (hs : ℓ.Pairwise fun y z => y.1 < z.1)
    (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ≠ tm) {L : List Ev} (hL : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) (hok : ∀ y ∈ L, y.2.ok Q.sites) :
    ENNReal.ofReal (Real.exp (-(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * P.ε₀)))) * ENNReal.ofReal (L.map (ampL P 0 z3)).prod *
        ∏ i ∈ I, wL P 0 z3 (PhiOn Φ (B i) .open_) (B i) (wl B Q lam wm i) (wr B Q lam wm i) (rP B Q lam wm L i).timed (ℓ.filter fun y => inP (B i) y.1 y.2) ≤
      wL P 0 z3 (PhiOn Φ Q e) Q lam.wlo lam.whi lam.timed ℓ := by
  have D := T.D
  set u := wl B Q lam wm with hu'
  set v := wr B Q lam wm with hv'
  by_cases hz : ∃ i ∈ I, wL P 0 z3 (PhiOn Φ (B i) .open_) (B i) (u i) (v i) (rP B Q lam wm L i).timed (ℓ.filter fun y => inP (B i) y.1 y.2) = 0
  · obtain ⟨i, hi, h⟩ := hz
    rw [Finset.prod_eq_zero hi h, mul_zero]; exact zero_le _
  push_neg at hz
  set l := chron (lam.timed ++ ℓ.map HX.Cu.tmE) with hl
  let Fi : ι → List Timed := fun i => (ℓ.filter fun y => inP (B i) y.1 y.2).map HX.Cu.tmE
  let li : ι → List Timed := fun i => chron ((rP B Q lam wm L i).timed ++ Fi i)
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
  have hin' : ∀ a ∈ l, (Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites) ∧ a.t ≠ tm := fun a ha => by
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
  have tq : ∀ x, ∀ q ∈ alx x l, Q.t0 < q.1 ∧ q.1 < Q.t1 ∧ q.1 ≠ tm := fun x q hq => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    have := hin' a (List.mem_of_mem_filter ha)
    exact ⟨this.1.1, this.1.2.1, this.2⟩
  obtain ⟨t01, t12⟩ := T.lt
  -- the two halves of the actions at one site
  have low : ∀ i ∈ I, (B i).t0 = Q.t0 ∧ (B i).t1 = tm → ∀ x ∈ (B i).sites, (alx x l).filter (fun q => decide (q.1 ≤ tm)) = alx x (li i) := fun i hi h x hx => by
    rw [hA i hi x hx]
    refine List.filter_congr fun q hq => ?_
    obtain ⟨q1, q2, q3⟩ := tq x q hq
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; rw [h.1, h.2]
    exact ⟨fun h => ⟨q1, lt_of_le_of_ne h q3⟩, fun h => h.2.le⟩
  have upp : ∀ i ∈ I, (B i).t0 = tm ∧ (B i).t1 = Q.t1 → ∀ x ∈ (B i).sites, (alx x l).filter (fun q => decide (tm < q.1)) = alx x (li i) := fun i hi h x hx => by
    rw [hA i hi x hx]
    refine List.filter_congr fun q hq => ?_
    obtain ⟨q1, q2, q3⟩ := tq x q hq
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; rw [h.1, h.2]
    exact ⟨fun h => ⟨h, q2⟩, fun h => h.1⟩
  have uv_lo : ∀ i, (B i).t0 = Q.t0 → u i = lam.wlo ∧ v i = wm := fun i h => ⟨if_pos h, if_pos h⟩
  have uv_hi : ∀ i, (B i).t0 = tm → u i = wm ∧ v i = lam.whi := fun i h => by
    have : ¬ (B i).t0 = Q.t0 := by rw [h]; exact t01.ne'
    exact ⟨if_neg this, if_neg this⟩
  have half : ∀ i ∈ I, ∀ x ∈ (B i).sites, ch (alx x (li i)) (u i x) = some (v i x) := fun i hi x hx => by
    obtain ⟨V, h1, h2⟩ := (c i hi).2
    rw [(run_ch _ _ _).1 h1 x, h2 x hx]
  have lowS : ∀ x ∈ Q.sites, ch ((alx x l).filter fun q => decide (q.1 ≤ tm)) (lam.wlo x) = some (wm x) := fun x hx => by
    obtain ⟨i, hi, x1, x2, x3⟩ := D.cov x hx ((Q.t0 + tm) / 2) (by linarith) (by linarith) (by simp only [Set.mem_singleton_iff]; intro h; linarith)
    rcases T.two i hi with h | h
    swap; · rw [h.1] at x2; linarith
    have := half i hi x x1
    rw [(uv_lo i h.1).1, (uv_lo i h.1).2] at this
    rw [low i hi h x x1]; exact this
  have uppS : ∀ x ∈ Q.sites, ch ((alx x l).filter fun q => decide (tm < q.1)) (wm x) = some (lam.whi x) := fun x hx => by
    obtain ⟨i, hi, x1, x2, x3⟩ := D.cov x hx ((tm + Q.t1) / 2) (by linarith) (by linarith) (by simp only [Set.mem_singleton_iff]; intro h; linarith)
    rcases T.two i hi with h | h
    · rw [h.2] at x3; linarith
    have := half i hi x x1
    rw [(uv_hi i h.1).1, (uv_hi i h.1).2] at this
    rw [upp i hi h x x1]; exact this
  -- the glued history runs
  let v0 : Word := fun x => if x ∈ Q.sites then lam.whi x else lam.wlo x
  have hr : run l lam.wlo = some v0 := by
    refine (run_ch _ _ _).2 fun x => ?_
    by_cases hx : x ∈ Q.sites
    · rw [split_at Prod.fst (alx_sorted so x) tm, ch_append, lowS x hx, Option.bind_some, uppS x hx]; simp only [v0, if_pos hx]
    · have : alx x l = [] := by
        unfold alx; rw [List.filter_eq_nil_iff.2 fun a ha => ?_]; · rfl
        simp only [decide_eq_true_eq]; rintro ⟨u, hu, e⟩; exact hx (e ▸ (hin a ha).2.2 u hu)
      rw [this]; simp only [v0, if_neg hx]; rfl
  have hv : ∀ x ∈ Q.sites, v0 x = lam.whi x := fun x hx => if_pos hx
  have hlt : ∀ i, (B i).t0 < (B i).t1 := fun i => by unfold Box.t1; linarith [(B i).hlen]
  have hu : ∀ i ∈ I, ∀ x ∈ (B i).sites, u i x = wordAt lam.wlo l (B i).t0 x := fun i hi x hx => by
    have w := word_ch so hr (B i).t0 x
    rcases T.two i hi with h | h
    · rw [(uv_lo i h.1).1]
      rw [h.1, List.filter_eq_nil_iff.2 fun q hq => by have := (tq x q hq).1; simpa using this] at w
      rw [h.1]; exact Option.some.inj w
    · rw [(uv_hi i h.1).1]
      rw [h.1, lowS x ((D.sub i hi).1 hx)] at w
      rw [h.1]; exact Option.some.inj w
  have hW : ∀ i ∈ I, ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 → wordAt (u i) (li i) t x = wordAt lam.wlo l t x := fun i hi x hx t h1 h2 =>
    piece_word so (chron_so _) hr (hlt i) (hu i hi) (hA i hi) (hO i hi) hx h1.le h2
  have hocc := occ_split D lam.wlo l hW
  have x1 := ext_agreeQ he so hin hr hv
  have ph := phi_cutQ D hΦ hE (e := e) (h := ⟨lam.wlo, l⟩) (h' := fun i => ⟨u i, li i⟩) (fun i hi X hX => piece_agree so (chron_so _) hr (hlt i) (hu i hi) (hA i hi) (hO i hi) hX) x1
  have wi : ∀ i ∈ I, wL P 0 z3 (PhiOn Φ (B i) .open_) (B i) (u i) (v i) (rP B Q lam wm L i).timed (ℓ.filter fun y => inP (B i) y.1 y.2) =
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
end FH.QG
#print axioms FH.QG.join_pt
