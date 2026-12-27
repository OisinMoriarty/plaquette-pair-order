/-
FH.KG_Shift: three facts on the open kernel. `zfree_congr`: it depends on the prescribed actions only through what each site sees at each time, and on the words only inside the box. `zfree_shift`: it is invariant under
translations by periods (even sites, integer times). `zfree_del`: the kernel without the terms that read boundary sites, and with forbidden times, is at most `e^{ε₀ · boundary cells}` times the open kernel. No axioms, no `sorry`.
-/
import FH.KG_Glue
import FH.R3_PotOk
import FH.DX_Torus
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.KG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG
local notation "er" => ENNReal.ofReal
/-! ## what a site sees -/
theorem run_on {R : Finset Site} {l : List Timed} (hR : ∀ a ∈ l, ∀ u ∈ a.us, u.x ∈ R) (w w' : Word) :
    (∃ v, run l w = some v ∧ ∀ x ∈ R, v x = w' x) ↔ ∀ x ∈ R, ch (alx x l) (w x) = some (w' x) := by
  classical
  constructor
  · rintro ⟨v, h1, h2⟩ x hx; rw [(run_ch _ _ _).1 h1 x, h2 x hx]
  · intro h
    refine ⟨fun x => if x ∈ R then w' x else w x, (run_ch _ _ _).2 fun x => ?_, fun x hx => if_pos hx⟩
    by_cases hx : x ∈ R
    · rw [if_pos hx]; exact h x hx
    · have : alx x l = [] := by
        unfold alx; rw [List.filter_eq_nil_iff.2 fun a ha => ?_]; · rfl
        simp only [decide_eq_true_eq]; rintro ⟨u, hu, e⟩; exact hx (e ▸ hR a ha u hu)
      rw [this, if_neg hx]; rfl
section
variable {R : Finset Site} {l l' : List Timed} (hl : So' Timed.t l) (hl' : So' Timed.t l') {w w2 v v2 : Word} (hr : run l w = some v) (hr2 : run l' w2 = some v2)
  (hA : ∀ x ∈ R, alx x l = alx x l') (hw : ∀ x ∈ R, w x = w2 x)
include hl hl' hr hr2 hA hw
theorem word_on {x : Site} (hx : x ∈ R) (t : ℝ) : wordAt w l t x = wordAt w2 l' t x := by
  have a1 := word_ch hl hr t x
  have a2 := word_ch hl' hr2 t x
  rw [hA x hx, hw x hx, a2] at a1
  exact (Option.some.inj a1).symm
theorem agree_on {X : Finset Cell} (hX : ∀ z ∈ X, z.1 ∈ R) : AgreeOn X ⟨w, l⟩ ⟨w2, l'⟩ := by
  intro z hz
  refine ⟨fun t _ => word_on hl hl' hr hr2 hA hw (hX z hz) t, ?_⟩
  have key : ∀ (l : List Timed) (I : ∀ a : Timed, Decidable (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1)), ((l.filter fun a => @decide (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1) (I a)).map fun a => (a.t, a.us.filter (fun u => decide (u.x = z.1)), a.pin)) =
      (alx z.1 l).filter fun q => @decide (q.1 ∈ cellTime z.2) (Classical.propDecidable _) := fun l I => by
    unfold alx; rw [List.filter_map, List.filter_filter]
    congr 1; exact List.filter_congr fun a _ => by rw [Bool.eq_iff_iff]; simp
  dsimp only
  exact (key l _).trans ((congrArg _ (hA z.1 (hX z hz))).trans (key l' _).symm)
end
theorem units_in {R : Finset Site} {pres : List Timed} (hp : ∀ a ∈ pres, ∀ u ∈ a.us, u.x ∈ R) {ℓ : List Ev} (ho : ∀ y ∈ ℓ, y.2.ok R) : ∀ a ∈ chron (pres ++ ℓ.map HX.Cu.tmE), ∀ u ∈ a.us, u.x ∈ R := fun a ha => by
  rcases List.mem_append.1 ((chron_perm _).mem_iff.1 ha) with h | h
  · exact hp a h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact ok_units (ho y hy)
/-- **the kernel sees the prescribed actions site by site** -/
theorem zfree_congr {S : State} (hP : PotOk S.P S.Φ) (Q : Box) {lam lam' : Record} (h1 : ∀ x ∈ Q.sites, lam.wlo x = lam'.wlo x) (h2 : ∀ x ∈ Q.sites, lam.whi x = lam'.whi x)
    (i1 : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) (i2 : ∀ a ∈ lam'.acts, a.u.x ∈ Q.sites) (ha : ∀ x ∈ Q.sites, ∀ t, alx x (fib t lam.timed) = alx x (fib t lam'.timed)) :
    Zfree S 0 .open_ Q lam = Zfree S 0 .open_ Q lam' := by
  unfold Zfree Zcirc kernel
  refine tsum_congr fun n => tsum_congr fun ev => lintegral_congr fun ts => ?_
  change weight S.P 0 z3 _ Q _ _ _ ts ev = weight S.P 0 z3 _ Q _ _ _ ts ev
  rw [weight_wL, weight_wL]
  set ℓ : List Ev := List.ofFn fun i => (ts i, ev i)
  have j1 : ∀ {lam : Record}, (∀ a ∈ lam.acts, a.u.x ∈ Q.sites) → ∀ a ∈ lam.timed, ∀ u ∈ a.us, u.x ∈ Q.sites := fun h a ha u hu => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; rw [List.mem_singleton.1 hu]; exact h b hb
  have so := chron_so (lam.timed ++ ℓ.map HX.Cu.tmE)
  have so' := chron_so (lam'.timed ++ ℓ.map HX.Cu.tmE)
  have hA : ∀ x ∈ Q.sites, alx x (chron (lam.timed ++ ℓ.map HX.Cu.tmE)) = alx x (chron (lam'.timed ++ ℓ.map HX.Cu.tmE)) := fun x hx =>
    fibg_ext Prod.fst (alx_sorted so x) (alx_sorted so' x) fun t => by rw [alx_chron, alx_chron, fib_append, fib_append, alx_append, alx_append, ha x hx t]
  unfold wL; dsimp only
  by_cases ho : ∀ y ∈ ℓ, y.2.ok Q.sites
  swap; · rw [if_neg fun h => ho h.1, if_neg fun h => ho h.1]
  have u1 := units_in (j1 i1) ho
  have u2 := units_in (j1 i2) ho
  have e : (∃ v, run (chron (lam.timed ++ ℓ.map HX.Cu.tmE)) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x) ↔ ∃ v, run (chron (lam'.timed ++ ℓ.map HX.Cu.tmE)) lam'.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam'.whi x := by
    rw [run_on u1, run_on u2]
    exact forall_congr' fun x => forall_congr' fun hx => by rw [hA x hx, h1 x hx, h2 x hx]
  by_cases c : ∃ v, run (chron (lam.timed ++ ℓ.map HX.Cu.tmE)) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x
  swap; · rw [if_neg fun h => c h.2, if_neg fun h => c (e.2 h.2)]
  rw [if_pos ⟨ho, c⟩, if_pos ⟨ho, e.1 c⟩]
  obtain ⟨v2, hr2, -⟩ := e.1 c
  obtain ⟨v, hr, -⟩ := c
  have ew : occupation Q lam.wlo (chron (lam.timed ++ ℓ.map HX.Cu.tmE)) = occupation Q lam'.wlo (chron (lam'.timed ++ ℓ.map HX.Cu.tmE)) := by
    unfold occupation; congr 1; funext t; unfold count
    rw [Finset.sum_congr rfl fun x hx => by rw [word_on so so' hr hr2 hA h1 hx t]]
  have ep : PhiOn S.Φ Q .open_ ⟨lam.wlo, chron (lam.timed ++ ℓ.map HX.Cu.tmE)⟩ = PhiOn S.Φ Q .open_ ⟨lam'.wlo, chron (lam'.timed ++ ℓ.map HX.Cu.tmE)⟩ := by
    show PhiOpen _ _ _ = PhiOpen _ _ _
    unfold PhiOpen
    refine tsum_congr fun X => ?_
    by_cases hX : Q.inside X
    · rw [if_pos hX, if_pos hX]; exact hP.reads X _ _ (agree_on so so' hr hr2 hA h1 fun z hz => (hX z hz).1)
    · rw [if_neg hX, if_neg hX]
  rw [ew, ep]
/-! ## translations -/
def shE (a : Site) : FreeEvent → FreeEvent
  | .move x h p q p' q' => .move (x.1 + a.1, x.2 + a.2) h p q p' q'
  | .pin x p p' => .pin (x.1 + a.1, x.2 + a.2) p p'
def shEq (a : Site) : FreeEvent ≃ FreeEvent := ⟨shE a, shE (-a.1, -a.2), fun e => by cases e <;> simp [shE], fun e => by cases e <;> simp [shE]⟩
theorem nbr_sh (a x : Site) (h : Bool) : nbr (x.1 + a.1, x.2 + a.2) h = ((nbr x h).1 + a.1, (nbr x h).2 + a.2) := by
  unfold nbr; cases h <;> simp <;> ring
theorem units_sh (a : Site) (e : FreeEvent) : (shE a e).units = e.units.map (R3.umap (R3.eAdd a)) := by
  cases e with
  | move x h p q p' q' => simp only [shE, FreeEvent.units, nbr_sh]; rfl
  | pin => rfl
theorem pin_sh (a : Site) (e : FreeEvent) : (shE a e).isPin = e.isPin := by cases e <;> rfl
theorem amp_sh (P : Params) (g : ℝ) (a : Site) (e : FreeEvent) : amplitude P g (shE a e) = amplitude P g e := by cases e <;> rfl
/-- `Q'` is `Q` translated by the sites `a` and the time `j` -/
structure Tr (a : Site) (j : ℤ) (Q Q' : Box) : Prop where
  x1 : Q'.x1 = Q.x1 + a.1
  x2 : Q'.x2 = Q.x2 + a.2
  L1 : Q'.L1 = Q.L1
  L2 : Q'.L2 = Q.L2
  t0 : Q'.t0 = Q.t0 + j
  len : Q'.len = Q.len
variable {a : Site} {j : ℤ} {Q Q' : Box}
theorem Tr.mem (h : Tr a j Q Q') (x : Site) : R3.eAdd a x ∈ Q'.sites ↔ x ∈ Q.sites := by
  rw [mem_s, mem_s, h.x1, h.x2, h.L1, h.L2]; simp only [R3.eAdd, Equiv.coe_fn_mk]; omega
theorem Tr.img (h : Tr a j Q Q') : Q'.sites = Q.sites.map (R3.eAdd a).toEmbedding := by
  ext x; rw [Finset.mem_map_equiv, ← h.mem, Equiv.apply_symm_apply]
theorem Tr.t1 (h : Tr a j Q Q') : Q'.t1 = Q.t1 + j := by unfold Box.t1; rw [h.t0, h.len]; ring
theorem ok_sh (h : Tr a j Q Q') (e : FreeEvent) : (shE a e).ok Q'.sites ↔ e.ok Q.sites := by
  cases e with
  | move x o p q p' q' =>
    have h1 := h.mem x; have h2 := h.mem (nbr x o)
    simp only [R3.eAdd, Equiv.coe_fn_mk] at h1 h2
    simp only [shE, FreeEvent.ok, nbr_sh, h1, h2]
  | pin x p p' => have h1 := h.mem x; simp only [R3.eAdd, Equiv.coe_fn_mk] at h1; simp only [shE, FreeEvent.ok, h1]
def shX (a : Site) (j : ℤ) : Finset Cell ≃ Finset Cell :=
  ⟨shiftCells a j, shiftCells (-a.1, -a.2) (-j), fun X => by unfold shiftCells; rw [Finset.image_image]; refine (Finset.image_congr (g := id) fun z _ => by simp).trans Finset.image_id, fun X => by unfold shiftCells; rw [Finset.image_image]; refine (Finset.image_congr (g := id) fun z _ => by simp).trans Finset.image_id⟩
theorem inside_sh (h : Tr a j Q Q') (X : Finset Cell) : Q'.inside (shiftCells a j X) ↔ Q.inside X := by
  unfold Box.inside shiftCells
  simp only [Finset.forall_mem_image]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  refine and_congr (h.mem z.1) ?_
  rw [h.t0, h.t1]
  constructor
  · intro H t ht
    have := H (show t + j ∈ cellTime (z.2 + j) from ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro H t ht
    have h1 := ht.1; have h2 := ht.2; push_cast at h1 h2
    have := H (show t - j ∈ cellTime z.2 from ⟨by linarith, by linarith⟩)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
theorem phi_sh {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (e1 : Even a.1) (e2 : Even a.2) (h : Tr a j Q Q') (H : History) : PhiOpen Φ Q' (H.shift a j) = PhiOpen Φ Q H := by
  unfold PhiOpen
  rw [← (shX a j).tsum_eq]
  refine tsum_congr fun X => ?_
  have p := hΦ.periods a j X H e1 e2
  rw [← show shX a j X = shiftCells a j X from rfl] at p
  have i := inside_sh h X
  rw [← show shX a j X = shiftCells a j X from rfl] at i
  rw [p]
  by_cases c : Q.inside X
  · rw [if_pos c, if_pos (i.2 c)]
  · rw [if_neg c, if_neg fun h' => c (i.1 h')]
theorem chron_sh (e : Site ≃ Site) (j : ℤ) (l : List Timed) : chron (l.map (R3.tmap e j)) = (chron l).map (R3.tmap e j) := by
  unfold chron
  rw [List.map_mergeSort (r := fun a b : Timed => decide (a.t ≤ b.t)) (s := fun a b : Timed => decide (a.t ≤ b.t)) (by intro a _ b _; simp [R3.tmap])]
theorem occ_sh (h : Tr a j Q Q') (w : Word) (l : List Timed) : occupation Q' (fun x => w ((R3.eAdd a).symm x)) (l.map (R3.tmap (R3.eAdd a) j)) = occupation Q w l := by
  unfold occupation
  rw [h.t0, h.t1, ← intervalIntegral.integral_comp_add_right]
  congr 1; funext t; unfold count
  rw [h.img, Finset.sum_map]
  have := fun x => R3.wordAt_map (R3.eAdd a) j ⟨w, l⟩ t x
  unfold R3.hmap at this; dsimp only at this
  rw [Finset.sum_congr rfl fun x _ => by rw [show (R3.eAdd a).toEmbedding x = R3.eAdd a x from rfl, this x]]
/-- the translated prescribed actions and words -/
def shR (a : Site) (j : ℤ) (lam : Record) : Record :=
  ⟨fun x => lam.wlo ((R3.eAdd a).symm x), fun x => lam.whi ((R3.eAdd a).symm x), lam.acts.map (Action.shiftBy a.1 a.2 j)⟩
theorem timed_sh (lam : Record) : (shR a j lam).timed = lam.timed.map (R3.tmap (R3.eAdd a) j) := by
  unfold Record.timed shR; rw [List.map_map, List.map_map]; exact List.map_congr_left fun b _ => rfl
theorem weight_sh {S : State} (hP : PotOk S.P S.Φ) (e1 : Even a.1) (e2 : Even a.2) (h : Tr a j Q Q') (lam : Record) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight S.P 0 z3 (PhiOn S.Φ Q' .open_) Q' (shR a j lam).wlo (shR a j lam).whi (shR a j lam).timed (fun i => ts i + j) (fun i => shE a (ev i)) =
      weight S.P 0 z3 (PhiOn S.Φ Q .open_) Q lam.wlo lam.whi lam.timed ts ev := by
  have el : allActs (shR a j lam).timed (fun i => ts i + j) (fun i => shE a (ev i)) = (allActs lam.timed ts ev).map (R3.tmap (R3.eAdd a) j) := by
    unfold allActs
    rw [← chron_sh, List.map_append, timed_sh, List.map_ofFn]
    congr 3; funext i; simp only [Function.comp, R3.tmap, units_sh, pin_sh]
  unfold weight; dsimp only
  rw [el]
  have er1 : run ((allActs lam.timed ts ev).map (R3.tmap (R3.eAdd a) j)) (shR a j lam).wlo = (run (allActs lam.timed ts ev) lam.wlo).map fun v x => v ((R3.eAdd a).symm x) := R3.run_map _ _ _ _
  have eo : occupation Q' (shR a j lam).wlo ((allActs lam.timed ts ev).map (R3.tmap (R3.eAdd a) j)) = occupation Q lam.wlo (allActs lam.timed ts ev) := occ_sh h _ _
  have ep : PhiOn S.Φ Q' .open_ ⟨(shR a j lam).wlo, (allActs lam.timed ts ev).map (R3.tmap (R3.eAdd a) j)⟩ = PhiOn S.Φ Q .open_ ⟨lam.wlo, allActs lam.timed ts ev⟩ := phi_sh hP e1 e2 h ⟨_, _⟩
  have c : ((∀ i, (shE a (ev i)).ok Q'.sites) ∧ ∃ v, run ((allActs lam.timed ts ev).map (R3.tmap (R3.eAdd a) j)) (shR a j lam).wlo = some v ∧ ∀ x ∈ Q'.sites, v x = (shR a j lam).whi x) ↔
      ((∀ i, (ev i).ok Q.sites) ∧ ∃ v, run (allActs lam.timed ts ev) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x) := by
    refine and_congr (forall_congr' fun i => ok_sh h _) ?_
    rw [er1]
    constructor
    · rintro ⟨v, h1, h2⟩
      obtain ⟨v', h3, rfl⟩ := Option.map_eq_some_iff.1 h1
      exact ⟨v', h3, fun x hx => by have := h2 _ ((h.mem x).2 hx); simpa [shR] using this⟩
    · rintro ⟨v, h1, h2⟩
      exact ⟨_, by rw [h1]; rfl, fun x hx => h2 _ ((h.mem _).1 (by rwa [Equiv.apply_symm_apply]))⟩
  rw [eo, ep]
  simp only [amp_sh, z3, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  by_cases d : (∀ i, (ev i).ok Q.sites) ∧ ∃ v, run (allActs lam.timed ts ev) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x
  · rw [if_pos d, if_pos (c.2 d)]
  · rw [if_neg d, if_neg fun h' => d (c.1 h')]
/-- **translation invariance of the open kernel** -/
theorem zfree_shift {S : State} (hP : PotOk S.P S.Φ) (e1 : Even a.1) (e2 : Even a.2) (h : Tr a j Q Q') (lam : Record) : Zfree S 0 .open_ Q' (shR a j lam) = Zfree S 0 .open_ Q lam := by
  unfold Zfree Zcirc kernel
  refine tsum_congr fun n => ?_
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin n)) (shEq a)).tsum_eq]
  refine tsum_congr fun ev => ?_
  have m1 : ∀ Q : Box, MeasurableSet (simplex Q n) := fun Q => Sx_meas Q.t0 Q.t1 n
  rw [← lintegral_indicator (m1 _), ← lintegral_indicator (m1 _), ← lintegral_add_right_eq_self _ (fun _ : Fin n => (j : ℝ))]
  refine lintegral_congr fun ts => ?_
  have hs : (ts + fun _ => (j : ℝ)) ∈ simplex Q' n ↔ ts ∈ simplex Q n := by
    unfold simplex; simp only [Set.mem_setOf_eq, Pi.add_apply, h.t0, h.t1, add_lt_add_iff_right]
    refine and_congr ⟨fun H i k hik => by have := H hik; simpa using this, fun H i k hik => by have := H hik; simpa using this⟩ Iff.rfl
  by_cases c : ts ∈ simplex Q n
  · rw [Set.indicator_of_mem c, Set.indicator_of_mem (hs.2 c)]; exact weight_sh hP e1 e2 h lam ts ev
  · rw [Set.indicator_of_notMem c, Set.indicator_of_notMem fun h' => c (hs.1 h')]
/-! ## the deleted terms -/
theorem phi_del {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (Q : Box) (h : History) : |PhiDel Φ Q h - PhiOpen Φ Q h| ≤ (bdC Q).card * P.ε₀ := by
  classical
  obtain ⟨β, b1, b2⟩ := hΦ.norm
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X h)
  obtain ⟨s1, s2⟩ := supp_sum b0 b2 (bdC Q)
  have so : Summable fun X => if Q.inside X then Φ X h else 0 := by have := sel_summable hΦ Q .open_ h; exact this
  have key : ∀ X, |(if Q.inside X then Φ X h else 0) - (if Q.inside X ∧ ∀ z ∈ X, ¬ Q.bsite z.1 then Φ X h else 0)| ≤ if ∃ z ∈ bdC Q, z ∈ X then β X else 0 := fun X => by
    have nn : 0 ≤ (if ∃ z ∈ bdC Q, z ∈ X then β X else 0) := by split_ifs; exacts [b0 X, le_rfl]
    by_cases h1 : Q.inside X
    · by_cases h2 : ∀ z ∈ X, ¬ Q.bsite z.1
      · rw [if_pos h1, if_pos ⟨h1, h2⟩, sub_self, abs_zero]; exact nn
      · rw [if_pos h1, if_neg fun h => h2 h.2, sub_zero]
        push_neg at h2; obtain ⟨z, hz, hb⟩ := h2
        refine (b1 X h).trans (le_of_eq (if_pos ⟨z, ?_, hz⟩).symm)
        obtain ⟨c1, c2, c3⟩ := ins_cm h1 hz
        refine Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨c1, hb⟩, Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 c3.le⟩⟩)
        have : ⌊Q.t0⌋ < z.2 + 1 := by rw [Int.floor_lt]; push_cast; exact c2
        omega
    · rw [if_neg h1, if_neg fun h => h1 h.1, sub_self, abs_zero]; exact nn
  have sd := Summable.of_nonneg_of_le (fun X => abs_nonneg _) key s1
  have sD : Summable fun X => if Q.inside X ∧ ∀ z ∈ X, ¬ Q.bsite z.1 then Φ X h else 0 := by
    have := so.sub sd.of_abs; simpa using this
  rw [abs_sub_comm]; unfold PhiDel PhiOpen
  rw [← so.tsum_sub sD]
  calc _ ≤ ∑' X, |(if Q.inside X then Φ X h else 0) - (if Q.inside X ∧ ∀ z ∈ X, ¬ Q.bsite z.1 then Φ X h else 0)| := by
        have := norm_tsum_le_tsum_norm (f := fun X => (if Q.inside X then Φ X h else 0) - (if Q.inside X ∧ ∀ z ∈ X, ¬ Q.bsite z.1 then Φ X h else 0)) (by simpa only [Real.norm_eq_abs] using sd)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ _ := (sd.tsum_le_tsum key s1).trans s2
/-- **restoring the deleted terms** -/
theorem zfree_del {S : State} (hP : PotOk S.P S.Φ) (Q : Box) (lam : Record) (N : Set ℝ) :
    er (Real.exp (-((bdC Q).card * S.P.ε₀))) * kernelNo S.P (PhiDel S.Φ Q) Q lam N ≤ Zfree S 0 .open_ Q lam := by
  unfold Zfree Zcirc kernel kernelNo
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_set Set.inter_subset_left).trans (lintegral_mono fun ts => ?_)
  unfold weight; dsimp only
  split_ifs with h
  swap; · rw [mul_zero]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have pr : 0 ≤ ∏ i, amplitude S.P 0 (ev i) := Finset.prod_nonneg fun i _ => by
    have := S.P.hτ
    cases ev i <;> simp [amplitude]; linarith
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) pr
  have := (abs_le.1 (phi_del hP Q ⟨lam.wlo, allActs lam.timed ts ev⟩)).2
  show _ ≤ _ + PhiOpen S.Φ Q ⟨lam.wlo, allActs lam.timed ts ev⟩
  linarith
end FH.KG
#print axioms FH.KG.zfree_congr
#print axioms FH.KG.zfree_shift
#print axioms FH.KG.zfree_del
