/-
FH.KQ_Shift: **translation invariance of the open kernel with a field** (even sites, integer times). Copied by script from the section "translations" of FH.KG_Shift (field `0`), with the field `b` and the current added.
`openSup_tr`: the supremum over the walls with half-actions within `str` of the faces is the same for a translated box. No axioms, no `sorry`.
-/
import FH.R3_PotOk
import FH.HX_WZR
import FH.K_D16
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace FH.KQ
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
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
open Classical in
theorem phi_sh {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (e1 : Even a.1) (e2 : Even a.2) (h : Tr a j Q Q') (H : History) : PhiOpen Φ Q' (H.shift a j) = PhiOpen Φ Q H := by
  unfold PhiOpen
  rw [← (shX a j).tsum_eq]
  refine tsum_congr fun X => ?_
  change @ite _ (Q'.inside (shiftCells a j X)) _ (Φ (shiftCells a j X) (H.shift a j)) 0 = _
  rw [hΦ.periods a j X H e1 e2]
  by_cases c : Q.inside X
  · rw [if_pos c, if_pos ((inside_sh h X).2 c)]
  · rw [if_neg c, if_neg fun h' => c ((inside_sh h X).1 h')]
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
theorem weight_sh {S : State} (b : Fin 3 → ℝ) (hP : PotOk S.P S.Φ) (e1 : Even a.1) (e2 : Even a.2) (h : Tr a j Q Q') (lam : Record) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight S.P 0 b (PhiOn S.Φ Q' .open_) Q' (shR a j lam).wlo (shR a j lam).whi (shR a j lam).timed (fun i => ts i + j) (fun i => shE a (ev i)) =
      weight S.P 0 b (PhiOn S.Φ Q .open_) Q lam.wlo lam.whi lam.timed ts ev := by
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
  have ec : ∀ o, current S.P Q' (fun i => shE a (ev i)) o = current S.P Q ev o := fun o => by
    have hv : Q'.vol = Q.vol := by unfold Box.vol; rw [h.L1, h.L2, h.len]
    unfold current; dsimp only; rw [hv]
    have h1 : ∀ hor : Bool, ∀ i, (match shE a (ev i) with | .move _ k p _ p' _ => if k = hor then ((p.n - p'.n : ℤ) : ℝ) else 0 | .pin .. => 0) =
        match ev i with | .move _ k p _ p' _ => if k = hor then ((p.n - p'.n : ℤ) : ℝ) else 0 | .pin .. => 0 := fun hor i => by cases ev i <;> rfl
    exact congrArg₂ (fun x y : ℝ => ![x, y, o - S.P.ν * Q.vol]) (Finset.sum_congr rfl fun i _ => h1 true i) (Finset.sum_congr rfl fun i _ => h1 false i)
  rw [eo, ep]
  simp only [amp_sh, ec]
  by_cases d : (∀ i, (ev i).ok Q.sites) ∧ ∃ v, run (allActs lam.timed ts ev) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x
  · rw [if_pos d, if_pos (c.2 d)]
  · rw [if_neg d, if_neg fun h' => d (c.1 h')]
/-- **translation invariance of the open kernel** -/
theorem zfree_shift {S : State} (b : Fin 3 → ℝ) (hP : PotOk S.P S.Φ) (e1 : Even a.1) (e2 : Even a.2) (h : Tr a j Q Q') (lam : Record) : Zfree S b .open_ Q' (shR a j lam) = Zfree S b .open_ Q lam := by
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
  · rw [Set.indicator_of_mem c, Set.indicator_of_mem (hs.2 c)]; exact weight_sh b hP e1 e2 h lam ts ev
  · rw [Set.indicator_of_notMem c, Set.indicator_of_notMem fun h' => c (hs.1 h')]

theorem openSup_tr {S : State} (hP : PotOk S.P S.Φ) (e1 : Even a.1) (e2 : Even a.2) (h : Tr a j Q Q') (str : ℝ) (b : V3_D) {x : EReal} (H : openSup S str Q' b ≤ x) : openSup S str Q b ≤ x := by
  unfold openSup at *
  refine iSup₂_le fun lam hl => ?_
  rw [← zfree_shift b hP e1 e2 h lam]
  refine (le_iSup₂ (f := fun lam (_ : Unrestricted str Q' lam) => logZ (Zfree S b .open_ Q' lam)) (shR a j lam) ?_).trans H
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2, h3, f, h4⟩ := hl y hy
  refine ⟨(h.mem y.u.x).2 h1, by rw [h.t0]; exact add_lt_add_right h2 _, by rw [h.t1]; exact add_lt_add_right h3 _, f, le_trans (le_of_eq ?_) h4⟩
  show faceDepth Q' f (R3.eAdd a y.u.x) (y.t + j) = _
  cases f <;> simp only [faceDepth, R3.eAdd, Equiv.coe_fn_mk, h.x1, h.x2, h.L1, h.L2, h.t0, h.t1] <;> push_cast <;> ring
end FH.KQ
#print axioms FH.KQ.zfree_shift
#print axioms FH.KQ.openSup_tr
