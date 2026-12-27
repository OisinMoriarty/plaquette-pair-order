/-
FH.DT_Box: the history of the cut box (l. 3297): its record is the cut record of D.10.1, its internal moves are the moves of the torus that do not cross the faces, in the coordinates of the box (`boxH`). `bx0`: it is a list `Bx` with
all times unmoved; `dt_of`, `bT_eq`: the histories of `ZperF` in the notation of FH.R4. No axioms, no `sorry`.
-/
import FH.DT_Occ
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.KQ
open Classical in
/-- **the history of the cut box at `y`**: the word on the section, the half-actions of the crossing moves, the other moves -/
def boxH (m : ℕ) (y : Site × ℝ) (h : THist) : History :=
  ⟨cutWord m y h, chron ((cutRec m y h).timed ++ ((h.2.filter fun e => decide (cutActs m y e = [])).map fun e => tmE (liftR m y.2 e.1, lfE m y.1 e.2)))⟩
theorem cube_sites {m : ℕ} (hd : b₀ ∣ m) (h0 : 0 < m) : (cubeBox (m / b₀)).sites = bxS m (0, 0) := by
  have h1 : 1 ≤ m / b₀ := (Nat.one_le_div_iff (by norm_num [b₀])).2 (Nat.le_of_dvd h0 hd)
  have h2 : b₀ * max (m / b₀) 1 = m := by rw [max_eq_left h1, Nat.mul_div_cancel' hd]
  unfold Box.sites cubeBox bxS; dsimp only; rw [h2]
theorem cube_len {m : ℕ} (hd : b₀ ∣ m) (h0 : 0 < m) : (cubeBox (m / b₀)).t0 = 0 ∧ (cubeBox (m / b₀)).t1 = m := by
  have h1 : 1 ≤ m / b₀ := (Nat.one_le_div_iff (by norm_num [b₀])).2 (Nat.le_of_dvd h0 hd)
  have h2 : b₀ * max (m / b₀) 1 = m := by rw [max_eq_left h1, Nat.mul_div_cancel' hd]
  refine ⟨rfl, ?_⟩
  unfold Box.t1 cubeBox; dsimp only; rw [zero_add]; exact_mod_cast h2
section
variable {m n : ℕ} {w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
theorem unitsT_eq {e : FreeEvent} (h : Mv m e) : unitsT m e = e.units.map fun u => ⟨FHG.redT m u.x, u.a, u.a'⟩ := by
  obtain ⟨x, o, a, b, a', b', rfl, h1, h2⟩ := h
  have : FHG.redT m x = x := bx_red h1
  simp only [unitsT, FreeEvent.units, List.map_cons, List.map_nil, this]; rfl
theorem timed_bT (hm : StrictMono ts) (h : ∀ i, Mv m (ev i)) : (tH w ts ev).timed m = bT m ts ev := by
  rw [timed_ofFn, ← chron_bT hm]; congr 1
  exact congrArg _ (funext fun i => by rw [unitsT_eq (h i), ← (h i).pin]; rfl)
/-- the periodic word -/
def wp (m : ℕ) (w : Word) : Word := fun x => w (FHG.redT m x)
theorem run_red (hm : 0 < m) (h : run (bT m ts ev) w = some w) (x : Site) : chain (TV (bT m ts ev) x) (wp m w x) = some (wp m w x) := by
  by_cases hx : FHG.redT m x = x
  · unfold wp; rw [hx]; exact (run_iff _ _ _).1 h x
  · rw [TV_off hx]; rfl
theorem dt_of (hm : 0 < m) (h1 : StrictMono ts) (h2 : ∀ i, 0 < ts i ∧ ts i < m) (h3 : ∀ i, Mv m (ev i)) (h : run (bT m ts ev) w = some w) : Dt m m (wp m w) ts ev :=
  ⟨h1, h2, fun i => (h3 i).okT, fun x => by unfold wp; rw [red_red], run_red hm h⟩
theorem word_wp (hm : 2 ≤ m) (h1 : StrictMono ts) (h : run (bT m ts ev) w = some w) (t : ℝ) {x : Site} (hx : FHG.redT m x = x) : wordAt w (bT m ts ev) t x = wordAt (wp m w) (bT m ts ev) t x := by
  have o : ∀ x, One (bT m ts ev) x := fun x a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact unit_one hm _ _ (fun u v h => h) x
  have s : ∀ x, Dst (bT m ts ev) x := fun x => List.pairwise_ofFn.2 fun i j h _ _ => (h1 h).ne
  have a := wordAt_site o s (fun x => by rw [chron_bT h1]; exact ⟨_, (run_iff _ _ _).1 h x⟩) t x
  have b := wordAt_site o s (w := wp m w) (fun x => by rw [chron_bT h1]; exact ⟨_, run_red (by omega) h x⟩) t x
  rw [show wp m w x = w x by unfold wp; rw [hx]] at b
  exact Option.some.inj (a.trans b.symm)
theorem cutWord_eq (hm : 2 ≤ m) (h1 : StrictMono ts) (h3 : ∀ i, Mv m (ev i)) (h : run (bT m ts ev) w = some w) {y : Site × ℝ} (y0 : 0 ≤ y.2) (y1 : y.2 < m) (x : Site) :
    cutWord m y (tH w ts ev) x = wordAt (wp m w) (bT m ts ev) y.2 (FHG.redT m x) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have : liftR m 0 y.2 = y.2 := by
    unfold liftR; rw [sub_zero, show ⌊y.2 / m⌋ = 0 from Int.floor_eq_zero_iff.2 ⟨div_nonneg y0 m0.le, (div_lt_one m0).2 y1⟩]; simp
  unfold cutWord THist.word; rw [this, timed_bT h1 h3]
  exact word_wp hm h1 h y.2 (red_red x)
theorem occ_wp (hm : 2 ≤ m) (hd : b₀ ∣ m) (h1 : StrictMono ts) (h3 : ∀ i, Mv m (ev i)) (h : run (bT m ts ev) w = some w) :
    occupation (cubeBox (m / b₀)) w ((tH w ts ev).timed m) = ∫ u in (0 : ℝ)..m, (count (bxS m (0, 0)) (wordAt (wp m w) (bT m ts ev) u) : ℝ) := by
  unfold occupation; rw [timed_bT h1 h3, cube_sites hd (by omega), (cube_len hd (by omega)).1, (cube_len hd (by omega)).2]
  congr 1; funext t; congr 1; unfold count
  exact Finset.sum_congr rfl fun x hx => by rw [word_wp hm h1 h t (bx_red hx)]
end
theorem Bx.perm {m n : ℕ} {ev : Fin n → FreeEvent} {R : Finset Site} {l l' : List Timed} {ψ : Fin n → Site → ℝ} (B : Bx m ev R l ψ) (h : l.Perm l') : Bx m ev R l' ψ :=
  ⟨fun x a ha => B.one x a (h.mem_iff.2 ha), fun x => h.pairwise (B.dst x) fun h u v => (h v u).symm, fun x q => by
    rw [← B.mem, mem_TV, mem_TV]; exact exists_congr fun a => by rw [h.mem_iff]⟩
theorem Bx.congr {m n : ℕ} {ev : Fin n → FreeEvent} {R : Finset Site} {l : List Timed} {ψ ψ' : Fin n → Site → ℝ} (B : Bx m ev R l ψ) (h : ∀ i x, ψ i x = ψ' i x) : Bx m ev R l ψ' := by
  rwa [show ψ' = ψ from funext fun i => funext fun x => (h i x).symm]
theorem pairs_perm {k : ℕ} {β : Type} (f g : Fin k → β) : (List.ofFn fun j => [f j, g j]).flatten.Perm (List.ofFn f ++ List.ofFn g) := by
  have key : ∀ l : List (Fin k), ((l.map fun j => [f j, g j]).flatten).Perm (l.map f ++ l.map g) := fun l => by
    induction l with
    | nil => exact List.Perm.refl _
    | cons a l ih =>
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
      exact List.Perm.cons _ ((ih.cons _).trans List.perm_middle.symm)
  have := key (List.finRange k)
  rwa [← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map] at this
/-- the two half-actions of a crossing move -/
theorem cutActs_mk {m : ℕ} {y : Site × ℝ} {t : ℝ} {e : FreeEvent} (he : Mv m e) (h : Crs m y.1 e) {s : ℝ} {κ : ℕ} : cutActs m y (t, e) = [(mkE m y s κ e).actHi (liftR m y.2 t), (mkE m y s κ e).actLo (liftR m y.2 t)] := by
  obtain ⟨x, o, a, b, a', b', rfl, -⟩ := he
  unfold Crs lf at h
  unfold cutActs; dsimp only
  rw [if_neg h]
  cases o <;> rfl
section
variable {m n k l : ℕ} (hm : 2 ≤ m) {y : Site × ℝ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {s : Fin k → ℝ} {e1 : Fin k → FreeEvent} {t : Fin l → ℝ} {e2 : Fin l → FreeEvent}
  {α β ω : Fin k → ℝ} (C : Cfg m y ts ev s e1 t e2 α β ω)
include C
theorem Cfg.unm : Cfg m y ts ev s e1 t e2 (fun j => rr m y.2 (s j)) (fun j => rr m y.2 (s j)) fun _ => 0 :=
  ⟨C.y0, C.y1, C.mono, C.rng, C.ne, C.mv, C.sm, C.tm, C.perm, C.c1, C.c2, fun _ => le_rfl, fun _ => by simp, fun _ => by simp, fun _ _ _ => by simp⟩
theorem Cfg.lR (i : Fin n) : liftR m y.2 (ts i) = rr m y.2 (ts i) := liftR_rr C.y0 C.y1 (C.rng i).1 (C.rng i).2 (C.ne i)
theorem Cfg.lRs (j : Fin k) : liftR m y.2 (s j) = rr m y.2 (s j) := by obtain ⟨i, h, -⟩ := C.sx j; rw [← h]; exact C.lR i
theorem Cfg.mvs (j : Fin k) : Mv m (e1 j) := by obtain ⟨i, -, h⟩ := C.sx j; rw [← h]; exact C.mv i
theorem Cfg.mvt (j : Fin l) : Mv m (e2 j) := by obtain ⟨i, -, h⟩ := C.tx j; rw [← h]; exact C.mv i
/-- the cut record and the data of the record, up to order -/
theorem Cfg.acts_perm (w wr : Word) (κ : Fin k → ℕ) : (cutRec m y (tH w ts ev)).acts.Perm ((mkR m y wr s e1 κ).data (fun j => rr m y.2 (s j)) fun j => rr m y.2 (s j)).acts := by
  unfold cutRec tH CellRec.data mkR; dsimp only
  have h1 : (((List.ofFn fun i => (ts i, ev i)).map (cutActs m y)).flatten).Perm (((lst s e1 ++ lst t e2).map (cutActs m y)).flatten) := (C.perm.symm.map _).flatten
  refine h1.trans ?_
  rw [List.map_append, List.flatten_append]
  have h2 : ((lst t e2).map (cutActs m y)).flatten = [] := by
    rw [List.flatten_eq_nil_iff]; intro L hL
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hL
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz
    exact not_not.1 fun h => C.c2 j (crs_iff.1 h)
  rw [h2, List.append_nil, List.map_ofFn]
  have h3 : (cutActs m y ∘ fun i => (s i, e1 i)) = fun j => [(mkE m y (s j) (κ j) (e1 j)).actHi (rr m y.2 (s j)), (mkE m y (s j) (κ j) (e1 j)).actLo (rr m y.2 (s j))] := funext fun j => by
    simp only [Function.comp]; rw [cutActs_mk (C.mvs j) (C.c1 j) (s := s j) (κ := κ j), C.lRs]
  rw [h3]
  exact pairs_perm (fun j => (mkE m y (s j) (κ j) (e1 j)).actHi (rr m y.2 (s j))) fun j => (mkE m y (s j) (κ j) (e1 j)).actLo (rr m y.2 (s j))
include hm in
open Classical in
/-- **the history of the box is a list `Bx` with unmoved times** -/
theorem Cfg.bx0 (w : Word) : Bx m ev (bxS m y.1) (boxH m y (tH w ts ev)).acts fun i _ => rr m y.2 (ts i) := by
  have B := C.unm.bx hm (List.Perm.refl _) (cutWord m y (tH w ts ev)) fun _ => 0
  have B' : Bx m ev (bxS m y.1) _ fun i _ => rr m y.2 (ts i) := B.congr fun i x => by
    rcases C.unm.psi_abs i x with h | ⟨j, h, h'⟩
    · exact h
    · exact sub_eq_zero.1 (abs_nonpos_iff.1 h')
  refine B'.perm (List.Perm.trans ?_ (chron_perm _).symm)
  unfold bxl
  refine List.Perm.append ((C.acts_perm w _ _).symm.map _) ?_
  have p1 := (C.perm.symm.filter fun e => decide (cutActs m y e = []))
  have f1 : (lst s e1).filter (fun e => decide (cutActs m y e = [])) = [] := List.filter_eq_nil_iff.2 fun z hz => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz
    simpa using crs_iff.2 (C.c1 j)
  have f2 : (lst t e2).filter (fun e => decide (cutActs m y e = [])) = lst t e2 := List.filter_eq_self.2 fun z hz => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz
    simpa using fun h => C.c2 j (crs_iff.1 h)
  rw [List.filter_append, f1, f2, List.nil_append] at p1
  have p2 := p1.symm.map fun e => (liftR m y.2 e.1, lfE m y.1 e.2)
  rw [show (lst t e2).map (fun e => (liftR m y.2 e.1, lfE m y.1 e.2)) = (lst t e2).map (lfY m y) from List.map_congr_left fun z hz => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz
    obtain ⟨i, h, -⟩ := C.tx j
    unfold lfY; dsimp only; rw [← h, C.lR i]] at p2
  exact (p2.map tmE).trans (List.Perm.of_eq (by rw [List.map_map]; rfl))
end
end FH.DT
#print axioms FH.DT.Cfg.bx0
