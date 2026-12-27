/-
FH.PB_Pref: **the prefix as the output of the stages of Part C on the repaired path model `pmB`, and "the prefix is the output of Part C" with the sum over the fibre** (`OutC2`, `OutP2`, `PrefOut2`). Every object is definite: path model, starting family, charts of the
supports, admission. It replaces `FH.W.OutC`, `FH.P.OutP`, `FH.U.R3.PrefOut` and the named statements of FH.PA_Pref.
PROVED: `prefB_reads` (a function reads its support), `prefB_zero`, `prefB_nopin`, `prefB_periods`; `prefB_out` (`PrefOut2` for `prefB` from the named inputs); `c10_two` (`PrefOut2` gives C.10 for the prefix, from `C_10K`; the sum over the fibre costs the factor `(torus)^12`, paid
by `C_P ≥ 200`), `c10B`; `out2_zero` (the zero prefix satisfies `PrefOut2` only if all functions of the stages vanish).
NAMED: `CstB` (constants of C.4), `InpB` (class `Mod2` of the model, Input C.0, exact trace), `CanB` (C.11(d)), `LCbr` ((LC) of Part G gives (LC) of the path model, for marks of primitives). No axioms, no `sorry`.
WARNING (26 Dec): `C_10K` is refuted in FH/S3_C10.lean, so `c10_two` and `c10B` are EMPTY until `Geo` is corrected. `prefB_out` (`PrefOut2`) does not use `C_10K`.
-/
import FH.PB_Out
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PB
open FH.C FH.HI FH.PA
open FHG hiding Fld C17
open FH (AgreeOn)

section pref
variable (D : Local) (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ)
/-- `(Φ^{[k]}, 𝓕_k)` on the torus `d × d × J` -/
def stB (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (g : ℝ) (k : ℕ) : Pot (pmB d (Pm' D F q μ m) hor J) × Fam (pmB d (Pm' D F q μ m) hor J) g :=
  stage (cq cst F q) q.R₀ (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g) k
open Classical in
/-- the markers in `X` -/
def mrX (d J : ℕ) [NeZero d] [NeZero J] (X : Finset Cell) (mk : FHG.Marks) : Finset (MkB d J) :=
  ((mk.filter fun p => decide ((p.1, ⌊p.2⌋) ∈ X)).map fun p => MkB.ed (cellR (tp d p.1, p.2)) (0, tp d p.1, 0) false).toFinset
/-- shifted markers -/
def mkS (a : Site) (j : ℤ) (mk : FHG.Marks) : FHG.Marks := mk.map fun p => ((p.1.1 + a.1, p.1.2 + a.2), p.2 + (j : ℝ))
open Classical in
/-- the sum over the fibre `{S : hull S = T}` at a torus history with the property `Pr` -/
def valB (d J : ℕ) [NeZero d] [NeZero J] (k : ℕ) (hor : Bool) (g : ℝ) (Y : FH.C.Fld) (T : Finset (Pl d × Fin J)) (Pr : HB d J → Prop) (M : Finset (MkB d J)) : ℝ :=
  if w : ∃ ω : HB d J, Pr ω then ∑' a : (stB D b cst F q μ m d J hor g k).1.ι, if hul (d := d) (J := J) ((stB D b cst F q μ m d J hor g k).1.sup a) = T then
    ((stB D b cst F q μ m d J hor g k).1.val a w.choose M Y).re else 0 else 0
open Classical in
/-- **`Φ^{[k],y,g}_X` computed on the torus `d × d × J`**: the sum over the fibre `{S : hull S = X}` of the functions of `Φ^{[k]}` with refined support `S`, at a torus history that shows `h` in `X` -/
def prefTB (d J : ℕ) [NeZero d] [NeZero J] (k : ℕ) (y : FHG.Fld) (g : ℝ) : MPot := fun X h mk =>
  if g = 0 ∧ pinIn X h then 0 else if fits d J X then
    valB D b cst F q μ m d J k y.hor g (FH.W.cx y) (img d J X) (Shw (FH.shiftCells (sA d X) (sT J X) X) (h.shift (sA d X) (sT J X))) (mrX d J (FH.shiftCells (sA d X) (sT J X) X) (mkS (sA d X) (sT J X) mk))
  else 0
end pref
/-- **the prefix** -/
def prefB (D : Local) (b : SBas D) (cst : CstF) : Fix3 → Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → MPot := fun F q μ m k y g => prefTB D b cst F q μ m (sid (Rj F q k)) (sid (Rj F q k)) k y g

section facts
variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ}
theorem prefB_zero (y g X h mk) : prefB D b cst F q μ m 0 y g X h mk = 0 := by
  unfold prefB prefTB valB
  split_ifs
  · rfl
  · haveI : IsEmpty (stB D b cst F q μ m (sid (Rj F q 0)) (sid (Rj F q 0)) y.hor g 0).1.ι := inferInstanceAs (IsEmpty Empty)
    exact tsum_empty
  · rfl
  · rfl
theorem prefB_nopin (k y X h mk) (hp : pinIn X h) : prefB D b cst F q μ m k y 0 X h mk = 0 := by
  unfold prefB prefTB; rw [if_pos ⟨rfl, hp⟩]
lemma pin_agr {X : Finset Cell} {h h' : FH.History} (H : AgreeOn X h h') : pinIn X h ↔ pinIn X h' := by
  have key : ∀ {h h'}, AgreeOn X h h' → pinIn X h → pinIn X h' := by
    rintro h h' H ⟨a, ha, hp, u, hu, z, hz, e, c⟩
    have fl : ⌊a.t⌋ = z.2 := Int.floor_eq_iff.2 ⟨c.1, c.2⟩
    have hX : (u.x, ⌊a.t⌋) ∈ X := by rw [fl, ← e]; exact hz
    obtain ⟨b', c1, c2, c3, c4⟩ := agr_mem H ha hu hX
    exact ⟨b', c1, c3.trans hp, u, c4, z, hz, e, by rw [c2]; exact c⟩
  exact ⟨key H, key (agr_symm H)⟩
lemma mem_shift {a : Site} {j : ℤ} {X : Finset Cell} {x : Site} {i : ℤ} : ((x.1 + a.1, x.2 + a.2), i + j) ∈ FH.shiftCells a j X ↔ (x, i) ∈ X := by
  unfold FH.shiftCells; rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, e⟩
    simp only [Prod.mk.injEq, add_left_inj] at e
    have : z = (x, i) := Prod.ext (Prod.ext e.1.1 e.1.2) e.2
    rwa [← this]
  · intro h; exact ⟨_, h, rfl⟩
lemma mrX_shift {d J : ℕ} [NeZero d] [NeZero J] {X : Finset Cell} {mk mk' : FHG.Marks} (H : mk.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) = mk'.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X))) (a : Site) (j : ℤ) :
    mrX d J (FH.shiftCells a j X) (mkS a j mk) = mrX d J (FH.shiftCells a j X) (mkS a j mk') := by
  have e : ∀ mk : FHG.Marks, (mkS a j mk).filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ FH.shiftCells a j X)) = mkS a j (mk.filter fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) := fun mk => by
    unfold mkS; rw [List.filter_map]; congr 1; refine List.filter_congr fun p _ => ?_
    simp only [Function.comp, decide_eq_decide, Int.floor_add_intCast]; exact mem_shift
  unfold mrX; rw [e, e, H]
/-- **a function of the prefix reads its support** (clause `reads` of `Shape`), at every rate, stage and field -/
theorem prefB_reads (k y g X h h' mk mk') (H : AgreeOn X h h') (Hm : mk.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) = mk'.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X))) :
    prefB D b cst F q μ m k y g X h mk = prefB D b cst F q μ m k y g X h' mk' := by
  classical
  unfold prefB prefTB
  rw [shw_eq (agr_shift H _ _), mrX_shift Hm]
  exact if_congr (and_congr Iff.rfl (pin_agr H)) rfl rfl
open Classical in
/-- **even translations** (clause `periods` of `Shape`) -/
theorem prefB_periods (k y g) (a : Site) (j : ℤ) (X h mk) (h1 : Even a.1) (h2 : Even a.2) :
    prefB D b cst F q μ m k y g (FH.shiftCells a j X) (h.shift a j) (mkS a j mk) = prefB D b cst F q μ m k y g X h mk := by
  unfold prefB prefTB
  set n := sid (Rj F q k)
  have p : pinIn (FH.shiftCells a j X) (h.shift a j) ↔ pinIn X h := by
    unfold pinIn FH.History.shift FH.shiftCells
    simp only [List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hp, u, hu, _, ⟨z, hz, rfl⟩, e, c⟩
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      refine ⟨t, ht, hp, u', hu', z, hz, ?_, ?_⟩
      · simp only [FH.Unit1.shift, Prod.mk.injEq] at e; exact Prod.ext (by linarith [e.1]) (by linarith [e.2])
      · simp only [FH.cellTime, Set.mem_Ico] at c ⊢; push_cast at c; constructor <;> linarith [c.1, c.2]
    · rintro ⟨t, ht, hp, u, hu, z, hz, e, c⟩
      refine ⟨_, ⟨t, ht, rfl⟩, hp, _, List.mem_map_of_mem hu, _, ⟨z, hz, rfl⟩, by rw [e]; rfl, ?_⟩
      simp only [FH.cellTime, Set.mem_Ico] at c ⊢; push_cast; constructor <;> linarith [c.1, c.2]
  by_cases hX : X.Nonempty
  · have s1 := sA_shift (d := n) h1 h2 j hX
    have s2 := sT_shift (J := n) a j hX
    have f : fits n n (FH.shiftCells a j X) ↔ fits n n X := by
      unfold fits; rw [s1, s2, sc_comp]; simp only [hX, hX.image, FH.shiftCells]
    have i : img n n (FH.shiftCells a j X) = img n n X := by unfold img; rw [s1, s2, sc_comp]
    have mm : mkS (sA n (FH.shiftCells a j X)) (sT n (FH.shiftCells a j X)) (mkS a j mk) = mkS (sA n X) (sT n X) mk := by
      unfold mkS; rw [List.map_map, s1, s2]; refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp, Prod.mk.injEq]; push_cast; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
    have hh : (h.shift a j).shift (sA n (FH.shiftCells a j X)) (sT n (FH.shiftCells a j X)) = h.shift (sA n X) (sT n X) := by rw [s1, s2, hs_comp]
    have cc : FH.shiftCells (sA n (FH.shiftCells a j X)) (sT n (FH.shiftCells a j X)) (FH.shiftCells a j X) = FH.shiftCells (sA n X) (sT n X) X := by rw [s1, s2, sc_comp]
    rw [i, mm, hh, cc]
    exact if_congr (and_congr Iff.rfl p) rfl (if_congr f rfl rfl)
  · have n1 : ¬ fits n n X := fun h => hX h.1
    have n2 : ¬ fits n n (FH.shiftCells a j X) := fun h => hX (Finset.image_nonempty.1 h.1)
    rw [if_neg n1, if_neg n2]; exact if_congr (and_congr Iff.rfl p) rfl rfl
end facts

/-! ## counting the supports with a given image -/
section count
variable {d J : ℕ} [NeZero d] [NeZero J]
lemma tp_inj {x y : Site} (hx : inW d x) (hy : inW d y) (h : tp d x = tp d y) : x = y := by
  have h1 := congrArg (fun p : Pl d => (p.1 : ℕ)) h
  have h2 := congrArg (fun p : Pl d => (p.2 : ℕ)) h
  obtain ⟨a1, a2, a3, a4⟩ := hx; obtain ⟨b1, b2, b3, b4⟩ := hy
  simp only [tp] at h1 h2
  rw [Int.emod_eq_of_lt a1 a2, Int.emod_eq_of_lt b1 b2] at h1
  rw [Int.emod_eq_of_lt a3 a4, Int.emod_eq_of_lt b3 b4] at h2
  exact Prod.ext (by omega) (by omega)
lemma tj_inj {i j : ℤ} (hi : 0 ≤ i ∧ i < J) (hj : 0 ≤ j ∧ j < J) (h : tj J i = tj J j) : i = j := by
  have h1 := congrArg (fun p : Fin J => (p : ℕ)) h
  simp only [tj] at h1
  rw [Int.emod_eq_of_lt hi.1 hi.2, Int.emod_eq_of_lt hj.1 hj.2] at h1
  omega
def prj (z : Cell) : Pl d × Fin J := (tp d z.1, tj J z.2)
lemma img_sub {X X' : Finset Cell} (h : fits d J X) (h' : fits d J X') (e : img d J X = img d J X') : FH.shiftCells (sA d X) (sT J X) X ⊆ FH.shiftCells (sA d X') (sT J X') X' := by
  intro z hz
  have : prj z ∈ img d J X := Finset.mem_image_of_mem prj hz
  rw [e] at this
  obtain ⟨z', hz', e'⟩ := Finset.mem_image.1 this
  obtain ⟨a1, a2⟩ := h.2 z hz; obtain ⟨b1, b2⟩ := h'.2 z' hz'
  have e1 : z' = z := Prod.ext (tp_inj b1 a1 (congrArg Prod.fst e')) (tj_inj b2 a2 (congrArg Prod.snd e'))
  rwa [← e1]
/-- at most `d²J` supports through a given cell have a given image -/
lemma fib_card (S : Finset (Finset Cell)) (z : Cell) (hz : ∀ X ∈ S, z ∈ X) (T : Finset (Pl d × Fin J)) : open Classical in (S.filter fun X => fits d J X ∧ T = img d J X).card ≤ d * d * J := by
  classical
  have : (S.filter fun X => fits d J X ∧ T = img d J X).card ≤ (Finset.univ : Finset (Pl d × Fin J)).card := by
    refine Finset.card_le_card_of_injOn (fun X => prj ((z.1.1 + (sA d X).1, z.1.2 + (sA d X).2), z.2 + sT J X)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun X hX X' hX' h => ?_
    obtain ⟨h1, f1, t1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hX)
    obtain ⟨h2, f2, t2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hX')
    have m1 := f1.2 _ (Finset.mem_image_of_mem _ (hz X h1))
    have m2 := f2.2 _ (Finset.mem_image_of_mem _ (hz X' h2))
    have e1 := tp_inj m1.1 m2.1 (congrArg Prod.fst h)
    have e2 := tj_inj m1.2 m2.2 (congrArg Prod.snd h)
    simp only [Prod.mk.injEq, add_right_inj] at e1 e2
    have ea : sA d X = sA d X' := Prod.ext e1.1 e1.2
    have es : FH.shiftCells (sA d X) (sT J X) X = FH.shiftCells (sA d X') (sT J X') X' := Finset.Subset.antisymm (img_sub f1 f2 (t1.symm.trans t2)) (img_sub f2 f1 (t2.symm.trans t1))
    rw [← ea, ← e2] at es
    ext w
    rw [← mem_shift (a := sA d X) (j := sT J X), es, mem_shift]
  refine this.trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_fin]
lemma diam_fits {X : Finset Cell} (h : fits d J X) : (FH.cdiam X : ℝ) ≤ max d J := by
  have : FH.cdiam X ≤ max d J := by
    unfold FH.cdiam
    refine Finset.sup_le fun z hz => Finset.sup_le fun z' hz' => ?_
    obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ := h.2 _ (Finset.mem_image_of_mem _ hz)
    obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6⟩ := h.2 _ (Finset.mem_image_of_mem _ hz')
    simp only [] at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    unfold FH.cdist
    refine max_le (max_le ?_ ?_) ?_
    · exact le_trans (by omega) (le_max_left d J)
    · exact le_trans (by omega) (le_max_left d J)
    · exact le_trans (by omega) (le_max_right d J)
  exact_mod_cast this
lemma hul_ne {S : Finset (RC d J)} (h : (hul S).Nonempty) : S.Nonempty := by
  classical
  obtain ⟨z, hz⟩ := h
  rcases (Finset.mem_filter.1 hz).2 with h | ⟨k, h | ⟨z', -, h⟩⟩ <;> exact ⟨_, h⟩
end count

/-! ## the difference of two stages -/
section diff
variable (D : Local) (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (g : ℝ) (i : ℕ)
/-- the new functions of stage `i` -/
abbrev VB : Pot (pmB d (Pm' D F q μ m) hor J) := Vpot (stB D b cst F q μ m d J hor g i).1 (stB D b cst F q μ m d J hor g i).2 ((cq cst F q).Rj q.R₀ i) (2 ^ i) i
def NB (a : (VB D b cst F q μ m d J hor g i).ι) : ℝ≥0∞ := supN ((cq cst F q).del q.R₀ (i + 1)) ((VB D b cst F q μ m d J hor g i).val a)
open Classical in
def AB (T : Finset (Pl d × Fin J)) : ℝ≥0∞ := ∑' a, if hul (d := d) (J := J) ((VB D b cst F q μ m d J hor g i).sup a) = T then NB D b cst F q μ m d J hor g i a else 0
variable {D b cst F q μ m d J hor g i}
local notation "𝐜" => cq cst F q
local notation "KK" => Cst.C4 𝐜 * Cst.Rj 𝐜 q.R₀ i ^ 9 * Real.exp (-(Cst.lam 𝐜 q.R₀ i * 2 ^ i))
lemma all_le (p1 : FH.BR.Pre agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) : open Classical in
    ∑' a, (if ((VB D b cst F q μ m d J hor g i).sup a).Nonempty then NB D b cst F q μ m d J hor g i a else 0) ≤ ((4 * (d * d * J) : ℕ) : ℝ≥0∞) * er KK := by
  classical
  refine (all_sum (P := pmB d (Pm' D F q μ m) hor J) (fun a => (VB D b cst F q μ m d J hor g i).sup a) _).trans ((Finset.sum_le_sum fun z _ => new_sum p1 z).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]; congr 2
  show Fintype.card ((Pl d × Fin J) × Option (Fin 3)) = _
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; ring
lemma AB_fin (p1 : FH.BR.Pre agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) {T : Finset (Pl d × Fin J)} (hT : T.Nonempty) : AB D b cst F q μ m d J hor g i T ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) (le_trans (ENNReal.tsum_le_tsum fun a => ?_) (all_le p1))
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hul_ne (h1 ▸ hT)) h2
  · exact zero_le _
  · exact zero_le _
/-- **one step of the prefix at a given image** -/
theorem valB_diff (hc : 𝐜.Ok) (hR : 1 ≤ q.R₀) (p0 : FH.BR.Pre agB 𝐜 q.R₀ i (stB D b cst F q μ m d J hor g i).1 (stB D b cst F q μ m d J hor g i).2)
    (p1 : FH.BR.Pre agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) {Y : FH.C.Fld} (hy : ‖Y‖ ≤ 𝐜.del q.R₀ (i + 1))
    {T : Finset (Pl d × Fin J)} (hT : T.Nonempty) (Pr : HB d J → Prop) (M : Finset (MkB d J)) :
    |valB D b cst F q μ m d J (i + 1) hor g Y T Pr M - valB D b cst F q μ m d J i hor g Y T Pr M| ≤ (AB D b cst F q μ m d J hor g i T).toReal := by
  classical
  unfold valB
  by_cases w : ∃ ω : HB d J, Pr ω
  swap
  · rw [dif_neg w, dif_neg w, sub_self, abs_zero]; exact ENNReal.toReal_nonneg
  rw [dif_pos w, dif_pos w]
  set ω := w.choose
  set U := (stB D b cst F q μ m d J hor g i).1
  set V := VB D b cst F q μ m d J hor g i
  let f : (U.add V).ι → ℝ := fun a => if hul (d := d) (J := J) ((U.add V).sup a) = T then ((U.add V).val a ω M Y).re else 0
  have oldfin : ∑' a : U.ι, (if (U.sup a).Nonempty then supN (𝐜.del q.R₀ (i + 1)) (U.val a) else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun z _ => old_sum hc hR p0 z) (all_sum (P := pmB d (Pm' D F q μ m) hor J) (fun a => U.sup a) _)
  have d1 := FH.W.summable_of_dom (f := fun a : U.ι => if hul (d := d) (J := J) (U.sup a) = T then (U.val a ω M Y).re else 0)
    (N := fun a => if (U.sup a).Nonempty then supN (𝐜.del q.R₀ (i + 1)) (U.val a) else 0) (fun a => by
      dsimp only
      by_cases h : hul (d := d) (J := J) (U.sup a) = T
      · rw [if_pos h, if_pos (hul_ne (h ▸ hT))]; exact FH.W.re_le_supN (P := pmB d (Pm' D F q μ m) hor J) hy ω M
      · rw [if_neg h, abs_zero, show er 0 = 0 from ENNReal.ofReal_zero]; exact zero_le _) oldfin
  have d2 := FH.W.summable_of_dom (f := fun a : V.ι => if hul (d := d) (J := J) (V.sup a) = T then (V.val a ω M Y).re else 0)
    (N := fun a => if hul (d := d) (J := J) (V.sup a) = T then NB D b cst F q μ m d J hor g i a else 0) (fun a => by
      dsimp only
      by_cases h : hul (d := d) (J := J) (V.sup a) = T
      · rw [if_pos h, if_pos h]; exact FH.W.re_le_supN (P := pmB d (Pm' D F q μ m) hor J) hy ω M
      · rw [if_neg h, if_neg h, abs_zero, show er 0 = 0 from ENNReal.ofReal_zero]) (AB_fin p1 hT)
  have split : ∑' a, f a = ∑' a : U.ι, f (Sum.inl a) + ∑' a : V.ι, f (Sum.inr a) := Summable.tsum_sum (f := f) d1.1 d2.1
  show |∑' a, f a - _| ≤ _
  rw [split]
  have e : ∀ a b : ℝ, a + b - a = b := fun a b => by ring
  show |∑' a : U.ι, (if hul (d := d) (J := J) (U.sup a) = T then (U.val a ω M Y).re else 0) + ∑' a : V.ι, (if hul (d := d) (J := J) (V.sup a) = T then (V.val a ω M Y).re else 0) - _| ≤ _
  rw [e]
  exact d2.2
/-- **the sum over the supports through a cell** -/
theorem fib_sum (p1 : FH.BR.Pre agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) (hK : 0 ≤ KK) {n : ℕ} (hd : d ≤ n) (hJ : J ≤ n) (z : Cell)
    (S : Finset (Finset Cell)) (hS : ∀ X ∈ S, z ∈ X) : open Classical in
    ∑ X ∈ S, (1 + (FH.cdiam X : ℝ)) ^ 6 * (if fits d J X then (AB D b cst F q μ m d J hor g i (img d J X)).toReal else 0) ≤ 4 * (1 + (n : ℝ)) ^ 12 * KK := by
  classical
  set V := VB D b cst F q μ m d J hor g i
  set N := NB D b cst F q μ m d J hor g i
  have inn : ∀ {X}, fits d J X → (img d J X).Nonempty := fun h => (h.1.image _).image _
  have key : ∑ X ∈ S, er ((1 + (FH.cdiam X : ℝ)) ^ 6) * (if fits d J X then AB D b cst F q μ m d J hor g i (img d J X) else 0) ≤ er ((1 + (n:ℝ)) ^ 6) * (((d * d * J : ℕ) : ℝ≥0∞) * (((4 * (d * d * J) : ℕ) : ℝ≥0∞) * er KK)) := by
    calc _ ≤ ∑ X ∈ S, er ((1 + (n:ℝ)) ^ 6) * ∑' a, (if fits d J X ∧ hul (d := d) (J := J) (V.sup a) = img d J X then N a else 0) := by
          refine Finset.sum_le_sum fun X hX => ?_
          by_cases h : fits d J X
          · simp only [h, true_and]
            refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 6)) _
            have := diam_fits h
            have m1 : ((max d J : ℕ) : ℝ) ≤ n := by exact_mod_cast max_le hd hJ
            linarith
          · simp only [if_neg h, mul_zero]; exact zero_le _
      _ = er ((1 + (n:ℝ)) ^ 6) * ∑' a, ∑ X ∈ S, (if fits d J X ∧ hul (d := d) (J := J) (V.sup a) = img d J X then N a else 0) := by
          rw [← Finset.mul_sum, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      _ ≤ er ((1 + (n:ℝ)) ^ 6) * ∑' a, ((d * d * J : ℕ) : ℝ≥0∞) * (if (V.sup a).Nonempty then N a else 0) := by
          refine mul_le_mul_left' (ENNReal.tsum_le_tsum fun a => ?_) _
          rw [← Finset.sum_filter]
          by_cases ne : (V.sup a).Nonempty
          · rw [Finset.sum_const, nsmul_eq_mul, if_pos ne]
            exact mul_le_mul_right' (by exact_mod_cast fib_card S z hS _) _
          · rw [Finset.filter_eq_empty_iff.2 fun X hX (h : fits d J X ∧ hul (d := d) (J := J) (V.sup a) = img d J X) => ne (hul_ne (h.2 ▸ inn h.1)), Finset.sum_empty]; exact zero_le _
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_left' (mul_le_mul_left' (all_le p1) _) _
  have fin : ∀ X, (if fits d J X then AB D b cst F q μ m d J hor g i (img d J X) else 0) ≠ ⊤ := fun X => by
    split_ifs with h
    · exact AB_fin p1 (inn h)
    · exact ENNReal.zero_ne_top
  have re := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top))) key
  rw [ENNReal.toReal_sum (fun X _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin X)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hK, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at re
  refine (le_of_eq (Finset.sum_congr rfl fun X _ => ?_)).trans (re.trans ?_)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; congr 1; split_ifs <;> simp
  · have v : ((d * d * J : ℕ) : ℝ) ≤ (1 + (n:ℝ)) ^ 3 := by
      push_cast
      have h1 : (d:ℝ) ≤ 1 + n := by have : (d:ℝ) ≤ n := by exact_mod_cast hd
                                    linarith
      have h2 : (J:ℝ) ≤ 1 + n := by have : (J:ℝ) ≤ n := by exact_mod_cast hJ
                                    linarith
      calc (d:ℝ) * d * J ≤ (1 + n) * (1 + n) * (1 + n) := by gcongr
        _ = _ := by ring
    calc (1 + (n:ℝ)) ^ 6 * (((d * d * J : ℕ) : ℝ) * (((4 * (d * d * J) : ℕ) : ℝ) * KK)) = 4 * (1 + (n:ℝ)) ^ 6 * (((d * d * J : ℕ) : ℝ) * ((d * d * J : ℕ) : ℝ)) * KK := by push_cast; ring
      _ ≤ 4 * (1 + (n:ℝ)) ^ 6 * ((1 + (n:ℝ)) ^ 3 * (1 + (n:ℝ)) ^ 3) * KK := by gcongr
      _ = _ := by ring
end diff

/-! ## "the prefix is the output of Part C" -/
section out
/-- **mark lists of primitives**: `G` is the union of the marks of primitives of `F₀` with disjoint footprints in `X`, at data where the coefficients do not vanish -/
def Spn {M : PM} {g : ℝ} (F₀ : Fam M g) (X : Finset M.Cell) (G : ML M) : Prop := open Classical in
  ∃ (I : Finset (Σ a : F₀.ι, (F₀.lab a).Θ₀)), (∀ p ∈ I, (F₀.lab p.1).S ⊆ X ∧ ∃ ω G' s y, (F₀.lab p.1).f ω G' p.2 s y ≠ 0) ∧
    (∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → Disjoint (F₀.lab p.1).S (F₀.lab p'.1).S) ∧ G = I.biUnion fun p => (F₀.lab p.1).marks p.2
theorem spn_ok {M : PM} {g : ℝ} (F₀ : Fam M g) (hne : ∀ a, (F₀.lab a).S.Nonempty) : OkC (Spn F₀) where
  empty := by classical exact ⟨∅, by simp, by simp, by simp⟩
  mono X X' G h := by rintro ⟨I, h1, h2, h3⟩; exact ⟨I, fun p hp => ⟨(h1 p hp).1.trans h, (h1 p hp).2⟩, h2, h3⟩
  union X X' G G' hd := by
    classical
    rintro ⟨I, h1, h2, rfl⟩ ⟨I', h1', h2', rfl⟩
    refine ⟨I ∪ I', fun p hp => ?_, fun p hp p' hp' hne' => ?_, ?_⟩
    · rcases Finset.mem_union.1 hp with h | h
      · exact ⟨(h1 p h).1.trans Finset.subset_union_left, (h1 p h).2⟩
      · exact ⟨(h1' p h).1.trans Finset.subset_union_right, (h1' p h).2⟩
    · rcases Finset.mem_union.1 hp with h | h <;> rcases Finset.mem_union.1 hp' with h' | h'
      · exact h2 p h p' h' hne'
      · exact Finset.disjoint_of_subset_left (h1 p h).1 (Finset.disjoint_of_subset_right (h1' p' h').1 hd)
      · exact Finset.disjoint_of_subset_left (h1' p h).1 (Finset.disjoint_of_subset_right (h1 p' h').1 hd.symm)
      · exact h2' p h p' h' hne'
    · ext z; simp only [Finset.mem_union, Finset.mem_biUnion]; constructor
      · rintro (⟨p, h, h'⟩ | ⟨p, h, h'⟩) <;> [exact ⟨p, Or.inl h, h'⟩; exact ⟨p, Or.inr h, h'⟩]
      · rintro ⟨p, h | h, h'⟩ <;> [exact Or.inl ⟨p, h, h'⟩; exact Or.inr ⟨p, h, h'⟩]
theorem spn_lok {M : PM} {g : ℝ} (F₀ : Fam M g) (a) : Lok (Spn F₀) (F₀.lab a) := by
  classical
  intro ω G θ s y h
  exact ⟨{⟨a, θ⟩}, fun p hp => by rw [Finset.mem_singleton] at hp; subst hp; exact ⟨Finset.Subset.refl _, ω, G, s, y, h⟩,
    fun p hp p' hp' hne => by rw [Finset.mem_singleton] at hp hp'; exact absurd (hp.trans hp'.symm) hne, by rw [Finset.singleton_biUnion]⟩

variable (D : Local) (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ)
/-- **"`Φ k y`, `k ≤ i+1`, is the output of Part C"** on the torus `d × d × J`. No object is free. `lcG k` is (LC_k) of Part G -/
structure OutC2 (Φ : ℕ → FHG.Fld → MPot) (lcG : ℕ → Prop) (g : ℝ) (i : ℕ) (C₅ Cr Clow : ℝ) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] : Prop where
  /-- C.1, C.2 for the path model -/
  mod : Mod2 (pmB d (Pm' D F q μ m) hor J) KiB KtB g agB (cq cst F q) C₅ q.R₀
  /-- Input C.0 -/
  inp : Input0 agB (cq cst F q) ((cq cst F q).lam q.R₀ 0) Cr (fun L => (pmB d (Pm' D F q μ m) hor J).per / 3 ≤ (pmB d (Pm' D F q μ m) hor J).diam L.S)
    (Zrep (Pot.zero _) (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g)) (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g)
  /-- (LC_k) of Part G gives (LC_k) of the path model, for the mark lists of primitives -/
  lc : (∀ k ≤ i, lcG k) → ∀ k ≤ i, LCr (pmB d (Pm' D F q μ m) hor J) (Spn (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g)) g ((cq cst F q).Rj q.R₀ k) (stB D b cst F q μ m d J hor g k).1
    (cq cst F q).r₀ (cq cst F q).K (cq cst F q).Ccl (cq cst F q).ccl Clow
  /-- the functions, with the sum over the fibre -/
  rep : ∀ k ≤ i + 1, ∀ y : FHG.Fld, y.hor = hor → ‖FH.W.cx y‖ ≤ (cq cst F q).del q.R₀ k → ∀ X h mk, Φ k y X h mk = prefTB D b cst F q μ m d J k y g X h mk
/-- and the sum (C5) at `U = 0` is the exact trace of the torus -/
structure OutP2 (Φ : ℕ → FHG.Fld → MPot) (lcG : ℕ → Prop) (g : ℝ) (i : ℕ) (C₅ Cr Clow : ℝ) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] : Prop extends OutC2 D b cst F q μ m Φ lcG g i C₅ Cr Clow hor d J where
  exact_ : ∀ y : FHG.Fld, y.hor = hor → ‖FH.W.cx y‖ ≤ (cq cst F q).ys → Zrep (Pot.zero _) (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g) (FH.W.cx y) = ((FH.P.ZexP D q.ε μ (2 * m) d J y g : ℝ) : ℂ)
end out

section main
variable [FHGR.U.Item3]
open FHGR.U (Adm3 LC2 C10T2)
/-- the constants of C.4 agree with those of Part G -/
def CsOk (c : FH.C.Cst) (Cv C4 : ℝ) (F : Fix3) (q : Par) : Prop := (c.Ok ∧ c.Cv = Cv ∧ c.C4 = C4) ∧ c.ϱ = F.rh ∧ c.ν = F.νt ∧ c.Mt = F.M ∧ c.r₀ = q.r₀ ∧ c.ε₀ = q.ε₀
/-- **`pref` is the output of Part C** (quantifiers as in `FHGR.U.R3.PrefOut`; the stages do not contain `C_low`, so `cst` does not depend on it; every even torus with periods `≥ 200 R_{i+1}`) -/
def PrefOut2 (Cf : ℝ → ℝ) (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (pref : Fix3 → Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → MPot) : Prop :=
  ∃ Cv : ℝ, 1 ≤ Cv ∧ ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ (C4 C₅ Cr : ℝ) (t : Thr), Cf Cv ≤ C4 ∧ ∀ q : Par, q.Ok F t → CsOk (cq cst F q) Cv C4 F q ∧
    ∀ μ m (S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S → InI (FH.P.modelP D pref) F q S μ → Sub (FH.P.modelP D pref) q.ε μ m → 0 ≤ g → g ≤ 1 →
      ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q (i + 1) ≤ d → 200 * FHG.Rj F q (i + 1) ≤ J →
        OutP2 D b cst F q μ m (fun k y => pref F q μ m k y g) (fun k => LC2 rk (FH.P.modelP D pref) F q μ m k g (q.Λ + 1) 1 Clow) g i C₅ Cr Clow hor d J

/-! ### the named inputs -/
/-- NAMED: constants of C.4 -/
def CstB (Cf : ℝ → ℝ) (D : Local) (cst : CstF) (t : Fix3 → Thr) : Prop := ∃ Cv : ℝ, 1 ≤ Cv ∧ ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ C4, Cf Cv ≤ C4 ∧ ∀ q : Par, q.Ok F (t F) → CsOk (cq cst F q) Cv C4 F q
/-- NAMED: the class of the model, Input C.0 for `F_0`, the exact trace -/
def InpB (D : Local) (b : SBas D) (cst : CstF) (C₅ Cr : Fix3 → ℝ) (t : Fix3 → Thr) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S →
  InI (FH.P.modelP0 D) F q S μ → Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    let P := Pm' D F q μ m; let c := cq cst F q; let F₀ := F0B b q.ε P hor d J c.κ g
    Mod2 (pmB d P hor J) KiB KtB g agB c (C₅ F) q.R₀ ∧
    Input0 agB c (c.lam q.R₀ 0) (Cr F) (fun L => (pmB d P hor J).per / 3 ≤ (pmB d P hor J).diam L.S) (Zrep (Pot.zero _) F₀) F₀ ∧
    ∀ y : FHG.Fld, y.hor = hor → ‖FH.W.cx y‖ ≤ c.ys → Zrep (Pot.zero _) F₀ (FH.W.cx y) = ((FH.P.ZexP D q.ε μ (2 * m) d J y g : ℝ) : ℂ)
/-- NAMED: C.11(d), the functions do not depend on the torus -/
def CanB (D : Local) (b : SBas D) (cst : CstF) (t : Fix3 → Thr) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → ∀ (μ m : ℝ) (k : ℕ) (y : FHG.Fld) (g : ℝ), 0 ≤ g → g ≤ 1 →
  ‖FH.W.cx y‖ ≤ (cq cst F q).del q.R₀ k → ∀ (d J : ℕ) [NeZero d] [NeZero J], Even d → Even J → 200 * FHG.Rj F q k ≤ d → 200 * FHG.Rj F q k ≤ J → prefTB D b cst F q μ m d J k y g = prefB D b cst F q μ m k y g
/-- NAMED: (LC_k) of Part G, for the graphs of the text and the prefix `prefB`, gives (LC_k) of the path model for the mark lists of primitives (Lemma B.2: such a list is a graph of B.D3; the potential is the same function; lift of the cube from the torus) -/
def LCbr (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (t : Fix3 → Thr) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S →
  InI (FH.P.modelP0 D) F q S μ → Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k g (q.Λ + 1) 1 Clow) → ∀ k ≤ i, LCr (pmB d (Pm' D F q μ m) hor J) (Spn (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g)) g
      ((cq cst F q).Rj q.R₀ k) (stB D b cst F q μ m d J hor g k).1 (cq cst F q).r₀ (cq cst F q).K (cq cst F q).Ccl (cq cst F q).ccl Clow

lemma Rj_mono {F : Fix3} (hF : Adm3 F) {q : Par} (hR : 0 < q.R₀) (i : ℕ) {k : ℕ} (hk : k ≤ i) : FHG.Rj F q k ≤ FHG.Rj F q i := by
  have := (FHGR.U.Adm3.ok hF).s.2.1
  unfold FHG.Rj; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ this.le hk) hR.le
/-- **`PrefOut2` for the definite prefix**, from the named inputs -/
theorem prefB_out {Cf : ℝ → ℝ} {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {C₅ Cr : Fix3 → ℝ} {t1 t2 t3 t4 : Fix3 → Thr}
    (h1 : CstB Cf D cst t1) (h2 : InpB D b cst C₅ Cr t2) (h3 : CanB D b cst t3) (h4 : LCbr D b cst rk t4) : PrefOut2 Cf D b cst rk (prefB D b cst) := by
  obtain ⟨Cv, hv, h1⟩ := h1
  refine ⟨Cv, hv, fun Clow hCl F hF hτ => ?_⟩
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  refine ⟨C4, C₅ F, Cr F, ((t1 F).sup (t2 F)).sup ((t3 F).sup (t4 F)), h4', fun q hq => ⟨h1 q hq.left.left, fun μ m S i g hS hi hs g0 g1 d J _ _ hor ed eJ hd hJ => ?_⟩⟩
  have hR : 0 < q.R₀ := FHGR.U.W.R0_pos hq
  have mo : ∀ k ≤ i + 1, 200 * FHG.Rj F q k ≤ d ∧ 200 * FHG.Rj F q k ≤ J := fun k hk => by
    have := Rj_mono hF hR (i + 1) hk; constructor <;> linarith
  obtain ⟨a1, a2, a3⟩ := h2 F hF hτ q hq.left.right μ m S i g hS hi hs g0 g1 d J hor ed eJ (mo i (by omega)).1 (mo i (by omega)).2
  exact ⟨⟨a1, a2, h4 Clow hCl F hF hτ q hq.right.right μ m S i g hS hi hs g0 g1 d J hor ed eJ (mo i (by omega)).1 (mo i (by omega)).2,
    fun k hk y hy hn X h mk => by rw [h3 F hF hτ q hq.right.left μ m k y g g0 g1 hn d J ed eJ (mo k hk).1 (mo k hk).2]⟩, a3⟩

/-! ### C.10 for the prefix -/
omit [FHGR.U.Item3] in
lemma stage_low (c : FH.C.Cst) (x R₀ : ℝ) {M : PM} {g : ℝ} (F₀ : Fam M g) (k : ℕ) : stage { c with Clow := x } R₀ F₀ k = stage c R₀ F₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [stage, ih]; rfl
omit [FHGR.U.Item3] in
/-- **Proposition C.10 for the prefix of Part G, from C.10 on the path model**, with the sum over the fibre and the source rule of the text -/
theorem c10_two (hC : C_10K) : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {pref}, PrefOut2 Cf D b cst rk pref → C10T2 rk (FH.P.modelP D pref) := by
  classical
  have A : ∀ Cv : ℝ, ∃ C₄₀ : ℝ, 1 ≤ Cv → _ := fun Cv => by
    by_cases hv : 1 ≤ Cv
    · obtain ⟨a, h⟩ := pre2 hC Cv hv; exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose Cf A using A
  refine ⟨Cf, fun {_ D b cst rk pref} o => ?_⟩
  obtain ⟨Cv, hv, o⟩ := o
  have H := A Cv hv
  set C₄₀ := Cf Cv
  intro Clow hCl F hF hτ
  obtain ⟨C4, C₅, Cr, t, h4, o⟩ := o Clow hCl F hF hτ
  let lw : FH.C.Cst → FH.C.Cst := fun c => { c with Clow := Clow }
  let G : FH.C.Cst → Prop := fun c => c.Ok ∧ c.Cv = Cv ∧ C₄₀ ≤ c.C4
  let R : FH.C.Cst → ℝ := fun c => if h : G (lw c) then (H (lw c) C₅ Cr h.1 h.2.1 h.2.2).choose else 0
  refine ⟨4 * 211 ^ 12 * F.rh ^ 12 * C4, fun a b' r e => if 0 < (cst F a b' r e).cs then (cst F a b' r e).cs else 1, fun a b r e => by dsimp only; split_ifs with h <;> [exact h; exact one_pos],
    t.sup ⟨0, fun a b r e => R (cst F a b r e), 1, one_pos⟩, fun q hq μ m S i g y hS hi hs g0 g1 hy hl => ?_⟩
  obtain ⟨⟨⟨c1, c2, c3⟩, e1, e2, -, -, -⟩, o⟩ := o q hq.left
  set c := cq cst F q with hcdef
  have hG : G (lw c) := ⟨⟨c1.c0, c1.k, c1.v, c1.K1, c1.r, c1.n, c1.P, c1.s, ⟨c1.pos.1, hCl.le, c1.pos.2.2⟩⟩, c2, by show C₄₀ ≤ c.C4; rw [c3]; exact h4⟩
  have hR : R c ≤ q.R₀ := hq.right.R.2
  have hR' : R c = (H (lw c) C₅ Cr hG.1 hG.2.1 hG.2.2).choose := dif_pos hG
  obtain ⟨r1, H⟩ := (H (lw c) C₅ Cr hG.1 hG.2.1 hG.2.2).choose_spec
  rw [hR'] at hR
  have R1 : 1 ≤ q.R₀ := r1.trans hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  -- the torus
  set n := sid (FHG.Rj F q (i + 1)) with hn
  obtain ⟨n1, n2⟩ := sid_ge (FHG.Rj F q (i + 1))
  have p := o μ m S i g hS hi hs g0 g1 n n y.hor n2 n2 n1 n1
  have ri : 1 ≤ FHG.Rj F q i := by rw [← eR]; exact one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ (by linarith [c1.r.1]))
  have rh1 : 1 ≤ F.rh := by rw [← e1]; linarith [c1.r.1]
  have rs : FHG.Rj F q (i + 1) = F.rh * FHG.Rj F q i := by unfold FHG.Rj; rw [pow_succ]; ring
  have ne0 : ∀ a, ((F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g).lab a).S.Nonempty := fun a => (p.inp.ok a).conn.1
  have per : 200 * (lw c).Rj q.R₀ i ≤ (pmB n (Pm' D F q μ m) y.hor n).per := by
    show 200 * c.Rj q.R₀ i ≤ min (n : ℝ) (n : ℝ)
    rw [eR, min_self]; refine le_trans ?_ n1; rw [rs]
    nlinarith
  have pre := H q.R₀ hR _ KiB KtB g agB (F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g) (fun L => (pmB n (Pm' D F q μ m) y.hor n).per / 3 ≤ (pmB n (Pm' D F q μ m) y.hor n).diam L.S) _ (Spn (F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g)) i ⟨p.mod.rate, p.mod.cut, p.mod.crude, p.mod.geo, p.mod.bgeo, p.mod.balg, p.mod.bana⟩ (spn_ok _ ne0)
    ⟨p.inp.ok, p.inp.flag, p.inp.size, p.inp.B, p.inp.wind, p.inp.rep, p.inp.src⟩ (spn_lok _) per (fun k hk => by rw [stage_low]; exact p.lc hl k hk)
  have pr : ∀ k ≤ i + 1, FH.BR.Pre agB c q.R₀ k (stB D b cst F q μ m n n y.hor g k).1 (stB D b cst F q μ m n n y.hor g k).2 := fun k hk => by
    have := (pre k hk).pre; rw [stage_low] at this
    exact ⟨this.lab, this.pot, this.c17, this.B⟩
  have hy' : ‖FH.W.cx y‖ ≤ c.del q.R₀ (i + 1) := by
    refine (FHGR.U.R3.cx_le y).trans (hy.trans (le_of_eq ?_))
    show (if 0 < c.cs then c.cs else 1) / _ = c.cs / _
    rw [if_pos c1.s.1, eR]
  have C41 : 1 ≤ c.C4 := c1.pos.2.2.2.2
  have K0 : 0 ≤ c.C4 * c.Rj q.R₀ i ^ 9 * Real.exp (-(c.lam q.R₀ i * 2 ^ i)) := by rw [eR]; positivity
  refine ⟨fun X => if fits n n X then (AB D b cst F q μ m n n y.hor g i (img n n X)).toReal else 0, fun X h mk => ?_, fun z T hT => ?_⟩
  · rw [FH.P.modelP_pref hs, FH.P.modelP_pref hs, p.rep (i + 1) le_rfl y rfl hy' X h mk, p.rep i (Nat.le_succ i) y rfl (hy'.trans (FH.BR.del_anti c1 R1 i)) X h mk]
    unfold prefTB
    by_cases h0 : g = 0 ∧ pinIn X h
    · rw [if_pos h0, if_pos h0, sub_self, abs_zero]; dsimp only; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [if_neg h0, if_neg h0]
    by_cases hf : fits n n X
    · dsimp only; rw [if_pos hf, if_pos hf, if_pos hf]
      exact valB_diff c1 R1 (pr i (Nat.le_succ i)) (pr (i + 1) le_rfl) hy' ((hf.1.image _).image _) _ _
    · dsimp only; rw [if_neg hf, if_neg hf, if_neg hf, sub_self, abs_zero]
  · refine (fib_sum (pr (i + 1) le_rfl) K0 (n := n) le_rfl le_rfl z T hT).trans ?_
    -- arithmetic
    set r := FHG.Rj F q i
    have r0 : 0 < r := by linarith
    have nb : 1 + (n:ℝ) ≤ 211 * F.rh * r := by
      have c0 : ((⌈100 * FHG.Rj F q (i + 1)⌉₊ : ℕ) : ℝ) < 100 * FHG.Rj F q (i + 1) + 1 := Nat.ceil_lt_add_one (by rw [rs]; positivity)
      have e : (n:ℝ) = 2 * ((⌈100 * FHG.Rj F q (i + 1)⌉₊ : ℕ) : ℝ) + 8 := by rw [hn]; unfold sid; push_cast; ring
      have : 1 ≤ F.rh * r := one_le_mul_of_one_le_of_one_le rh1 ri
      rw [e]; rw [rs] at c0 ⊢; linarith
    have ex : Real.exp (-(c.lam q.R₀ i * 2 ^ i)) ≤ Real.exp (-(r ^ F.νt)) * (r ^ 6)⁻¹ := by
      have l := lam_two c1 R1 i
      rw [eR, e2] at l
      have lg : 6 * Real.log r ≤ 200 * Real.log (2 * r) := by
        have h1 := Real.log_nonneg ri
        have h2 : Real.log r ≤ Real.log (2 * r) := Real.log_le_log r0 (by linarith)
        linarith
      have : (r ^ 6)⁻¹ = Real.exp (-(6 * Real.log r)) := by rw [Real.exp_neg, show (6:ℝ) * Real.log r = ((6:ℕ):ℝ) * Real.log r by norm_num, Real.exp_nat_mul, Real.exp_log r0]
      rw [this, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e15 : r ^ (15 : ℝ) = r ^ 15 := by exact_mod_cast Real.rpow_natCast r 15
    rw [← hcdef, eR, e15, c3]
    have C40 : 0 ≤ C4 := by rw [← c3]; linarith
    calc 4 * (1 + (n:ℝ)) ^ 12 * (C4 * r ^ 9 * Real.exp (-(c.lam q.R₀ i * 2 ^ i))) ≤ 4 * (211 * F.rh * r) ^ 12 * (C4 * r ^ 9 * (Real.exp (-(r ^ F.νt)) * (r ^ 6)⁻¹)) := by gcongr
      _ = _ := by field_simp
omit [FHGR.U.Item3] in
/-- **C.10 for the definite prefix** -/
theorem c10B (hC : C_10K) : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {C₅ Cr : Fix3 → ℝ} {t1 t2 t3 t4 : Fix3 → Thr},
    CstB Cf D cst t1 → InpB D b cst C₅ Cr t2 → CanB D b cst t3 → LCbr D b cst rk t4 → C10T2 rk (FH.P.modelP D (prefB D b cst)) := by
  obtain ⟨Cf, h⟩ := c10_two hC
  exact ⟨Cf, fun {_ D b cst rk C₅ Cr t1 t2 t3 t4} h1 h2 h3 h4 => h (prefB_out h1 h2 h3 h4)⟩
/-- **the zero prefix**: it is the output of Part C only if every function of the stages, summed over its fibre, is zero -/
theorem out2_zero {Cf D b cst rk} (h : PrefOut2 Cf D b cst rk fun _ _ _ _ _ _ _ _ _ _ => 0) {F : Fix3} (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) : ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S →
    InI (FH.P.modelP0 D) F q S μ → Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J], Even d → Even J → 200 * FHG.Rj F q (i + 1) ≤ d → 200 * FHG.Rj F q (i + 1) ≤ J →
      ∀ k ≤ i + 1, ∀ y : FHG.Fld, ‖FH.W.cx y‖ ≤ (cq cst F q).del q.R₀ k → ∀ X h mk, prefTB D b cst F q μ m d J k y g X h mk = 0 := by
  obtain ⟨Cv, hv, h⟩ := h
  obtain ⟨C4, C₅, Cr, t, h4, h⟩ := h 1 one_pos F hF hτ
  exact ⟨t, fun q hq μ m S i g hS hi hs g0 g1 d J _ _ ed eJ hd hJ k hk y hy X h' mk => (((h q hq).2 μ m S i g hS hi hs g0 g1 d J y.hor ed eJ hd hJ).rep k hk y rfl hy X h' mk).symm⟩
end main
end FH.PB
#print axioms FH.PB.prefB_reads
#print axioms FH.PB.prefB_periods
#print axioms FH.PB.fib_card
#print axioms FH.PB.valB_diff
#print axioms FH.PB.fib_sum
#print axioms FH.PB.prefB_out
#print axioms FH.PB.c10_two
#print axioms FH.PB.c10B
#print axioms FH.PB.out2_zero
