/-
FH.R6_Pref: **the definite prefix on the corrected path model `pmC`** (`prefB`, namespace FH.R6): the definitions and proved facts of FH.PB_Pref, FH.PB_All, FH.R5_Out with `pmB` replaced by `pmC` and `F0B` by `famC F0B`. No axioms, no `sorry`.
-/
import FH.R6_C10
import FH.R6_Loc
import FH.R6_Cut
import FH.R6_Den
import FH.R6_Fin
import FH.R5_Out
import FH.PB_All
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FH.C FH.HI FH.PA FH.PB
open FHG hiding Fld C17
open FH (AgreeOn)
section pref
variable (D : Local) (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ)
/-- `(Φ^{[k]}, 𝓕_k)` on the torus `d × d × J` -/
def stB (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (g : ℝ) (k : ℕ) : Pot (pmC d J (Pm' D F q μ m) hor) × Fam (pmC d J (Pm' D F q μ m) hor) g :=
  stage (cq cst F q) q.R₀ (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g)) k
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
section diff0
variable (D : Local) (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (g : ℝ) (i : ℕ)
/-- the new functions of stage `i` -/
abbrev VB : Pot (pmC d J (Pm' D F q μ m) hor) := Vpot (stB D b cst F q μ m d J hor g i).1 (stB D b cst F q μ m d J hor g i).2 ((cq cst F q).Rj q.R₀ i) (2 ^ i) i
def NB (a : (VB D b cst F q μ m d J hor g i).ι) : ℝ≥0∞ := supN ((cq cst F q).del q.R₀ (i + 1)) ((VB D b cst F q μ m d J hor g i).val a)
open Classical in
def AB (T : Finset (Pl d × Fin J)) : ℝ≥0∞ := ∑' a, if hul (d := d) (J := J) ((VB D b cst F q μ m d J hor g i).sup a) = T then NB D b cst F q μ m d J hor g i a else 0
end diff0
section sums
variable {P : PM} {mG : MeasurableSpace (ML P)} {ok : Finset P.Cell → ML P → Prop} {g : ℝ} {agree : Finset P.Cell → P.Hist → P.Hist → Prop} {c : Cst} {R₀ : ℝ} {F₀ : Fam P g}
/-- the new functions at a fixed cell -/
theorem new_sum {i : ℕ} (p1 : Pre5 mG ok agree c R₀ (i + 1) (stage c R₀ F₀ (i + 1)).1 (stage c R₀ F₀ (i + 1)).2) (z : P.Cell) : open Classical in
    ∑' a : (Vpot (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i).ι, (if z ∈ (Vpot (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i).sup a then
      supN (c.del R₀ (i + 1)) ((Vpot (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i).val a) else 0) ≤ er (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))) := by
  classical
  set U := (stage c R₀ F₀ i).1
  set V := Vpot U (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i
  have C17' : FH.C.C17 c R₀ (i + 1) (U.add V) := p1.c17
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have h := C17' i (Nat.lt_succ_self i) z ((T.filter fun a => z ∈ V.sup a).map ⟨Sum.inr, Sum.inr_injective⟩) (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨rfl, (Finset.mem_filter.1 hb).2⟩)
  rw [Finset.sum_map] at h
  rw [← Finset.sum_filter]
  exact h
/-- the old functions at a fixed cell -/
theorem old_sum (hc : c.Ok) (hR : 1 ≤ R₀) {i : ℕ} (p0 : Pre5 mG ok agree c R₀ i (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2) (z : P.Cell) : open Classical in
    ∑' a : (stage c R₀ F₀ i).1.ι, (if z ∈ (stage c R₀ F₀ i).1.sup a then supN (c.del R₀ (i + 1)) ((stage c R₀ F₀ i).1.val a) else 0) ≠ ⊤ := by
  classical
  set U := (stage c R₀ F₀ i).1
  have le : ∑' a : U.ι, (if z ∈ U.sup a then supN (c.del R₀ (i + 1)) (U.val a) else 0) ≤
      ∑ k ∈ Finset.range i, er (c.C4 * c.Rj R₀ k ^ 9 * Real.exp (-(c.lam R₀ k * 2 ^ k))) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (s := T.filter fun a => z ∈ U.sup a) (t := Finset.range i) (g := U.gen)
      (fun a _ => Finset.mem_range.2 (p0.pot a).1)]
    refine Finset.sum_le_sum fun k hk => le_trans (Finset.sum_le_sum fun a ha => ?_) (p0.c17 k (Finset.mem_range.1 hk) z ((T.filter fun a => z ∈ U.sup a).filter fun a => U.gen a = k)
      fun a ha => ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2⟩)
    have dk : c.del R₀ (i + 1) ≤ c.del R₀ (k + 1) := by
      have mono : ∀ n, c.del R₀ (k + 1 + n) ≤ c.del R₀ (k + 1) := fun n => by
        induction n with
        | zero => exact le_rfl
        | succ n ih => exact (FH.BR.del_anti hc hR (k + 1 + n)).trans ih
      have := mono (i - k); rwa [show k + 1 + (i - k) = i + 1 by have := Finset.mem_range.1 hk; omega] at this
    exact iSup_mono fun w => iSup_mono fun G => iSup_le fun y => le_iSup_of_le ⟨y.1, y.2.trans dk⟩ le_rfl
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) le
end sums
section diff
variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool} {g : ℝ} {i : ℕ}
variable {mG : MeasurableSpace (ML (pmC d J (Pm' D F q μ m) hor))} {ok : Finset (pmC d J (Pm' D F q μ m) hor).Cell → ML (pmC d J (Pm' D F q μ m) hor) → Prop}
local notation "𝐜" => cq cst F q
local notation "KK" => Cst.C4 𝐜 * Cst.Rj 𝐜 q.R₀ i ^ 9 * Real.exp (-(Cst.lam 𝐜 q.R₀ i * 2 ^ i))
lemma all_le (p1 : Pre5 mG ok agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) : open Classical in
    ∑' a, (if ((VB D b cst F q μ m d J hor g i).sup a).Nonempty then NB D b cst F q μ m d J hor g i a else 0) ≤ ((4 * (d * d * J) : ℕ) : ℝ≥0∞) * er KK := by
  classical
  refine (all_sum (P := pmC d J (Pm' D F q μ m) hor) (fun a => (VB D b cst F q μ m d J hor g i).sup a) _).trans ((Finset.sum_le_sum fun z _ => new_sum p1 z).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]; congr 2
  show Fintype.card ((Pl d × Fin J) × Option (Fin 3)) = _
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; ring
lemma AB_fin (p1 : Pre5 mG ok agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) {T : Finset (Pl d × Fin J)} (hT : T.Nonempty) : AB D b cst F q μ m d J hor g i T ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) (le_trans (ENNReal.tsum_le_tsum fun a => ?_) (all_le p1))
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hul_ne (h1 ▸ hT)) h2
  · exact zero_le _
  · exact zero_le _
/-- **one step of the prefix at a given image** -/
theorem valB_diff (hc : 𝐜.Ok) (hR : 1 ≤ q.R₀) (p0 : Pre5 mG ok agB 𝐜 q.R₀ i (stB D b cst F q μ m d J hor g i).1 (stB D b cst F q μ m d J hor g i).2)
    (p1 : Pre5 mG ok agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) {Y : FH.C.Fld} (hy : ‖Y‖ ≤ 𝐜.del q.R₀ (i + 1))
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
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun z _ => old_sum hc hR p0 z) (all_sum (P := pmC d J (Pm' D F q μ m) hor) (fun a => U.sup a) _)
  have d1 := FH.W.summable_of_dom (f := fun a : U.ι => if hul (d := d) (J := J) (U.sup a) = T then (U.val a ω M Y).re else 0)
    (N := fun a => if (U.sup a).Nonempty then supN (𝐜.del q.R₀ (i + 1)) (U.val a) else 0) (fun a => by
      dsimp only
      by_cases h : hul (d := d) (J := J) (U.sup a) = T
      · rw [if_pos h, if_pos (hul_ne (h ▸ hT))]; exact FH.W.re_le_supN (P := pmC d J (Pm' D F q μ m) hor) hy ω M
      · rw [if_neg h, abs_zero, show er 0 = 0 from ENNReal.ofReal_zero]; exact zero_le _) oldfin
  have d2 := FH.W.summable_of_dom (f := fun a : V.ι => if hul (d := d) (J := J) (V.sup a) = T then (V.val a ω M Y).re else 0)
    (N := fun a => if hul (d := d) (J := J) (V.sup a) = T then NB D b cst F q μ m d J hor g i a else 0) (fun a => by
      dsimp only
      by_cases h : hul (d := d) (J := J) (V.sup a) = T
      · rw [if_pos h, if_pos h]; exact FH.W.re_le_supN (P := pmC d J (Pm' D F q μ m) hor) hy ω M
      · rw [if_neg h, if_neg h, abs_zero, show er 0 = 0 from ENNReal.ofReal_zero]) (AB_fin p1 hT)
  have split : ∑' a, f a = ∑' a : U.ι, f (Sum.inl a) + ∑' a : V.ι, f (Sum.inr a) := Summable.tsum_sum (f := f) d1.1 d2.1
  show |∑' a, f a - _| ≤ _
  rw [split]
  have e : ∀ a b : ℝ, a + b - a = b := fun a b => by ring
  show |∑' a : U.ι, (if hul (d := d) (J := J) (U.sup a) = T then (U.val a ω M Y).re else 0) + ∑' a : V.ι, (if hul (d := d) (J := J) (V.sup a) = T then (V.val a ω M Y).re else 0) - _| ≤ _
  rw [e]
  exact d2.2
/-- **the sum over the supports through a cell** -/
theorem fib_sum (p1 : Pre5 mG ok agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) (hK : 0 ≤ KK) {n : ℕ} (hd : d ≤ n) (hJ : J ≤ n) (z : Cell)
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
end FH.R6
namespace FH.R6
section sym
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA
open FH.PB (SymB)
lemma prefB_empty {D : Local} {b : SBas D} {cst : CstF} {F q μ m k y g} (h mk) : prefB D b cst F q μ m k y g ∅ h mk = 0 := by
  unfold prefB prefTB
  split_ifs with h1 h2
  · rfl
  · exact absurd h2.1 Finset.not_nonempty_empty
  · rfl
/-- **`Shape` for the prefix**: proved up to `SymB` -/
theorem prefB_shape {D : Local} {b : SBas D} {cst : CstF} {F q μ m k y} (s : SymB (prefB D b cst F q μ m k y 0)) : Shape (prefB D b cst F q μ m k y 0) where
  reads X h h' m1 m2 H Hm := prefB_reads k y 0 X h h' m1 m2 H Hm
  periods a j X h m1 h1 h2 := prefB_periods k y 0 a j X h m1 h1 h2
  rev := s.rev
  refl := s.refl
  nopin X h mk hp := prefB_nopin k y X h mk hp
  meas := s.meas
  empty h mk := prefB_empty h mk
  conn := s.conn
/-- NAMED: `SymB` at zero field and rate, in the range of Part G -/
def SymT [FHGR.U.Item3] (D : Local) (b : SBas D) (cst : CstF) : Prop := ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ (S : ℝ), 1 ≤ S → InI (modelP0 D) F q S μ →
  ∀ J ≤ Jd F q S, SymB (prefB D b cst F q μ (mP D q.ε μ) J FHG.Fld.zero 0)
theorem prefS_of [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} (h : SymT D b cst) : PrefS (modelP D (prefB D b cst)) := fun F hF hτ => by
  obtain ⟨t, h⟩ := h F hF hτ
  exact ⟨t, fun q hq μ S hS hi => ⟨fun X h mk => prefB_zero (m := mP D q.ε μ) FHG.Fld.zero 0 X h mk, fun J hJ => prefB_shape (h q hq μ S hS hi J hJ)⟩⟩

end sym
end FH.R6
#print axioms FH.R6.prefS_of
#print axioms FH.R6.fib_sum
#print axioms FH.R6.valB_diff
