/-
FH.R7_Ord: the cap order `CapOrd` of test 3 is a property of records of actual histories, and it is invariant.
1. `capOrd_B`, `capOrd_F`, `capOrd_G`: the caps of a cut, placed by the rank rule of B.D3 (`FH.B.RankOk`), have it (Lemma B.4, l. 693). For Parts F, G this uses the clause `Hist` of `GraphOk` (Lemma B.3(1)): with ends only
"within `1+η/2`" the caps on one time face have several bases.
2. `capOrd_rev`, `capOrd_mx1`, `capOrd_mx2`: time reversal and the two reflections. 3. `capOrd_raw`: raw faces of a box (dyadic children, cells). No axioms, no `sorry`.
-/
import FH.W_Rank
import FH.U_T1
open MeasureTheory
noncomputable section
namespace FH.R7
open FH FH.Fin
open Classical

/-! ## Lists of (time, increment) -/
def nsum (l : List (ℝ × ℤ)) : ℤ := (l.map Prod.snd).sum
def PreB (l : List (ℝ × ℤ)) : Prop := ∀ θ : ℝ, |nsum (l.filter fun a => decide (a.1 < θ))| ≤ |nsum l| + 1 ∧ |nsum (l.filter fun a => decide (θ ≤ a.1))| ≤ |nsum l| + 1
def pr (a : Action) : ℝ × ℤ := (a.t, a.u.dn)
theorem nsum_pr (l : List Action) : nsum (l.map pr) = sumDn l := by unfold nsum sumDn; rw [List.map_map]; rfl
theorem preB_iff (l : List Action) : PreB (l.map pr) ↔ ∀ θ : ℝ, |sumDn (l.filter fun a => decide (a.t < θ))| ≤ |sumDn l| + 1 ∧ |sumDn (l.filter fun a => decide (θ ≤ a.t))| ≤ |sumDn l| + 1 := by
  unfold PreB
  have h : ∀ q : ℝ → Bool, nsum ((l.map pr).filter fun a => q a.1) = sumDn (l.filter fun a => q a.t) := fun q => by
    rw [List.filter_map, nsum_pr]; rfl
  refine forall_congr' fun θ => ?_
  rw [h fun t => decide (t < θ), h fun t => decide (θ ≤ t), nsum_pr]
theorem PreB.perm {l l' : List (ℝ × ℤ)} (h : l.Perm l') (p : PreB l) : PreB l' := fun θ => by
  have e : ∀ q : ℝ × ℤ → Bool, nsum (l'.filter q) = nsum (l.filter q) := fun q => (((h.filter q).map _).sum_eq).symm
  have e0 : nsum l' = nsum l := ((h.map _).sum_eq).symm
  rw [e, e, e0]; exact p θ
/-- a finite list does not distinguish `s < t` from `θ' ≤ t` for a suitable `θ'` -/
theorem cut_ex (s : ℝ) : ∀ l : List (ℝ × ℤ), ∃ θ', s < θ' ∧ ∀ a ∈ l, (s < a.1 ↔ θ' ≤ a.1)
  | [] => ⟨s + 1, by linarith, by simp⟩
  | a :: l => by
    obtain ⟨θ, h1, h2⟩ := cut_ex s l
    by_cases h : s < a.1
    · refine ⟨min θ a.1, lt_min h1 h, fun b hb => ⟨fun k => ?_, fun k => (lt_min h1 h).trans_le k⟩⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans ((h2 b hb).1 k)
    · refine ⟨θ, h1, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨fun k => absurd k h, fun k => h1.trans_le k⟩
      · exact h2 b hb
/-- time reversal of a list -/
theorem PreB.rev {l : List (ℝ × ℤ)} (p : PreB l) : PreB (l.map fun a => (-a.1, -a.2)) := by
  have neg : ∀ l : List (ℝ × ℤ), nsum (l.map fun a => (-a.1, -a.2)) = -nsum l := fun l => by
    unfold nsum; rw [List.map_map]; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢; rw [ih]; ring
  intro θ
  obtain ⟨θ', -, h⟩ := cut_ex (-θ) l
  have e1 : (l.map fun a => (-a.1, -a.2)).filter (fun a => decide (a.1 < θ)) = (l.filter fun a => decide (θ' ≤ a.1)).map fun a => (-a.1, -a.2) := by
    rw [List.filter_map]; congr 1
    refine List.filter_congr fun a ha => ?_
    simp only [Function.comp_apply, decide_eq_decide]; rw [← h a ha]; constructor <;> intro <;> linarith
  have e2 : (l.map fun a => (-a.1, -a.2)).filter (fun a => decide (θ ≤ a.1)) = (l.filter fun a => decide (a.1 < θ')).map fun a => (-a.1, -a.2) := by
    rw [List.filter_map]; congr 1
    refine List.filter_congr fun a ha => ?_
    simp only [Function.comp_apply, decide_eq_decide]
    have := h a ha
    constructor
    · intro k; by_contra c; have := this.2 (not_lt.1 c); linarith
    · intro k; by_contra c; have := this.1 (by linarith); linarith
  rw [e1, e2, neg, neg, neg, abs_neg, abs_neg, abs_neg]
  exact ⟨(p θ').2, (p θ').1⟩

theorem capOrd_iff {B : ℕ} {Q : Box} {lam : Record} : CapOrd B Q lam ↔ ∀ T ∈ allTiles B Q, T.f.temporal = true → PreB ((capsOn Q lam T).map pr) :=
  forall_congr' fun T => forall_congr' fun _ => forall_congr' fun _ => (preB_iff _).symm

/-! ## 3. Restriction -/
/-- **raw boxes and dyadic children**: every time tile of `W` carries no cap, or exactly the caps of a time tile of the root -/
theorem capOrd_raw {B : ℕ} {Q W : Box} {lam lamW : Record} (o : CapOrd B Q lam)
    (h : ∀ T ∈ allTiles B W, T.f.temporal = true → capsOn W lamW T = [] ∨ ∃ T' ∈ allTiles B Q, T'.f.temporal = true ∧ (capsOn Q lam T').Perm (capsOn W lamW T)) : CapOrd B W lamW := by
  rw [capOrd_iff] at o ⊢
  intro T hT ht
  rcases h T hT ht with e | ⟨T', a, b, c⟩
  · rw [e]; intro θ; simp [nsum]
  · exact (o T' a b).perm (c.map _)
/-- the cells `W` of Part D: raw faces in `I`, no caps on the other time faces -/
theorem capOrd_cell {B : ℕ} {Q W : Box} {lam lamW : Record} {I : Finset Face} (o : CapOrd B Q lam) (hr : RawFrom B Q lam W lamW I)
    (h : ∀ a ∈ lamW.acts, a.f.temporal = true → a.f ∉ I → a.kind ≠ .cap) : CapOrd B W lamW :=
  capOrd_raw o fun T hT ht => by
    by_cases hI : T.f ∈ I
    · obtain ⟨T', a, b, -, -, e, -⟩ := hr T hT hI
      exact Or.inr ⟨T', a, by rw [b]; exact ht, by unfold capsOn; rw [e]⟩
    · refine Or.inl (List.filter_eq_nil_iff.2 fun a ha => ?_)
      unfold onTile at ha
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      have e : a.f = T.f := by simp only [decide_eq_true_eq] at h2; exact h2.1
      simpa using h a h1 (by rw [e]; exact ht) (by rw [e]; exact hI)

/-! ## 2. Symmetries -/
/-- planes under `x ↦ -x` of the sites: `p ↦ 1 - p` -/
theorem round_neg (o : ℤ) (up : Bool) (m : ℚ) : roundTo (1 - o) (!up) (1 - m) = 1 - roundTo o up m := by
  unfold roundTo
  have : ((1 - m) - ((1 - o : ℤ) : ℚ)) / b₀ = -((m - o) / b₀) := by push_cast; ring
  cases up
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]; rw [this, Int.ceil_neg]; ring
  · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]; rw [this, Int.floor_neg]; ring
theorem xplane_neg (o : ℤ) (up : Bool) (lo hi : ℤ) : ∀ (j k : ℕ), k ≤ 2 ^ j → xplane (1 - o) (!up) (1 - hi) (1 - lo) j (2 ^ j - k) = 1 - xplane o up lo hi j k
  | 0, k, h => by
    have : k = 0 ∨ k = 1 := by simp at h; omega
    rcases this with rfl | rfl <;> simp [xplane]
  | j + 1, k, h => by
    rw [pow_succ] at h ⊢
    unfold xplane
    by_cases e : k % 2 = 0
    · rw [if_pos (by omega), if_pos e, show (2 ^ j * 2 - k) / 2 = 2 ^ j - k / 2 by omega]
      exact xplane_neg o up lo hi j _ (by omega)
    · rw [if_neg (by omega), if_neg e, show (2 ^ j * 2 - k) / 2 = 2 ^ j - (k / 2 + 1) by omega, xplane_neg o up lo hi j _ (by omega), show 2 ^ j - (k / 2 + 1) + 1 = 2 ^ j - k / 2 by omega,
        xplane_neg o up lo hi j _ (by omega), ← round_neg]
      congr 1; push_cast; ring
/-- an integer lies in a mirrored interval iff its mirror image lies in the interval -/
theorem mem_neg {o : ℤ} {up : Bool} {lo hi : ℤ} {j k : ℕ} (hk : k < 2 ^ j) (x : ℤ) :
    ((-x : ℤ) : ℝ) ∈ Set.Ico (xplane (1 - o) (!up) (1 - hi) (1 - lo) j (2 ^ j - 1 - k) : ℝ) (xplane (1 - o) (!up) (1 - hi) (1 - lo) j (2 ^ j - 1 - k + 1)) ↔
      (x : ℝ) ∈ Set.Ico (xplane o up lo hi j k : ℝ) (xplane o up lo hi j (k + 1)) := by
  rw [show 2 ^ j - 1 - k = 2 ^ j - (k + 1) by omega, xplane_neg o up lo hi j _ (by omega), show 2 ^ j - (k + 1) + 1 = 2 ^ j - k by omega, xplane_neg o up lo hi j _ (by omega)]
  simp only [Set.mem_Ico, Int.cast_le, Int.cast_lt]; omega

/-- reflection of the first axis -/
def bx1 (Q : Box) : Box := { Q with x1 := 1 - (Q.x1 + Q.L1), ph := { Q.ph with o := (1 - Q.ph.o.1, Q.ph.o.2), up1 := !Q.ph.up1 } }
def fc1 : Face → Face | .x1lo => .x1hi | .x1hi => .x1lo | f => f
def ac1 (a : Action) : Action := { a with u := ⟨(-a.u.x.1, a.u.x.2), a.u.a, a.u.a'⟩, f := fc1 a.f, foot := match a.f with | .x1lo | .x1hi => a.foot | _ => (-a.foot.1, a.foot.2) }
def rc1 (lam : Record) : Record := ⟨fun x => lam.wlo (-x.1, x.2), fun x => lam.whi (-x.1, x.2), lam.acts.map ac1⟩
/-- reflection of the second axis -/
def bx2 (Q : Box) : Box := { Q with x2 := 1 - (Q.x2 + Q.L2), ph := { Q.ph with o := (Q.ph.o.1, 1 - Q.ph.o.2), up2 := !Q.ph.up2 } }
def fc2 : Face → Face | .x2lo => .x2hi | .x2hi => .x2lo | f => f
def ac2 (a : Action) : Action := { a with u := ⟨(a.u.x.1, -a.u.x.2), a.u.a, a.u.a'⟩, f := fc2 a.f, foot := match a.f with | .x2lo | .x2hi => a.foot | .x1lo | .x1hi => (-a.foot.1, a.foot.2) | _ => (a.foot.1, -a.foot.2) }
def rc2 (lam : Record) : Record := ⟨fun x => lam.wlo (x.1, -x.2), fun x => lam.whi (x.1, -x.2), lam.acts.map ac2⟩
/-- time reversal: `t ↦ -t`, the matrix units are transposed -/
def bxr (Q : Box) : Box := { Q with t0 := -(Q.t0 + Q.len), ph := { Q.ph with rev := !Q.ph.rev } }
def fcr : Face → Face | .tlo => .thi | .thi => .tlo | f => f
def acr (a : Action) : Action := { a with t := -a.t, u := ⟨a.u.x, a.u.a', a.u.a⟩, f := fcr a.f, foot := match a.f with | .tlo | .thi => a.foot | _ => (a.foot.1, -a.foot.2) }
def rcr (lam : Record) : Record := ⟨lam.whi, lam.wlo, lam.acts.map acr⟩

/-- caps on the time faces have their feet at their sites (part of `WellFormed`) -/
def FootOk (lam : Record) : Prop := ∀ a ∈ lam.acts, a.kind = .cap → a.f.temporal = true → a.foot = ((a.u.x.1 : ℝ), (a.u.x.2 : ℝ))
theorem footOk_of {Q : Box} {lam : Record} (h : WellFormed Q lam) : FootOk lam := fun a ha hk hf => by
  have := (h a ha).2.2.2.2 (by rw [hk]; decide)
  cases hh : a.f <;> rw [hh] at this hf <;> first | exact this | cases hf
theorem mem_all {B : ℕ} {Q : Box} {T : Tile} : T ∈ allTiles B Q ↔ T.j ≤ lastLevel B Q.s ∧ T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j := by
  constructor
  · intro h
    obtain ⟨a, b⟩ := mem_allTiles h
    exact ⟨a, (mem_tilesAt.1 b).2⟩
  · rintro ⟨a, b⟩
    exact Finset.mem_biUnion.2 ⟨T.j, Finset.mem_range.2 (by omega), mem_tilesAt.2 ⟨rfl, b⟩⟩
/-- the general step: the caps on the image tile are the images of the caps on the tile -/
theorem caps_img {Q Q' : Box} {lam : Record} {w w' : Word} {φ : Action → Action} (hk : ∀ a, (φ a).kind = a.kind) {T T' : Tile} (h : ∀ a ∈ lam.acts, a.kind = .cap → (((φ a).f = T'.f ∧ (φ a).foot ∈ T'.region Q') ↔ (a.f = T.f ∧ a.foot ∈ T.region Q))) :
    capsOn Q' ⟨w, w', lam.acts.map φ⟩ T' = (capsOn Q lam T).map φ := by
  unfold capsOn onTile
  rw [List.filter_filter, List.filter_filter, List.filter_map]
  congr 1
  refine List.filter_congr fun a ha => ?_
  simp only [Function.comp_apply, hk]
  by_cases c : a.kind = .cap
  · simp only [c, decide_true, Bool.true_and]; exact decide_eq_decide.2 (h a ha c)
  · simp [c]
theorem capOrd_mx1 {B : ℕ} {Q : Box} {lam : Record} (hf : FootOk lam) (o : CapOrd B Q lam) : CapOrd B (bx1 Q) (rc1 lam) := by
  rw [capOrd_iff] at o ⊢
  intro T hT ht
  obtain ⟨h1, h2, h3⟩ := mem_all.1 hT
  have k := o ⟨T.f, T.j, 2 ^ T.j - 1 - T.k1, T.k2⟩ (mem_all.2 ⟨h1, by show 2 ^ T.j - 1 - T.k1 < 2 ^ T.j; omega, h3⟩) ht
  have e := caps_img (Q := Q) (Q' := bx1 Q) (lam := lam) (w := fun x => lam.wlo (-x.1, x.2)) (w' := fun x => lam.whi (-x.1, x.2)) (φ := ac1) (fun a => rfl) (T := ⟨T.f, T.j, 2 ^ T.j - 1 - T.k1, T.k2⟩) (T' := T) (fun a ha hk => by
    have m := mem_neg (o := Q.ph.o.1) (up := Q.ph.up1) (lo := Q.x1) (hi := Q.x1 + Q.L1) (j := T.j) (k := 2 ^ T.j - 1 - T.k1) (by omega) a.u.x.1
    rw [show 2 ^ T.j - 1 - (2 ^ T.j - 1 - T.k1) = T.k1 by omega] at m
    by_cases hc : a.f = T.f
    · have fo := hf a ha hk (by rw [hc]; exact ht)
      have e1 : (ac1 a).f = T.f := by rw [← hc] at ht ⊢; unfold ac1; cases h : a.f <;> rw [h] at ht <;> first | rfl | cases ht
      have e2 : (ac1 a).foot = (((-a.u.x.1 : ℤ) : ℝ), (a.u.x.2 : ℝ)) := by rw [← hc] at ht; unfold ac1; cases h : a.f <;> rw [h] at ht <;> first | (exact absurd ht (by decide)) | (simp [fo])
      rw [e2, fo]
      simp only [e1, hc, true_and]
      cases h : T.f <;> rw [h] at ht <;> first | (exact absurd ht (by decide)) | skip
      all_goals
        unfold Tile.region
        simp only [h, Set.mem_prod]
        refine and_congr ?_ Iff.rfl
        unfold ivl1
        rw [show (bx1 Q).x1 + ((bx1 Q).L1 : ℤ) = 1 - Q.x1 by show 1 - (Q.x1 + (Q.L1 : ℤ)) + (Q.L1 : ℤ) = _; ring]; exact m
    · refine iff_of_false (fun h => hc ?_) fun h => hc h.1
      have h' : fc1 a.f = T.f := h.1
      clear h; revert h' ht; clear * -; cases a.f <;> cases T.f <;> decide)
  show PreB ((capsOn (bx1 Q) ⟨_, _, lam.acts.map ac1⟩ T).map pr)
  rw [e, List.map_map]; exact k
theorem capOrd_mx2 {B : ℕ} {Q : Box} {lam : Record} (hf : FootOk lam) (o : CapOrd B Q lam) : CapOrd B (bx2 Q) (rc2 lam) := by
  rw [capOrd_iff] at o ⊢
  intro T hT ht
  obtain ⟨h1, h2, h3⟩ := mem_all.1 hT
  have k := o ⟨T.f, T.j, T.k1, 2 ^ T.j - 1 - T.k2⟩ (mem_all.2 ⟨h1, h2, by show 2 ^ T.j - 1 - T.k2 < 2 ^ T.j; omega⟩) ht
  have e := caps_img (Q := Q) (Q' := bx2 Q) (lam := lam) (w := fun x => lam.wlo (x.1, -x.2)) (w' := fun x => lam.whi (x.1, -x.2)) (φ := ac2) (fun a => rfl) (T := ⟨T.f, T.j, T.k1, 2 ^ T.j - 1 - T.k2⟩) (T' := T) (fun a ha hk => by
    have m := mem_neg (o := Q.ph.o.2) (up := Q.ph.up2) (lo := Q.x2) (hi := Q.x2 + Q.L2) (j := T.j) (k := 2 ^ T.j - 1 - T.k2) (by omega) a.u.x.2
    rw [show 2 ^ T.j - 1 - (2 ^ T.j - 1 - T.k2) = T.k2 by omega] at m
    by_cases hc : a.f = T.f
    · have fo := hf a ha hk (by rw [hc]; exact ht)
      have e1 : (ac2 a).f = T.f := by rw [← hc] at ht ⊢; unfold ac2; cases h : a.f <;> rw [h] at ht <;> first | rfl | cases ht
      have e2 : (ac2 a).foot = ((a.u.x.1 : ℝ), ((-a.u.x.2 : ℤ) : ℝ)) := by rw [← hc] at ht; unfold ac2; cases h : a.f <;> rw [h] at ht <;> first | (exact absurd ht (by decide)) | (simp [fo])
      rw [e2, fo]
      simp only [e1, hc, true_and]
      cases h : T.f <;> rw [h] at ht <;> first | (exact absurd ht (by decide)) | skip
      all_goals
        unfold Tile.region
        simp only [h, Set.mem_prod]
        refine and_congr Iff.rfl ?_
        unfold ivl2
        rw [show (bx2 Q).x2 + ((bx2 Q).L2 : ℤ) = 1 - Q.x2 by show 1 - (Q.x2 + (Q.L2 : ℤ)) + (Q.L2 : ℤ) = _; ring]; exact m
    · refine iff_of_false (fun h => hc ?_) fun h => hc h.1
      have h' : fc2 a.f = T.f := h.1
      clear h; revert h' ht; clear * -; cases a.f <;> cases T.f <;> decide)
  show PreB ((capsOn (bx2 Q) ⟨_, _, lam.acts.map ac2⟩ T).map pr)
  rw [e, List.map_map]; exact k
theorem fcr_fcr (f : Face) : fcr (fcr f) = f := by cases f <;> rfl
theorem capOrd_rev {B : ℕ} {Q : Box} {lam : Record} (o : CapOrd B Q lam) : CapOrd B (bxr Q) (rcr lam) := by
  rw [capOrd_iff] at o ⊢
  intro T hT ht
  have k := (o ⟨fcr T.f, T.j, T.k1, T.k2⟩ (mem_all.2 (by have := mem_all.1 hT; exact ⟨this.1, this.2.1, this.2.2⟩)) (by show (fcr T.f).temporal = true; cases h : T.f <;> rw [h] at ht <;> first | rfl | cases ht)).rev
  have e := caps_img (Q := Q) (Q' := bxr Q) (lam := lam) (w := lam.whi) (w' := lam.wlo) (φ := acr) (fun a => rfl) (T := ⟨fcr T.f, T.j, T.k1, T.k2⟩) (T' := T) (fun a ha hk => by
    have e1 : (acr a).f = T.f ↔ a.f = fcr T.f := by
      show fcr a.f = T.f ↔ _
      constructor
      · intro h; rw [← h, fcr_fcr]
      · intro h; rw [h, fcr_fcr]
    rw [e1]
    refine and_congr_right fun hc => ?_
    cases h : T.f <;> rw [h] at ht <;> first | (exact absurd ht (by decide)) | skip
    all_goals
      have e2 : (acr a).foot = a.foot := by rw [h] at hc; unfold acr; rw [show a.f = _ from hc]; rfl
      rw [e2]; unfold Tile.region; simp only [h, fcr]; exact Iff.rfl)
  show PreB ((capsOn (bxr Q) ⟨_, _, lam.acts.map acr⟩ T).map pr)
  rw [e, List.map_map]
  rw [List.map_map] at k
  convert k using 2
  funext a; simp [pr, acr, Unit1.dn]
end FH.R7
