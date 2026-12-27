/-
FH.QF_Cross: **the crossings of the seams** of a division into boxes of mesh cells (Lemma D.13.1, Theorem D.14 "Gluing"). On every elementary tile of a mesh plane that separates two boxes there is a standard port (letters `portLetters`), all on the
bond at the lower corner of the tile; nothing on mesh faces inside a box. `hv_face`: the half-actions on a face of a box are exactly these; `tl_sum`: on an elementary tile they are the port of the tile. No axioms, no `sorry`.
-/
import FH.QF_Grid
import FH.Q_OpA
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG
def ot (d : Fin 2) : Fin 2 := if d = 0 then 1 else 0
def mk2 (d : Fin 2) (a b : ℤ) : Site := if d = 0 then (a, b) else (b, a)
/-- the data -/
structure Cx (ι : Type) where
  I : Finset ι
  lo : ι → N3
  hi : ι → N3
  G : Gd
  fn : Fin 2 → ℕ → ℕ → ℕ → ℤ
  bt : Fin 2 → ℕ → ℕ → ℕ → Bool
variable {ι : Type}
/-- the cell belongs to the box -/
def Cx.InB (D : Cx ι) (i : ι) (c : N3) : Prop := ∀ k, D.lo i k ≤ c k ∧ c k < D.hi i k
/-- elementary tile: direction, mesh plane, elementary indices along the face -/
abbrev TT := Fin 2 × ℕ × ℕ × ℕ
/-- mesh cell at a tile, side `s` -/
def cS (R : ℕ) (τ : TT) (s : Fin 2) : N3 := if τ.1 = 0 then ![τ.2.1 - 1 + s, τ.2.2.1 / R, τ.2.2.2 / R] else ![τ.2.2.1 / R, τ.2.1 - 1 + s, τ.2.2.2 / R]
theorem cS_d (R : ℕ) (τ : TT) (s : Fin 2) : cS R τ s (dE τ.1) = τ.2.1 - 1 + s ∧ cS R τ s (dE (ot τ.1)) = τ.2.2.1 / R ∧ cS R τ s 2 = τ.2.2.2 / R := by
  rcases f2 τ.1 with h | h <;> unfold cS dE ot <;> rw [h] <;> simp
theorem all3 (d : Fin 2) (p : Fin 3 → Prop) : (∀ k, p k) ↔ p (dE d) ∧ p (dE (ot d)) ∧ p 2 := by
  have a : (∀ k, p k) ↔ p 0 ∧ p 1 ∧ p 2 := ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h k => by fin_cases k; exacts [h.1, h.2.1, h.2.2]⟩
  rw [a]
  rcases f2 d with rfl | rfl <;> simp only [dE, ot, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide)] <;> tauto
namespace Cx
variable (D : Cx ι)
def Sep (τ : TT) : Prop := (0 < τ.2.1 ∧ τ.2.1 < D.G.M ∧ τ.2.2.1 < D.G.N ∧ τ.2.2.2 < D.G.N) ∧ ∀ i ∈ D.I, ¬ (D.InB i (cS D.G.R τ 0) ∧ D.InB i (cS D.G.R τ 1))
abbrev TF := Fin 2 × Fin D.G.M × Fin D.G.N × Fin D.G.N
def tt (τ : D.TF) : TT := (τ.1, τ.2.1, τ.2.2.1, τ.2.2.2)
open Classical in
def lets (τ : TT) : List (Letter × Letter) := if D.Sep τ then portLetters (D.fn τ.1 τ.2.1 τ.2.2.1 τ.2.2.2) (D.bt τ.1 τ.2.1 τ.2.2.1 τ.2.2.2) true else []
abbrev K := Σ τ : D.TF, Fin (D.lets (D.tt τ)).length
def V (ph : Phase) (sd : ι → ℝ) (i : ι) : Box := D.G.bx ph (sd i) (D.lo i) (D.hi i)
def st (τ : TT) (s : Fin 2) : Site := mk2 τ.1 (D.G.X τ.1 (τ.2.1 * D.G.R) - 1 + s) (D.G.X (ot τ.1) τ.2.2.1)
def ev (τ : TT) (l : Letter × Letter) : FreeEvent := .move (D.st τ 0) (decide (τ.1 = 0)) l.1 l.2 l.2 l.1
def act (τ : TT) (l : Letter × Letter) (s : Fin 2) (t : ℝ) : Action := ⟨t, ⟨D.st τ s, (sw s l).1, (sw s l).2⟩, QG.Fc τ.1 s, faceFoot (QG.Fc τ.1 s) (D.st τ s) t, .half⟩
def lt (κ : D.K) : Letter × Letter := (D.lets (D.tt κ.1)).get κ.2
def slot (κ : D.K) : ℕ := 2 * κ.2 + κ.1.1
def evK (κ : D.K) : FreeEvent := D.ev (D.tt κ.1) (D.lt κ)
def aK (s : D.K → ℝ) (i : Fin 2) (κ : D.K) : Action := D.act (D.tt κ.1) (D.lt κ) i (s κ)
/-- the times are in the palette slots of their elementary intervals -/
structure Tim (Pal : Palette) (s : D.K → ℝ) : Prop where
  num : ∀ κ, D.slot κ < Pal.N
  fit : ∀ c < D.G.N, D.G.T c + Pal.lo Pal.N ≤ D.G.T (c + 1)
  s1 : ∀ κ, D.G.T κ.1.2.2.2 + Pal.lo (D.slot κ) ≤ s κ
  s2 : ∀ κ, s κ ≤ D.G.T κ.1.2.2.2 + Pal.lo (D.slot κ) + Pal.len
end Cx
variable {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {s : D.K → ℝ}
theorem Cx.sepK (κ : D.K) : D.Sep (D.tt κ.1) := by
  by_contra h; have := κ.2.2; have e : D.lets (D.tt κ.1) = [] := if_neg h
  have := (congrArg List.length e) ▸ κ.2.pos; simp at this
theorem Cx.ltm (κ : D.K) : D.lt κ ∈ portLetters (D.fn κ.1.1 κ.1.2.1 κ.1.2.2.1 κ.1.2.2.2) (D.bt κ.1.1 κ.1.2.1 κ.1.2.2.1 κ.1.2.2.2) true := by
  have h : D.lt κ ∈ D.lets (D.tt κ.1) := List.get_mem _ κ.2
  unfold Cx.lets at h; rw [if_pos (Cx.sepK κ)] at h; exact h
theorem Cx.Tim.mid (h : D.Tim Pal s) (κ : D.K) : D.G.T κ.1.2.2.2 + Pal.gap ≤ s κ ∧ s κ + Pal.gap ≤ D.G.T (κ.1.2.2.2 + 1) := by
  have := lo_ge Pal (D.slot κ); have a := lo_mono Pal (h.num κ); have b := h.s1 κ; have c := h.s2 κ; have d := h.fit _ κ.1.2.2.2.2
  constructor <;> linarith
theorem divR {b M R : ℕ} (hR : 0 < R) (h : b < M * R) : b / R < M ∧ b / R * R ≤ b ∧ b < (b / R + 1) * R :=
  ⟨(Nat.div_lt_iff_lt_mul hR).2 h, Nat.div_mul_le_self _ _, by have := Nat.lt_div_mul_add hR (a := b); rw [Nat.succ_mul]; exact this⟩
theorem PdE (d : Fin 2) (k : ℕ) : D.G.P (dE d) k = D.G.X d k := by rcases f2 d with rfl | rfl <;> rfl
/-- the site on side `i` of a tile, at a time of the elementary interval, is in the mesh cell `cS τ i` -/
theorem cell_st (hG : D.G.Ok Q ℓ) {τ : TT} (h : 0 < τ.2.1 ∧ τ.2.1 < D.G.M ∧ τ.2.2.1 < D.G.N ∧ τ.2.2.2 < D.G.N) {t : ℝ} (ht : D.G.T τ.2.2.2 ≤ t ∧ t < D.G.T (τ.2.2.2 + 1)) (i : Fin 2) :
    InC D.G (cS D.G.R τ i) (pt3 (D.st τ i) t) := by
  obtain ⟨p0, p1, b1, c1⟩ := h
  have hR := hG.R0
  obtain ⟨e1, e2, e3⟩ := cS_d D.G.R τ i
  have db := divR hR b1; have dc := divR hR c1
  have co : pt3 (D.st τ i) t (dE τ.1) = ((D.G.X τ.1 (τ.2.1 * D.G.R) - 1 + i : ℤ) : ℝ) ∧ pt3 (D.st τ i) t (dE (ot τ.1)) = (D.G.X (ot τ.1) τ.2.2.1 : ℝ) := by
    unfold Cx.st mk2; rcases f2 τ.1 with h | h <;> rw [h] <;> constructor <;> rfl
  refine (all3 τ.1 _).2 ⟨?_, ?_, ?_⟩
  · rw [e1, co.1, PdE, PdE]
    have q0 : D.G.X τ.1 ((τ.2.1 - 1) * D.G.R) < D.G.X τ.1 (τ.2.1 * D.G.R) := by have := hG.lt (dE τ.1) (show τ.2.1 - 1 < τ.2.1 by omega) p1.le; rw [PdE, PdE] at this; exact Int.cast_lt.1 this
    have q1 : D.G.X τ.1 (τ.2.1 * D.G.R) < D.G.X τ.1 ((τ.2.1 + 1) * D.G.R) := by have := hG.lt (dE τ.1) (show τ.2.1 < τ.2.1 + 1 by omega) p1; rw [PdE, PdE] at this; exact Int.cast_lt.1 this
    have r : τ.2.1 - 1 + 1 = τ.2.1 := by omega
    rcases f2 i with rfl | rfl
    · simp only [Fin.val_zero, Nat.cast_zero, add_zero, r]; exact ⟨by omega, Int.cast_le.2 (by omega), Int.cast_lt.2 (by omega)⟩
    · simp only [Fin.val_one, Nat.cast_one, r]; exact ⟨by omega, Int.cast_le.2 (by omega), Int.cast_lt.2 (by omega)⟩
  · rw [e2, co.2, ← PdE]
    exact ⟨db.1, (hG.gr _).mono db.2.1 b1.le, (hG.gr _).lt db.2.2 (mulR hG db.1)⟩
  · rw [e3]
    exact ⟨dc.1, ((hG.gr 2).mono dc.2.1 c1.le).trans ht.1, ht.2.trans_le ((hG.gr 2).mono dc.2.2 (mulR hG dc.1))⟩
theorem nbr_st (τ : TT) : nbr (D.st τ 0) (decide (τ.1 = 0)) = D.st τ 1 := by
  unfold nbr Cx.st mk2; rcases f2 τ.1 with h | h <;> rw [h] <;> simp
section fam
variable (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi)
include hG hF
theorem st_in {τ : TT} (h : 0 < τ.2.1 ∧ τ.2.1 < D.G.M ∧ τ.2.2.1 < D.G.N ∧ τ.2.2.2 < D.G.N) {t : ℝ} (ht : D.G.T τ.2.2.2 < t ∧ t < D.G.T (τ.2.2.2 + 1)) {i : ι} (hi : i ∈ D.I) (j : Fin 2) :
    (D.InB i (cS D.G.R τ j) ↔ D.st τ j ∈ (D.V ph sd i).sites ∧ (D.V ph sd i).t0 < t ∧ t < (D.V ph sd i).t1) ∧ (((D.V ph sd i).t0 < t ∧ t < (D.V ph sd i).t1) ↔ D.lo i 2 ≤ τ.2.2.2 / D.G.R ∧ τ.2.2.2 / D.G.R < D.hi i 2) := by
  have hc := cell_st hG h ⟨ht.1.le, ht.2⟩ j
  obtain ⟨a, b, c⟩ := in_bx (ph := ph) (s := sd i) hG (hF.lt i hi) hc
  have e3 := (cS_d D.G.R τ j).2.2
  have t1 : (D.V ph sd i).t0 < t ↔ (D.V ph sd i).t0 ≤ t := by
    refine ⟨le_of_lt, fun hh => ?_⟩
    have := b.1 hh; rw [e3] at this
    have q := (hG.gr 2).mono ((Nat.mul_le_mul_right D.G.R this).trans (Nat.div_mul_le_self _ _)) h.2.2.2.le
    exact lt_of_le_of_lt q ht.1
  have T2 : ((D.V ph sd i).t0 < t ∧ t < (D.V ph sd i).t1) ↔ D.lo i 2 ≤ τ.2.2.2 / D.G.R ∧ τ.2.2.2 / D.G.R < D.hi i 2 := by rw [t1, ← e3]; exact and_congr b c
  refine ⟨?_, T2⟩
  rw [T2, ← e3]; exact ⟨fun hh => ⟨a.2 ⟨hh 0, hh 1⟩, hh 2⟩, fun hh k => by have := a.1 hh.1; fin_cases k; exacts [this.1, this.2, hh.2]⟩
open Classical in
/-- **half-actions of a crossing on the boxes** -/
theorem hv1_x {τ : TT} (hS : D.Sep τ) (l : Letter × Letter) {t : ℝ} (ht : D.G.T τ.2.2.2 < t ∧ t < D.G.T (τ.2.2.2 + 1)) {i : ι} (hi : i ∈ D.I) :
    ((hv1 (D.V ph sd i) (t, D.ev τ l) : List Action) : Multiset Action) = ∑ j : Fin 2, if D.InB i (cS D.G.R τ j) then {D.act τ l j t} else 0 := by
  have fe : (if decide (τ.1 = 0) = true then Face.x1hi else Face.x2hi) = QG.Fc τ.1 0 ∧ (if decide (τ.1 = 0) = true then Face.x1lo else Face.x2lo) = QG.Fc τ.1 1 := by
    unfold QG.Fc; rcases f2 τ.1 with h | h <;> rw [h] <;> simp
  have s0 := (st_in hG hF (ph := ph) (sd := sd) hS.1 ht hi 0).1; have s1 := (st_in hG hF (ph := ph) (sd := sd) hS.1 ht hi 1).1
  have hn := hS.2 i hi
  unfold hv1 Cx.ev; dsimp only
  rw [nbr_st, Fin.sum_univ_two]
  by_cases hT : (D.V ph sd i).t0 < t ∧ t < (D.V ph sd i).t1
  · rw [if_pos hT]
    by_cases h0 : D.InB i (cS D.G.R τ 0)
    · have h1 : ¬ D.InB i (cS D.G.R τ 1) := fun h => hn ⟨h0, h⟩
      rw [if_pos ⟨(s0.1 h0).1, fun h => h1 (s1.2 ⟨h, hT⟩)⟩, if_pos h0, if_neg h1, fe.1, add_zero]; rfl
    · by_cases h1 : D.InB i (cS D.G.R τ 1)
      · rw [if_neg fun h => h0 (s0.2 ⟨h.1, hT⟩), if_pos ⟨fun h => h0 (s0.2 ⟨h, hT⟩), (s1.1 h1).1⟩, if_neg h0, if_pos h1, fe.2, zero_add]; rfl
      · rw [if_neg fun h => h0 (s0.2 ⟨h.1, hT⟩), if_neg fun h => h1 (s1.2 ⟨h.2, hT⟩), if_neg h0, if_neg h1]; rfl
  · rw [if_neg hT, if_neg fun h => hT (s0.1 h).2, if_neg fun h => hT (s1.1 h).2]; rfl
theorem cr_x {τ : TT} (hS : D.Sep τ) (l : Letter × Letter) {t : ℝ} (ht : D.G.T τ.2.2.2 < t ∧ t < D.G.T (τ.2.2.2 + 1)) : Cr D.I (D.V ph sd) t (D.ev τ l) := by
  intro i hi hin
  have a := hin.1 ⟨D.st τ 0, l.1, l.2⟩ (by simp [Cx.ev, FreeEvent.units])
  have b := hin.1 ⟨nbr (D.st τ 0) (decide (τ.1 = 0)), l.2, l.1⟩ (by simp [Cx.ev, FreeEvent.units])
  rw [nbr_st] at b
  exact hS.2 i hi ⟨(st_in hG hF hS.1 ht hi 0).1.2 ⟨a, hin.2⟩, (st_in hG hF hS.1 ht hi 1).1.2 ⟨b, hin.2⟩⟩
theorem st_Q {τ : TT} (h : 0 < τ.2.1 ∧ τ.2.1 < D.G.M ∧ τ.2.2.1 < D.G.N ∧ τ.2.2.2 < D.G.N) (j : Fin 2) : D.st τ j ∈ Q.sites := by
  have g := (hG.gr 2).gap _ h.2.2.2
  have ht : D.G.T τ.2.2.2 < (D.G.T τ.2.2.2 + D.G.T (τ.2.2.2 + 1)) / 2 ∧ (D.G.T τ.2.2.2 + D.G.T (τ.2.2.2 + 1)) / 2 < D.G.T (τ.2.2.2 + 1) := by
    have g : D.G.T τ.2.2.2 + ℓ ≤ D.G.T (τ.2.2.2 + 1) := g
    have := hG.l16; constructor <;> linarith
  have hc := cell_st hG h ⟨ht.1.le, ht.2⟩ j
  obtain ⟨i, ⟨hi, hh⟩, -⟩ := hF.un _ (mem_cel.2 fun k => (hc k).1)
  exact ((lay_of (ph := ph0) (sd := fun _ => 1) hG hF).D.sub i hi).1 ((st_in hG hF (ph := ph0) (sd := fun _ => 1) h ht hi j).1.1 hh).1
theorem ok_x (κ : D.K) : (D.evK κ).ok Q.sites := by
  have h := (Cx.sepK κ).1
  refine ⟨st_Q hG hF h 0, by rw [nbr_st]; exact st_Q hG hF h 1, ?_⟩
  have hl := Cx.ltm κ
  set l := D.lt κ; revert hl
  generalize D.bt κ.1.1 κ.1.2.1 κ.1.2.2.1 κ.1.2.2.2 = π
  intro hl
  unfold portLetters at hl
  rcases List.mem_append.1 hl with h | h
  · have := (List.mem_replicate.1 h).2; split_ifs at this <;> rw [this] <;> decide
  · cases π <;> simp at h; rcases h with h | h <;> rw [h] <;> decide
/-- a list of all crossings, in any order -/
def IsLx (D : Cx ι) (s : D.K → ℝ) (L : List Ev) : Prop := (L : Multiset Ev) = (Finset.univ : Finset D.K).val.map fun κ => (s κ, D.evK κ)
open Classical in
theorem hv_x (hT : D.Tim Pal s) {L : List Ev} (hL : IsLx D s L) {i : ι} (hi : i ∈ D.I) :
    ((hv (D.V ph sd i) L : List Action) : Multiset Action) = ∑ κ : D.K, ∑ j : Fin 2, if D.InB i (cS D.G.R (D.tt κ.1) j) then {D.aK s j κ} else 0 := by
  rw [hv_coe, hL, Multiset.bind_map]
  show Multiset.sum (Multiset.map _ _) = _
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun κ _ => ?_)
  have := hT.mid κ; have g := Pal.hgap
  exact hv1_x hG hF (Cx.sepK κ) (D.lt κ) ⟨by show D.G.T κ.1.2.2.2 < _; linarith, by show _ < D.G.T (κ.1.2.2.2 + 1); linarith⟩ hi
end fam
/-! ### faces -/
def pos (D : Cx ι) (κ : D.K) : ℝ := D.G.X (ot κ.1.1) κ.1.2.2.1
open Classical in
/-- crossings on the face `Fc d j` of the box `i` -/
def KK (D : Cx ι) (i : ι) (d j : Fin 2) : Finset D.K := Finset.univ.filter fun κ => κ.1.1 = d ∧ D.InB i (cS D.G.R (D.tt κ.1) j)
theorem foot_a (κ : D.K) (j : Fin 2) : (D.aK s j κ).foot = (pos D κ, s κ) := by
  unfold Cx.aK Cx.act pos; simp only [Cx.tt]
  unfold Cx.st mk2; simp only
  rcases f2 κ.1.1 with h | h <;> rw [h] <;> rcases f2 j with rfl | rfl <;> rfl
open Classical in
theorem hv_face (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) {L : List Ev} (hL : IsLx D s L) {i : ι} (hi : i ∈ D.I) (d j : Fin 2) (p : ℝ × ℝ → Prop) :
    ((hv (D.V ph sd i) L).filter (fun a => a.f = QG.Fc d j ∧ p a.foot) : Multiset Action) = ∑ κ ∈ (KK D i d j).filter fun κ => p (pos D κ, s κ), {D.aK s j κ} := by
  rw [← Multiset.filter_coe, hv_x hG hF hT hL hi, filter_sum, Finset.sum_filter, KK, Finset.sum_filter]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [filter_sum]
  have f : ∀ j', (D.aK s j' κ).f = QG.Fc κ.1.1 j' := fun _ => rfl
  by_cases hd : κ.1.1 = d
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · by_cases hc : D.InB i (cS D.G.R (D.tt κ.1) j)
      · rw [if_pos hc, if_pos ⟨hd, hc⟩, Multiset.filter_singleton, foot_a, f, hd]; simp only [true_and]; split_ifs <;> rfl
      · rw [if_neg hc, if_neg fun h => hc h.2]; rfl
    · intro j' _ hne
      split_ifs with hc
      · rw [Multiset.filter_singleton, if_neg fun h => hne ?_]; · rfl
        have := h.1; rw [f] at this; exact (Fc_inj this).2
      · rfl
  · rw [if_neg fun h => hd h.1]
    refine Finset.sum_eq_zero fun j' _ => ?_
    split_ifs with hc
    · rw [Multiset.filter_singleton, if_neg fun h => hd ?_]; · rfl
      have := h.1; rw [f] at this; exact (Fc_inj this).1
    · rfl
/-- plane of the face `Fc d j` -/
def fp (D : Cx ι) (i : ι) (d j : Fin 2) : ℕ := if j = 0 then D.hi i (dE d) else D.lo i (dE d)
theorem KK_p {i : ι} (hi : i ∈ D.I) {d j : Fin 2} {κ : D.K} (h : κ ∈ KK D i d j) : (κ.1.2.1 : ℕ) = fp D i d j := by
  classical
  replace h := (Finset.mem_filter.1 h).2; obtain ⟨rfl, h⟩ := h
  have hS := Cx.sepK κ
  have hn := hS.2 i hi
  have hp := hS.1.1
  obtain ⟨a0, b0, c0⟩ := cS_d D.G.R (D.tt κ.1) 0; obtain ⟨a1, b1, c1⟩ := cS_d D.G.R (D.tt κ.1) 1
  unfold Cx.InB at hn h
  rw [all3 κ.1.1, all3 κ.1.1] at hn; rw [all3 κ.1.1] at h
  simp only [Cx.tt] at a0 b0 c0 a1 b1 c1 hn h hp
  rw [a0, b0, c0, a1, b1, c1] at hn
  unfold fp
  rcases f2 j with rfl | rfl
  · rw [a0, b0, c0] at h; rw [if_pos rfl]
    simp only [Fin.val_zero, Fin.val_one, add_zero] at h hn
    by_contra hne; exact hn ⟨h, ⟨by omega, by omega⟩, h.2⟩
  · rw [a1, b1, c1] at h; rw [if_neg (by decide)]
    simp only [Fin.val_zero, Fin.val_one, add_zero] at h hn
    by_contra hne; exact hn ⟨⟨⟨by omega, by omega⟩, h.2⟩, h⟩
/-- elementary planes of a box -/
def Ap (D : Cx ι) (i : ι) (k : Fin 3) (b : ℕ) : ℝ := D.G.P k (D.lo i k * D.G.R + b)
def nn (D : Cx ι) (i : ι) (k : Fin 3) : ℕ := (D.hi i k - D.lo i k) * D.G.R
theorem nn_e {i : ι} {k : Fin 3} (h : D.lo i k < D.hi i k) : D.lo i k * D.G.R + nn D i k = D.hi i k * D.G.R := by
  unfold nn; rw [← Nat.add_mul]; congr 1; omega
theorem Ap_g (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) {i : ι} (hi : i ∈ D.I) (k : Fin 3) : Gr (Ap D i k) (nn D i k) ℓ :=
  ⟨(hG.gr k).pos, fun b hb => (hG.gr k).gap _ (by have h := hF.lt i hi k; have := nn_e (D := D) h.1; have := mulR hG h.2; omega)⟩
/-- index ranges -/
theorem rng {R lo hi b : ℕ} (hR : 0 < R) : (lo ≤ b / R ∧ b / R < hi) ↔ lo * R ≤ b ∧ b < hi * R := by
  rw [Nat.le_div_iff_mul_le hR, Nat.div_lt_iff_lt_mul hR]
theorem KK_in (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) {i : ι} (hi : i ∈ D.I) {d j : Fin 2} {κ : D.K} (h : κ ∈ KK D i d j) :
    (Ap D i (dE (ot d)) 0 ≤ pos D κ ∧ pos D κ < Ap D i (dE (ot d)) (nn D i (dE (ot d)))) ∧ Ap D i 2 0 ≤ s κ ∧ s κ < Ap D i 2 (nn D i 2) := by
  classical
  replace h := (Finset.mem_filter.1 h).2; obtain ⟨rfl, h⟩ := h
  obtain ⟨-, b0, c0⟩ := cS_d D.G.R (D.tt κ.1) j
  have h1 := h (dE (ot κ.1.1)); have h2 := h 2
  simp only [Cx.tt] at b0 c0 h1 h2
  rw [b0, rng hG.R0] at h1; rw [c0, rng hG.R0] at h2
  have l := hF.lt i hi
  have m := hT.mid κ; have g := Pal.hgap
  unfold Ap pos; rw [nn_e (l _).1, nn_e (l _).1, ← PdE]
  exact ⟨⟨(hG.gr _).mono h1.1 κ.1.2.2.1.2.le, (hG.gr _).lt h1.2 (mulR hG (l _).2)⟩, ((hG.gr 2).mono h2.1 κ.1.2.2.2.2.le).trans (by show D.G.T _ ≤ _; linarith),
    lt_of_lt_of_le (by show _ < D.G.T (κ.1.2.2.2 + 1); linarith) ((hG.gr 2).mono h2.2 (mulR hG (l _).2))⟩
/-- the mesh plane of the face is inside the box `Q` -/
def Inn (D : Cx ι) (i : ι) (d j : Fin 2) : Prop := 0 < fp D i d j ∧ fp D i d j < D.G.M
theorem sep_f (hF : Fam D.I D.G.M D.lo D.hi) (hG : D.G.Ok Q ℓ) {i : ι} (hi : i ∈ D.I) {d j : Fin 2} (hp : Inn D i d j) {b c : ℕ} (hb : b < nn D i (dE (ot d))) (hc : c < nn D i 2) :
    D.Sep (d, fp D i d j, D.lo i (dE (ot d)) * D.G.R + b, D.lo i 2 * D.G.R + c) ∧ D.InB i (cS D.G.R (d, fp D i d j, D.lo i (dE (ot d)) * D.G.R + b, D.lo i 2 * D.G.R + c) j) := by
  set τ : TT := (d, fp D i d j, D.lo i (dE (ot d)) * D.G.R + b, D.lo i 2 * D.G.R + c) with hτ
  have l := hF.lt i hi
  have e1 := nn_e (D := D) (l (dE (ot d))).1; have e2 := nn_e (D := D) (l 2).1
  have q1 : D.lo i (dE (ot d)) ≤ τ.2.2.1 / D.G.R ∧ τ.2.2.1 / D.G.R < D.hi i (dE (ot d)) := (rng hG.R0).2 (by simp only [hτ]; omega)
  have q2 : D.lo i 2 ≤ τ.2.2.2 / D.G.R ∧ τ.2.2.2 / D.G.R < D.hi i 2 := (rng hG.R0).2 (by simp only [hτ]; omega)
  have hI : D.InB i (cS D.G.R τ j) := by
    obtain ⟨a, b', c'⟩ := cS_d D.G.R τ j
    refine (all3 d _).2 ⟨?_, ?_, ?_⟩
    · rw [show dE d = dE τ.1 from rfl, a]; have := (l (dE d)).1; have h := hp.1
      show D.lo i (dE d) ≤ fp D i d j - 1 + j ∧ fp D i d j - 1 + j < D.hi i (dE d)
      unfold fp at h ⊢; rcases f2 j with rfl | rfl
      · rw [if_pos rfl] at h ⊢; simp only [Fin.val_zero]; omega
      · rw [if_neg (by decide)] at h ⊢; simp only [Fin.val_one]; omega
    · rw [show dE (ot d) = dE (ot τ.1) from rfl, b']; exact q1
    · rw [c']; exact q2
  have m1 := mulR hG (l (dE (ot d))).2; have m2 := mulR hG (l 2).2
  refine ⟨⟨⟨hp.1, hp.2, by show D.lo i (dE (ot d)) * D.G.R + b < _; omega, by show D.lo i 2 * D.G.R + c < _; omega⟩, fun i' hi' h => ?_⟩, hI⟩
  have : i' = i := (hF.un (cS D.G.R τ j) (mem_cel.2 fun k => (hI k).2.trans_le (l k).2)).unique ⟨hi', by rcases f2 j with e | e <;> rw [e]; exacts [h.1, h.2]⟩ ⟨hi, hI⟩
  subst this
  have h0 := h.1 (dE d); have h1 := h.2 (dE d)
  rw [show dE d = dE τ.1 from rfl, (cS_d _ _ _).1] at h0 h1
  have h0 : D.lo i' (dE d) ≤ fp D i' d j - 1 + (0 : Fin 2) ∧ fp D i' d j - 1 + (0 : Fin 2) < D.hi i' (dE d) := h0
  have h1 : D.lo i' (dE d) ≤ fp D i' d j - 1 + (1 : Fin 2) ∧ fp D i' d j - 1 + (1 : Fin 2) < D.hi i' (dE d) := h1
  have hp := hp.1
  unfold fp at h0 h1 hp
  rcases f2 j with rfl | rfl
  · rw [if_pos rfl] at h0 h1 hp; simp only [Fin.val_zero, Fin.val_one] at h0 h1; omega
  · rw [if_neg (by decide)] at h0 h1 hp; simp only [Fin.val_zero, Fin.val_one] at h0 h1; omega
open Classical in
/-- **the crossings on an elementary tile of an internal face are the letters of its port** -/
theorem tl_sum (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hT : D.Tim Pal s) {i : ι} (hi : i ∈ D.I) {d j : Fin 2} (hp : Inn D i d j) {b c : ℕ} (hb : b < nn D i (dE (ot d))) (hc : c < nn D i 2)
    {A : Type*} [AddCommMonoid A] (w : D.K → A) (g : Letter × Letter → A) (hw : ∀ κ, w κ = g (D.lt κ)) :
    ∑ κ ∈ tl (KK D i d j) (pos D) s (Ap D i (dE (ot d))) (Ap D i 2) b c, w κ =
      ((portLetters (D.fn d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) (D.bt d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) true).map g).sum := by
  obtain ⟨hS, hI⟩ := sep_f hF hG hi hp hb hc
  let τ : D.TF := (d, ⟨_, hS.1.2.1⟩, ⟨_, hS.1.2.2.1⟩, ⟨_, hS.1.2.2.2⟩)
  have e : tl (KK D i d j) (pos D) s (Ap D i (dE (ot d))) (Ap D i 2) b c = Finset.univ.image fun r : Fin (D.lets (D.tt τ)).length => (⟨τ, r⟩ : D.K) := by
    ext κ
    simp only [tl, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    have l := hF.lt i hi
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hpk := KK_p hi h1
      obtain ⟨-, hd, h4⟩ := Finset.mem_filter.1 h1
      have m := hT.mid κ; have gg := Pal.hgap
      have m1 := mulR hG (l (dE (ot d))).2; have m2 := mulR hG (l 2).2
      have e1 := nn_e (D := D) (l (dE (ot d))).1; have e2 := nn_e (D := D) (l 2).1
      have h2' : D.G.P (dE (ot d)) (D.lo i (dE (ot d)) * D.G.R + b) ≤ D.G.P (dE (ot d)) κ.1.2.2.1 ∧ D.G.P (dE (ot d)) κ.1.2.2.1 < D.G.P (dE (ot d)) (D.lo i (dE (ot d)) * D.G.R + b + 1) := by
        have : pos D κ = D.G.P (dE (ot d)) κ.1.2.2.1 := by rw [PdE]; unfold pos; rw [hd]
        rw [this] at h2; exact h2
      have g1 := (hG.gr (dE (ot d))).uniq (show D.lo i (dE (ot d)) * D.G.R + b < D.G.N by omega) κ.1.2.2.1.2 h2' ⟨le_rfl, (hG.gr _).lt (Nat.lt_succ_self _) κ.1.2.2.1.2⟩
      have g2 := (hG.gr 2).uniq (show D.lo i 2 * D.G.R + c < D.G.N by omega) κ.1.2.2.2.2 h3 ⟨show D.G.T _ ≤ _ by linarith, show _ < D.G.T (_ + 1) by linarith⟩
      have : κ.1 = τ := Prod.ext hd (Prod.ext (Fin.ext hpk) (Prod.ext (Fin.ext g1.symm) (Fin.ext g2.symm)))
      obtain ⟨κ1, κ2⟩ := κ; simp only at this; subst this; exact ⟨κ2, rfl⟩
    · rintro ⟨r, rfl⟩
      have m := hT.mid ⟨τ, r⟩; have gg := Pal.hgap
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hI⟩, ?_, ?_⟩
      · have : pos D ⟨τ, r⟩ = Ap D i (dE (ot d)) b := by unfold Ap; rw [PdE]; rfl
        rw [this]; exact ⟨le_rfl, (Ap_g hG hF hi _).lt (Nat.lt_succ_self _) hb⟩
      · exact ⟨(le_add_of_nonneg_right gg.le).trans m.1, (lt_add_of_pos_right _ gg).trans_le m.2⟩
  rw [e, Finset.sum_image fun a _ b _ h => by simpa using h]
  have e2 : D.lets (D.tt τ) = portLetters (D.fn d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) (D.bt d (fp D i d j) (D.lo i (dE (ot d)) * D.G.R + b) (D.lo i 2 * D.G.R + c)) true := if_pos hS
  rw [← e2, ← sum_get]; exact Finset.sum_congr rfl fun r _ => hw _
end FH.QF
#print axioms FH.QF.hv_face
#print axioms FH.QF.tl_sum
