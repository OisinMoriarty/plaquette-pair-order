/-
FH.R3_PotOk: the structures on potentials (`PotOk`, `FH.PotOkM`, `FHG.PotOkM`, `FH.U.PotOkM`, `FHGR.U.PotOkM`, `Shape`, `PotSym`) and on prefixes (`PrefS`, `C11preS`) have nonzero members:
the potential `pot` of FH.R3_Pot, which reads the word, the actions in one cell and a station. No axioms, no `sorry`.
-/
import FH.R3_Pot
import FH.W_C10
import FH.U_FStmt
open MeasureTheory
noncomputable section
namespace FH.R3
open FH Letter

/-- translation of the sites -/
def eAdd (a : Site) : Site ≃ Site := ⟨fun x => (x.1 + a.1, x.2 + a.2), fun x => (x.1 - a.1, x.2 - a.2), fun x => by simp, fun x => by simp⟩
/-- reflection of the sites -/
def eRef (ax : Bool) : Site ≃ Site := ⟨reflSite ax, reflSite ax, fun x => by cases ax <;> simp [reflSite], fun x => by cases ax <;> simp [reflSite]⟩
theorem shift_eq (a : Site) (j : ℤ) (h : History) : h.shift a j = hmap (eAdd a) j h := rfl
theorem refl_eq (ax : Bool) (h : History) : h.refl ax = hmap (eRef ax) 0 h := by
  unfold History.refl hmap
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [tmap, Int.cast_zero, add_zero]; rfl
theorem pot_periods (c : ℝ) (a : Site) (j : ℤ) (X h m) : pot c (shiftCells a j X) (h.shift a j) (m.map fun p => ((p.1.1 + a.1, p.1.2 + a.2), p.2 + j)) = pot c X h m := pot_map c (eAdd a) j X h m
theorem pot_refl (c : ℝ) (ax : Bool) (X h m) : pot c (X.image fun z => (reflSite ax z.1, z.2)) (h.refl ax) (m.map fun p => (reflSite ax p.1, p.2)) = pot c X h m := by
  have := pot_map c (eRef ax) 0 X h m
  rw [refl_eq]
  simpa only [Int.cast_zero, add_zero] using this

/-- the size (A1) -/
theorem pot_norm {c ε₀ : ℝ} (hc : 0 ≤ c) (h : 192 * c ≤ ε₀) : ∃ β : Finset Cell → ℝ, (∀ X h m, |pot c X h m| ≤ β X) ∧
    ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ ε₀ :=
  ⟨bet c, pot_le hc, fun z S hS => (bet_sum hc z S hS).trans h⟩

section
open Classical
theorem pot_reads' (c : ℝ) (X h h' m m') (hs : AgreeOn X h h') (hm : m.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) = m'.filter fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) :
    pot c X h m = pot c X h' m' := by
  refine pot_reads c X h h' m m' hs ?_
  convert hm using 1
end
theorem pot_empty {c : ℝ} (hc : 0 ≤ c) (h m) : pot c ∅ h m = 0 := pot_supp hc (fun h => supp_ne h rfl) h m
theorem pot_conn {c : ℝ} (hc : 0 ≤ c) (X) (hX : ¬ B.Conn X) (h m) : pot c X h m = 0 := pot_supp hc (fun h => hX (supp_conn h)) h m

/-- **`FH.PotOkM` has a nonzero member** -/
theorem potOkM {c ε₀ : ℝ} (hc : 0 ≤ c) (h : 192 * c ≤ ε₀) (h1 : ε₀ ≤ 1) : FH.PotOkM ε₀ (pot c) where
  reads := pot_reads' c
  norm := pot_norm hc h
  small := h1
  periods a j X h m _ _ := pot_periods c a j X h m
  rev X h m hs := pot_rev c X h m hs
  refl ax X h m := pot_refl c ax X h m
  nopin := pot_nopin c
  meas X w m n us := pot_meas c X w m n us
/-- **`FHG.PotOkM`** -/
theorem potOkM_G {c ε₀ : ℝ} (hc : 0 ≤ c) (h : 192 * c ≤ ε₀) (h1 : ε₀ ≤ 1) : FHG.PotOkM ε₀ (pot c) where
  reads := pot_reads' c
  norm := pot_norm hc h
  small := h1
  periods a j X h m _ _ := pot_periods c a j X h m
  rev X h m hs := pot_rev c X h m hs
  refl ax X h m := pot_refl c ax X h m
  nopin := pot_nopin c
  meas X w m n us := pot_meas c X w m n us
/-- **`FH.U.PotOkM`** -/
theorem potOkM_U {c ε₀ : ℝ} (hc : 0 ≤ c) (h : 192 * c ≤ ε₀) (h1 : ε₀ ≤ 1) : FH.U.PotOkM ε₀ (pot c) := ⟨potOkM hc h h1, pot_empty hc, pot_conn hc⟩
/-- **`FHGR.U.PotOkM`** -/
theorem potOkM_GU {c ε₀ : ℝ} (hc : 0 ≤ c) (h : 192 * c ≤ ε₀) (h1 : ε₀ ≤ 1) : FHGR.U.PotOkM ε₀ (pot c) := ⟨potOkM_G hc h h1, pot_empty hc, pot_conn hc⟩
/-- **`Shape`** -/
theorem shape {c : ℝ} (hc : 0 ≤ c) : FHGR.U.W.Shape (pot c) :=
  ⟨pot_reads' c, fun a j X h m _ _ => pot_periods c a j X h m, fun X h m hs => pot_rev c X h m hs, fun ax X h m => pot_refl c ax X h m, pot_nopin c, fun X w m n us => pot_meas c X w m n us,
    pot_empty hc, pot_conn hc⟩
theorem shape_zero : FHGR.U.W.Shape fun _ _ _ => 0 := by
  constructor <;> intros <;> first | rfl | exact measurable_const
/-- **`PotOk`** (Part D, no markers) -/
theorem potOk {P : Params} {c : ℝ} (hc : 0 ≤ c) (h : 192 * c ≤ P.ε₀) (h1 : P.ε₀ ≤ 1) : PotOk P (fun X h => pot c X h []) where
  reads X h h' hs := pot_reads' c X h h' [] [] hs rfl
  norm := ⟨bet c, fun X h => pot_le hc X h [], fun z S hS => (bet_sum hc z S hS).trans h⟩
  small := h1
  periods a j X h _ _ := pot_periods c a j X h []
  rev X h hs := pot_rev c X h [] hs
  nopin X h hp := pot_nopin c X h [] hp
/-- **`PotSym`** (l. 562); a potential without markers -/
theorem potSym (c : ℝ) : B.PotSym (fun X h _ => pot c X h []) := ⟨fun X h _ hs => pot_rev c X h [] hs, fun ax X h _ => pot_refl c ax X h []⟩

/-- the members are not zero: they read the word -/
theorem pot_ne {c : ℝ} (hc : 0 < c) (z : Cell) : pot c {z} ⟨fun _ => .e, []⟩ [] ≠ pot c {z} ⟨fun _ => .d, []⟩ [] := by rw [pot_cell, pot_cell_d]; exact hc.ne'

/-! ## Prefixes -/
/-- `M` with a prefix that is zero at stage 0 and `pot (ε₀/192)` at every later stage -/
def withPot (M : FHG.Model) : FHG.Model := { M with pref := fun _ q _ j _ _ => if j = 0 then fun _ _ _ => 0 else pot (q.ε₀ / 192) }
/-- **`PrefS` holds for a model whose prefix is not zero** -/
theorem prefS_withPot [FHGR.U.Item3] (M : FHG.Model) : FHGR.U.W.PrefS (withPot M) := by
  intro F _ _
  refine ⟨⟨0, fun _ _ _ _ => 0, 1, one_pos⟩, fun q hq μ D _ _ => ⟨fun X h mk => by simp [withPot], fun J _ => ?_⟩⟩
  unfold withPot; simp only
  split_ifs
  · exact shape_zero
  · exact shape (div_nonneg hq.e0.1.le (by norm_num))
/-- **and so does the conclusion of `C11preS`** (C.11(c) with (A1)) -/
theorem c11pre_withPot (M : FHG.Model) {F : FHG.Fix3} {q : FHG.Par} (h0 : 0 ≤ q.ε₀) (h1 : q.ε₀ ≤ 1) (μ : ℝ) {J : ℕ} (hJ : J ≠ 0) :
    FHGR.U.PotOkM q.ε₀ ((withPot M).pref F q μ J FHG.Fld.zero 0) ∧ (withPot M).pref F q μ J FHG.Fld.zero 0 = pot (q.ε₀ / 192) := by
  have e : (withPot M).pref F q μ J FHG.Fld.zero 0 = pot (q.ε₀ / 192) := by simp [withPot, hJ]
  exact ⟨by rw [e]; exact potOkM_GU (by positivity) (by linarith) h1, e⟩

#print axioms potOkM
#print axioms potOkM_GU
#print axioms potOk
#print axioms prefS_withPot
#print axioms c11pre_withPot
#print axioms pot_ne
end FH.R3
