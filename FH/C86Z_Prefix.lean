/-
H.8(a). The physical prefTB, including both guards and the actual
refined-hull sum. The source and its shift are finite, the labels are
distinct by slot and may coincide as probe coordinates.
-/
import FH.C86Z_Value

noncomputable section
namespace FH.C86Z.Physical
open Classical MeasureTheory FH.C FH.W13 FH.PA FH.PB FH.R6 FH.HI FH.AR
open FHG hiding Fld C17

variable {D : Local} (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ)
  (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ)
  (τ : ℝ → (Ysy b q.ε hor d).V → E → ℂ) (k : ℕ) (p : Coord T (Pl d) E → ℂ)

def origin (hor : Bool) : FHG.Fld := {hor := hor}

theorem cx_origin : FH.W.cx (origin hor) = 0 := by
  funext i
  fin_cases i <;> simp [FH.W.cx,origin]

def prefJet (X : Finset Cell) (h : FH.History) (mk : FHG.Marks) : Jet (Coord T (Pl d) E) :=
  if pinIn X h then 0 else if fits d J X then
    valJet b cst F q μ m hor d J r ρ τ k p (img d J X)
      (Shw (FH.shiftCells (sA d X) (sT J X) X) (h.shift (sA d X) (sT J X)))
      (R6.mrX d J (FH.shiftCells (sA d X) (sT J X) X) (R6.mkS (sA d X) (sT J X) mk))
  else 0

theorem project_pref (X h mk) :
    (Jet.zeroProbe (prefJet b cst F q μ m hor d J r ρ τ k 0 X h mk)).re =
      R6.prefTB D b cst F q μ m d J k (origin hor) 0 X h mk := by
  unfold prefJet R6.prefTB
  rw [cx_origin]
  simp only [true_and]
  split
  · simp
  split
  · exact project_val b cst F q μ m hor d J r ρ τ k _ _ _
  · simp

variable {b cst F q μ m hor d J r ρ τ k p}

theorem fixed_pref (hD : D.Good)
    (hi : Ready b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ r ρ τ (cq cst F q) q.R₀ k p)
    (w : T → ℂ) (X h mk) :
    Fixed density w (prefJet b cst F q μ m hor d J r ρ τ k p X h mk)
      (prefJet b cst F q μ m hor d J r ρ τ k (translate density p w) X h mk) := by
  unfold prefJet
  split
  · exact Ward.zero _ _ 0
  split
  · exact fixed_val hD hi w _ _ _
  · exact Ward.zero _ _ 0

theorem H8a_pref (hD : D.Good)
    (g : ScalarPrefix (init b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ)
      (cq cst F q) q.R₀ k 0)
    (hm : PrefixMoments (inside (Pm' D F q μ m) hor d J r ρ 0) (cq cst F q) q.R₀
      (primaryJ b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ r τ 0) k)
    (w : T → ℂ) (X h mk) :
    let A := prefJet b cst F q μ m hor d J r ρ τ k 0 X h mk
    prefJet b cst F q μ m hor d J r ρ τ k (translate density 0 w) X h mk = A ∧
    ∀ (t : T) (S : Finset (Fin 4)) (a : Fin 4 → Coord T (Pl d) E) (i : Fin 4), i ∈ S →
      ∑ x, A (fun j => if j ∈ S then some (if j = i then density t x else a j) else none) = 0 := by
  have hl := fixed_pref hD (ready_zero g hm) w X h mk
  exact ⟨hl.eq, fun t => (hl.leg t).subset⟩

#print axioms cx_origin
#print axioms project_pref
#print axioms fixed_pref
#print axioms H8a_pref
end FH.C86Z.Physical
