/-
  Conversion of mesh totals to full-tile flux in Operation B. The time
  coordinate includes the density times the number of sites. This offset
  is used consistently on both the outer and the inner wall.
-/
import FH.SH_BOuter
noncomputable section
namespace FH.QG.SH.B
open FH FH.QF FH.KG FH.Fin Finset
variable {k m : ℕ} {Q : Box} {P : Params} {Pal : Palette} {lam : Record}
    {a ω : ℝ} {v : V3_D} {i j : ℕ}

/-- The integral target before subtracting the temporal background. -/
def aim (P : Params) (m : ℕ) (a : ℝ) (v : V3_D) (d : Fin 3) : ℝ :=
  a * v d * (m : ℝ)^2 + if d = 2 then P.ν * (m : ℝ)^2 else 0

namespace Outer
local notation "G" => (coarse Q (2 ^ k) m)
theorem x1 (h : Outer P Q k m) (hi : i ≤ 2 ^ k) :
    xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) k i = (G).X 0 (i * (G).R) := by
  rw [h.cv.1, h.x, xexact _ _ _ h.lat.1 h.dv k k le_rfl i hi]
  simp [coarse]
theorem x2 (h : Outer P Q k m) (hi : i ≤ 2 ^ k) :
    xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) k i = (G).X 1 (i * (G).R) := by
  rw [h.cv.2, h.y, xexact _ _ _ h.lat.2.1 h.dv k k le_rfl i hi]
  simp [coarse]
theorem time (h : Outer P Q k m) (i : ℕ) :
    tplane Q k i = (G).T (i * (G).R) := by
  rw [tplane, h.t]
  simp only [coarse, mul_one]
  field_simp

theorem on (h : Outer P Q k m) (lam : Record) (d z : Fin 2) (hi : i < 2 ^ k) (_hj : j < 2 ^ k) :
    onTile Q lam ⟨QG.Fc d z, k, i, j⟩ = mA G lam d z i j := by
  classical
  have e1 (b : ℕ) (hb : b ≤ 2 ^ k) : pl1 Q (QG.Fc d z) k b = (G).P (dE (ot d)) (b * (G).R) := by
    rcases f2 d with rfl | rfl <;> rcases f2 z with rfl | rfl
    all_goals first | exact congrArg (Int.cast : ℤ → ℝ) (h.x2 hb) | exact congrArg (Int.cast : ℤ → ℝ) (h.x1 hb)
  have e2 (b : ℕ) : pl2 Q (QG.Fc d z) k b = (G).T (b * (G).R) := by
    rcases f2 d with rfl | rfl <;> rcases f2 z with rfl | rfl <;> exact h.time b
  simp only [onTile, mA, region_eq, Set.mem_prod, Set.mem_Ico, e1 _ hi.le, e1 _ hi, e2]
theorem sites (h : Outer P Q k m) {f : Face} (hf : f.temporal = true) (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    (⟨f, k, i, j⟩ : Tile).sites Q = mS G i j := by
  rw [site_rc, mS_rc h.ok hi hj]
  have e1 (b : ℕ) (hb : b ≤ 2 ^ k) : pl1 Q f k b = (G).P 0 (b * (G).R) := by
    cases f <;> simp [Face.temporal] at hf <;> exact congrArg (Int.cast : ℤ → ℝ) (h.x1 hb)
  have e2 (b : ℕ) (hb : b ≤ 2 ^ k) : pl2 Q f k b = (G).P 1 (b * (G).R) := by
    cases f <;> simp [Face.temporal] at hf <;> exact congrArg (Int.cast : ℤ → ℝ) (h.x2 hb)
  rw [e1 _ hi.le, e1 _ hi, e2 _ hj.le, e2 _ hj]
theorem nsites (h : Outer P Q k m) (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    ((mS G i j).card : ℝ) = (m : ℝ)^2 := by
  rw [mS_card h.ok hi hj]
  simp [coarse]; ring
theorem empty (hr : StdPorts Pal P Q lam) {T : Tile} (hf : T.f.temporal = true) :
    onTile Q lam T = [] := by
  classical
  refine List.filter_eq_nil_iff.2 fun b hb => ?_
  rw [decide_eq_true_eq]
  intro h
  have hl := ((hr.wf b hb).2.2.2.1 (hr.half b hb)).1
  rw [h.1, hf] at hl
  contradiction
theorem lat_err (h : Outer P Q k m) (hr : PortsB Pal P a ω k v Q lam)
    (d z : Fin 2) (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    |((-(sg z • sumDn (mA G lam d z i j)) : ℤ) : ℝ) - aim P m a v (dE d)| ≤ 4 + ω * a * (m : ℝ)^2 := by
  have er := h.outer_error hr (T := ⟨QG.Fc d z, k, i, j⟩) (mem_tilesAt_D.2 ⟨rfl, hi, hj⟩)
  rw [flux_lat P Q lam (Fc_lat d z), h.on lam d z hi hj] at er
  rw [aim, if_neg (dF_dE d).2, add_zero]
  rcases f2 z with rfl | rfl
  · have e : (QG.Fc d 0).dot v = v (dE d) := by rcases f2 d with rfl | rfl <;> rfl
    simp only [show sg 0 = 1 from rfl, one_smul, Int.cast_neg]
    simpa only [e] using er
  · have e : (QG.Fc d 1).dot v = -v (dE d) := by rcases f2 d with rfl | rfl <;> rfl
    simp only [show sg 1 = -1 from rfl, neg_smul, one_smul, neg_neg]
    simp only [e] at er
    rw [← abs_neg]
    refine le_trans (le_of_eq ?_) er; congr 1; ring

theorem bd_err (h : Outer P Q k m) (hr : PortsB Pal P a ω k v Q lam)
    (d : Fin 3) (u : N3) (hu : ∀ j ≠ d, u j < 2 ^ k) (hd : u d = 0 ∨ u d = 2 ^ k) :
    |((Bd Letter.n G lam d u : ℤ) : ℝ) - aim P m a v d| ≤ 4 + ω * a * (m : ℝ)^2 := by
  by_cases h2 : d = 2
  · subst d
    have h0 := hu 0 (by decide)
    have h1 := hu 1 (by decide)
    rw [Bd, if_pos rfl, aim, if_pos rfl]
    by_cases ht : u 2 = 0
    · have er := h.outer_error hr (T := ⟨.tlo, k, u 0, u 1⟩) (mem_tilesAt_D.2 ⟨rfl, h0, h1⟩)
      simp only [flux, empty hr.std (T := ⟨.tlo, k, u 0, u 1⟩) rfl, NP, sumDn, List.map_nil,
        List.sum_nil, Int.cast_zero, sub_zero, h.sites (f := .tlo) rfl h0 h1, h.nsites h0 h1, Face.dot] at er
      rw [if_pos ht, ← abs_neg]
      refine le_trans (le_of_eq ?_) er
      unfold count; congr 1; ring
    · have er := h.outer_error hr (T := ⟨.thi, k, u 0, u 1⟩) (mem_tilesAt_D.2 ⟨rfl, h0, h1⟩)
      simp only [flux, empty hr.std (T := ⟨.thi, k, u 0, u 1⟩) rfl, NP, sumDn, List.map_nil,
        List.sum_nil, Int.cast_zero, sub_zero, h.sites (f := .thi) rfl h0 h1, h.nsites h0 h1, Face.dot] at er
      rw [if_neg ht]
      refine le_trans (le_of_eq ?_) er
      unfold count; congr 1; ring
  · obtain ⟨d', rfl⟩ : ∃ d' : Fin 2, d = dE d' := by
      have : d = 0 ∨ d = 1 := by omega
      rcases this with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    have h0 := hu (dE (ot d')) (by rcases f2 d' with rfl | rfl <;> decide)
    have h1 := hu 2 (by rcases f2 d' with rfl | rfl <;> decide)
    rw [Bd, if_neg h2, (dF_dE d').1]
    exact h.lat_err hr d' _ h0 h1
end Outer
#print axioms Outer.bd_err
end FH.QG.SH.B
