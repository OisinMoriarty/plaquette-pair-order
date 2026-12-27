/-
How the canonical offsets in the two evaluations of the actual prefix
differ. Translation of the centre is forced by sA and sT. At the
reflected spatial axis it is even, including the odd lower-corner case.
-/
import FH.P84S_Hull
open FH.PA FHG
noncomputable section
namespace FH.P84S

abbrev window (d J : ℕ) (X : Finset Cell) := FH.shiftCells (sA d X) (sT J X) X
def shiftC (a : Site) (u : ℤ) (z : Cell) : Cell := ((z.1.1+a.1,z.1.2+a.2),z.2+u)
def shiftP (a : Site) (u : ℤ) (p : Site × ℝ) : Site × ℝ := ((p.1.1+a.1,p.1.2+a.2),p.2+u)

lemma lo_image (f : Cell → Cell) (g : Cell → ℤ) (h : ∀ z, g (f z) = g z)
    (X : Finset Cell) : PA.lo (X.image f) g = PA.lo X g := by
  by_cases hn : X.Nonempty
  · unfold PA.lo
    rw [dif_pos (hn.image f), dif_pos hn]
    apply le_antisymm
    · refine (Finset.le_inf'_iff _ _).mpr fun z hz => ?_
      rw [← h z]
      exact Finset.inf'_le _ (Finset.mem_image_of_mem _ hz)
    · refine (Finset.le_inf'_iff _ _).mpr fun z hz => ?_
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      rw [h]
      exact Finset.inf'_le _ hx
  · simp only [PA.lo, dif_neg hn, dif_neg (mt Finset.image_nonempty.mp hn)]

namespace Dir
def motion : Dir → Site → ℤ → Motion
  | .time, _, j => ⟨.keep,.keep,.turn j⟩
  | .axis true, a, _ => ⟨.turn a.1,.keep,.keep⟩
  | .axis false, a, _ => ⟨.keep,.turn a.2,.keep⟩

variable (r : Dir) (d J : ℕ) (X : Finset Cell)

def centred : Motion := r.motion (sA d X + sA d (X.image r.cell)) (sT J X + sT J (X.image r.cell))

lemma offset_even :
    Even (sA d X + sA d (X.image r.cell)).1 ∧ Even (sA d X + sA d (X.image r.cell)).2 := by
  simp only [sA, Prod.fst_add, Prod.snd_add]
  constructor <;> refine Even.add (Even.sub (even_two_mul _) (even_two_mul _))
    (Even.sub (even_two_mul _) (even_two_mul _))

lemma same_x (h : r ≠ .axis true) : (sA d (X.image r.cell)).1 = (sA d X).1 := by
  have e := lo_image r.cell (fun z => z.1.1) (by
    intro z
    rcases r with _ | (_ | _) <;> first | rfl | contradiction) X
  simp only [sA, e]
lemma same_y (h : r ≠ .axis false) : (sA d (X.image r.cell)).2 = (sA d X).2 := by
  have e := lo_image r.cell (fun z => z.1.2) (by
    intro z
    rcases r with _ | (_ | _) <;> first | rfl | contradiction) X
  simp only [sA, e]
lemma same_t (h : r ≠ .time) : sT J (X.image r.cell) = sT J X := by
  have e := lo_image r.cell (fun z => z.2) (by
    intro z
    rcases r with _ | _ <;> first | rfl | contradiction) X
  simp only [sT, e]

theorem shifted_cell (z : Cell) :
    (r.centred d J X).cell (shiftC (sA d X) (sT J X) z) =
      shiftC (sA d (X.image r.cell)) (sT J (X.image r.cell)) (r.cell z) := by
  rcases r with _ | (_ | _)
  · simp only [centred, motion, Motion.cell, Motion.site, shiftC, Sign.idx,
      same_x _ _ _ (by decide : Dir.time ≠ .axis true),
      same_y _ _ _ (by decide : Dir.time ≠ .axis false)]
    simp only [cell, Prod.mk.injEq, true_and]
    omega
  · simp only [centred, motion, Motion.cell, Motion.site, shiftC, Sign.idx, Prod.snd_add,
      same_x _ _ _ (by decide : Dir.axis false ≠ .axis true),
      same_t _ _ _ (by decide : Dir.axis false ≠ .time)]
    simp [cell, reflSite]; omega
  · simp only [centred, motion, Motion.cell, Motion.site, shiftC, Sign.idx, Prod.fst_add,
      same_y _ _ _ (by decide : Dir.axis true ≠ .axis false),
      same_t _ _ _ (by decide : Dir.axis true ≠ .time)]
    simp [cell, reflSite]; omega

theorem shifted_point (p : Site × ℝ) :
    (r.centred d J X).point (shiftP (sA d X) (sT J X) p) =
      shiftP (sA d (X.image r.cell)) (sT J (X.image r.cell)) (r.point p) := by
  have he := congrArg Prod.fst (r.shifted_cell d J X (p.1,0))
  refine Prod.ext ?_ ?_
  · cases r <;> exact he
  · cases r with
    | time =>
      simp only [centred, motion, Motion.point, Sign.real, shiftP, point]
      push_cast
      ring
    | axis b =>
      rw [same_t (.axis b) J X (by simp)]
      cases b <;> rfl

theorem window_image :
    window d J (X.image r.cell) = (window d J X).image (r.centred d J X).cell := by
  unfold window shiftCells
  rw [Finset.image_image,Finset.image_image]
  exact Finset.image_congr fun z _ => (r.shifted_cell d J X z).symm

@[simp] theorem image_twice : (X.image r.cell).image r.cell = X := by
  rw [Finset.image_image]; simp [Function.comp_def]

theorem centred_symm : r.centred d J (X.image r.cell) = r.centred d J X := by
  unfold centred
  rw [image_twice, add_comm (sA d (X.image r.cell)), add_comm (sT J (X.image r.cell))]

variable [NeZero d] [NeZero J]
theorem img_image :
    img d J (X.image r.cell) = (img d J X).image (r.centred d J X).base := by
  change (window d J (X.image r.cell)).image _ = _
  rw [window_image]
  unfold img
  rw [Finset.image_image,Finset.image_image]
  exact Finset.image_congr fun z _ => ((r.centred d J X).base_cell z).symm

theorem fibres (S : Finset (RC d J)) :
    hul (S.image (r.centred d J X).rc) = img d J (X.image r.cell) ↔ hul S = img d J X := by
  rw [img_image]
  exact (r.centred d J X).hul_eq_image S _

end Dir
end FH.P84S
#print axioms FH.P84S.Dir.offset_even
#print axioms FH.P84S.Dir.shifted_cell
#print axioms FH.P84S.Dir.shifted_point
#print axioms FH.P84S.Dir.window_image
#print axioms FH.P84S.Dir.centred_symm
#print axioms FH.P84S.Dir.fibres
