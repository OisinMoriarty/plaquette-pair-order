/-
  Elementary size estimates for the free ports in the shell. Every
  ordinary lateral elementary tile uses at most five exchanges, and
  the word on every temporal elementary tile is in the palette's range.
-/
import FH.SH_BLeaves
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG FH.QF FH.Fin Finset Classical
variable {Q W : Box} {m b k : ℕ} {P : Params} {r : CellRec} {Pal : Palette} {c : DConst}
    {F : Fin 3 → N3 → ℤ} {A a Mv : ℝ} {v : V3_D} {u : N3} {f : Face} {d : Frame Q m b r}

def dep (P : Params) (m : ℕ) := lastLevel P.B m
abbrev Idx (P : Params) (m : ℕ) := Fin (2^dep P m)
def dotTile (f : Face) (i j : Idx P m) : Tile := ⟨f, dep P m, i, j⟩

structure Law (d : Frame Q m b r) (Pal : Palette) (P : Params) (F : Fin 3 → N3 → ℤ) (A : ℝ) : Prop where
  big : (8192 : ℝ) ≤ P.B
  bm : P.B ≤ m
  fit : Pal.Fits P.B
  room : 2 * (P.B^2 + 16) ≤ Pal.N
  nu : |P.ν - 1| ≤ 1 / 400
  A0 : 0 ≤ A
  small : A * (2 * (P.B : ℝ))^2 ≤ 1
  lim : ∀ u f, Free b u f →
    |mean P (cell Q m d.hm r.y u) f.temporal (F (axis f) (plane u f))| ≤ A

theorem make_law (d : Frame Q m b r) (ho : Outer P Q k m) (hd : D1 P c)
    (hf : Pal.Fits P.B) (hn : 2 * (P.B^2 + 16) ≤ Pal.N)
    (ha : 0 ≤ a) (hv : ∀ f : Face, |f.dot v| ≤ Mv)
    (hs : (|Mv| + 2) * a * (2 * (P.B : ℝ))^2 ≤ 1)
    (he : ∀ i u, incident (b+2) i u → |(F i u : ℝ) - aim P m a v i| ≤ a * (m : ℝ)^2) :
    Law d Pal P F ((|Mv|+2)*a) := by
  refine ⟨ho.B, ho.bm, hf, hn, hd.nu, by positivity, hs, fun u f h => ?_⟩
  have hM : |v (axis f)| ≤ Mv := by
    have h := hv (fh (axis f))
    have hh (i) : (fh i).dot v = v i := by fin_cases i <;> rfl
    rwa [hh] at h
  have hi := he (axis f) (plane u f) (Or.inl ((free_iff _ _ _).1 h).2.2)
  have ht : (f.temporal = true) = (axis f = 2) := by cases f <;> decide
  have m0 : (0 : ℝ) < m := by exact_mod_cast d.hm
  rw [mean, abs_div, excess, show (cell Q m d.hm r.y u).s = m from rfl, abs_of_nonneg (sq_nonneg (m : ℝ)),
    div_le_iff₀ (by positivity)]
  simp only [ht]
  suffices |(F (axis f) (plane u f) : ℝ) - (if axis f = 2 then P.ν * (m : ℝ)^2 else 0)| ≤
       a * (m : ℝ)^2 + |a * v (axis f) * (m : ℝ)^2| by
    refine this.trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (sq_nonneg (m : ℝ))]
    have h' : |v (axis f)| ≤ |Mv| := hM.trans (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' ha) (sq_nonneg (m : ℝ))]
  refine le_trans ?_ (add_le_add hi le_rfl)
  rw [aim]
  convert abs_add_le ((F (axis f) (plane u f) : ℝ) - (a * v (axis f) * (m : ℝ)^2 +
    if axis f = 2 then P.ν * (m : ℝ)^2 else 0)) (a * v (axis f) * (m : ℝ)^2) using 2
  ring

namespace Law
variable (h : Law d Pal P F A)
local notation "V" => (cell Q m d.hm r.y u)
include h
theorem bounds : (P.B : ℝ) ≤ (m : ℝ) / 2 ^ dep P m ∧ (m : ℝ) / 2 ^ dep P m < 2 * P.B :=
  lastLevel_spec _ _ (by exact_mod_cast (show (0 : ℝ) < P.B by linarith [h.big])) (by exact_mod_cast h.bm)
theorem idx : 2^dep P m ≤ m := by
  have e := h.bounds.1
  have k : (1 : ℝ) ≤ (m : ℝ) / 2 ^ dep P m := le_trans (by linarith [h.big]) e
  rw [le_div_iff₀ (by positivity), one_mul] at k
  exact_mod_cast k
theorem nq (u : N3) :
    NQ (cell Q m d.hm r.y u) 0 (dep P m) ((m : ℝ) / 2 ^ dep P m) := by
  exact ⟨d.lattice u, by simp [cell], by simp [cell], by simp [cell], by positivity, rfl, h.big.trans h.bounds.1⟩
theorem gap1 (u : N3) (i : Idx P m) :
    xp (cell Q m d.hm r.y u) (dep P m) i + 16 ≤ xp (cell Q m d.hm r.y u) (dep P m) (i+1) := by
  have he := (dir (h.nq u) .tlo).1.1.gap _ i.isLt
  change (xp _ _ _ : ℝ) + _ ≤ xp _ _ _ at he
  exact_mod_cast (show (xp (cell Q m d.hm r.y u) (dep P m) i : ℝ) + 16 ≤
    xp (cell Q m d.hm r.y u) (dep P m) (i+1) by linarith [h.big, h.bounds.1])
theorem gap2 (u : N3) (i : Idx P m) :
    yp (cell Q m d.hm r.y u) (dep P m) i + 16 ≤ yp (cell Q m d.hm r.y u) (dep P m) (i+1) := by
  have he := (dir (h.nq u) .tlo).1.2.gap _ i.isLt
  change (yp _ _ _ : ℝ) + _ ≤ yp _ _ _ at he
  exact_mod_cast (show (yp (cell Q m d.hm r.y u) (dep P m) i : ℝ) + 16 ≤
    yp (cell Q m d.hm r.y u) (dep P m) (i+1) by linarith [h.big, h.bounds.1])

theorem anchors (hf : Free b u f) :
    |anchor P V f (F (axis f) (plane u f))| ≤ A := by
  rw [anchor, oriented]; split
  · exact h.lim _ _ hf
  · rw [abs_neg]; exact h.lim _ _ hf

theorem elem (hf : Free b u f) (i j : Idx P m) :
    |(target P V (F (axis f) (plane u f)) (dotTile f i j) : ℝ) -
      (if f.temporal then P.ν * ((dotTile f i j).sites V).card else 0)| ≤ 3 := by
  let x := mean P V f.temporal (F (axis f) (plane u f))
  let D := (m : ℝ) / 2 ^ dep P m
  have e := target_error (T := dotTile f i j) (d.lattice u)
    (show (0 : ℝ) < m by exact_mod_cast d.hm) i.isLt j.isLt P (F (axis f) (plane u f))
  have h1 : |x * D^2| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg D)]
    exact (mul_le_mul (h.lim _ _ hf) (pow_le_pow_left₀ (by positivity) h.bounds.2.le 2)
      (sq_nonneg _) h.A0).trans h.small
  change |(_ : ℝ) - (x * D^2 + if f.temporal then _ else _)| ≤ 2 at e
  rw [abs_le] at e h1 ⊢
  constructor <;> linarith

theorem lateral (hf : Free b u f) (ht : f.temporal = false) (i j : Idx P m) :
    (target P V (F (axis f) (plane u f)) (dotTile f i j)).natAbs ≤ 3 := by
  have e := h.elem hf i j
  rw [ht, if_neg (by decide), sub_zero] at e
  rw [abs_le] at e
  have e' : (-3 : ℤ) ≤ target P V (F (axis f) (plane u f)) (dotTile f i j) ∧
      target P V (F (axis f) (plane u f)) (dotTile f i j) ≤ 3 := by exact_mod_cast e
  omega

end Law
#print axioms make_law
#print axioms Law.lateral
end FH.QG.SH.B
