/-
  Pointwise, absolute-value versions of U_B8.edgeX_leF and BR_Dom.amp_rate for the fixed-field cut.
-/
import FH.SH_MConst
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

open FH.BR

theorem displacement_le (hG : FH.GraphOk Q G) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1)
    (e : Fin G.E) : |displacement G b e| ≤ 24 := by
  obtain ⟨e1, e2, e3, e4⟩ := hG.ends e
  have hn : |((G.edge e).ne : ℝ)| ≤ 1 := by rcases hG.lab e with h | h | h <;> rw [h] <;> norm_num
  have hη : (η : ℝ) = 1 / 200 := rfl
  rw [hη] at e3 e4
  have e3 := abs_le.1 e3; have e4 := abs_le.1 e4
  have loc : |(G.node (G.edge e).hd).site.1 - (G.node (G.edge e).tl).site.1| ≤ 1 ∧ |(G.node (G.edge e).hd).site.2 - (G.node (G.edge e).tl).site.2| ≤ 1 ∧
      |(G.edge e).hd₀.2 - (G.edge e).tl₀.2| ≤ 1 := by
    rw [e1, e2]
    rcases hG.kind e with ⟨h1, h2, -⟩ | ⟨h1, j, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, by rw [h2]; simp⟩ <;> unfold adjacent at h1 <;> simp only [abs_le] <;> omega
    · refine ⟨by rw [h1]; simp, by rw [h1]; simp, ?_⟩
      rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp
    · refine ⟨by rw [h1]; simp, by rw [h1]; simp, ?_⟩
      have f := fun x : ℝ => And.intro (Int.floor_le x) (And.intro (Int.lt_floor_add_one x) (And.intro (Int.le_ceil x) (Int.ceil_lt_add_one x)))
      obtain ⟨a1, a2, a3, a4⟩ := f (G.edge e).hd₀.2
      obtain ⟨b1, b2, b3, b4⟩ := f (G.edge e).tl₀.2
      rcases h2 with (h2 | h2) | (h2 | h2) <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨l1, l2, l3⟩ := loc
  have l3 := abs_le.1 l3
  have d1 : |(((G.node (G.edge e).hd).site.1 - (G.node (G.edge e).tl).site.1 : ℤ) : ℝ)| ≤ 8 := by
    have : (|(G.node (G.edge e).hd).site.1 - (G.node (G.edge e).tl).site.1| : ℝ) ≤ 1 := by exact_mod_cast l1
    push_cast; linarith
  have d2 : |(((G.node (G.edge e).hd).site.2 - (G.node (G.edge e).tl).site.2 : ℤ) : ℝ)| ≤ 8 := by
    have : (|(G.node (G.edge e).hd).site.2 - (G.node (G.edge e).tl).site.2| : ℝ) ≤ 1 := by exact_mod_cast l2
    push_cast; linarith
  have d3 : |(G.node (G.edge e).hd).time - (G.node (G.edge e).tl).time| ≤ 8 := by rw [abs_le]; constructor <;> linarith
  have p : ∀ {x : ℝ} (i : Fin 3), |x| ≤ 8 → |x * b i| ≤ 8 := fun i hx => by
    rw [abs_mul]
    calc _ ≤ 8 * 1 := mul_le_mul hx ((BR.abs_le_n3 b i).trans hb) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  unfold displacement
  dsimp only
  rw [abs_mul]
  calc _ ≤ 1 * ((8 : ℝ) + 8 + 8) :=
        mul_le_mul hn ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (p 0 d1) (p 1 d2))) (p 2 d3))) (abs_nonneg _) zero_le_one
    _ = _ := by norm_num

theorem move_le {ev : FreeEvent} {R : Finset Site} (he : ev.ok R) (b : Fin 3 → ℝ) :
    |mvE b ev| ≤ n3 b := by
  cases ev with
  | pin =>
    simp only [mvE,abs_zero]
    exact (abs_nonneg _).trans (abs_le_n3 b 0)
  | move x hor a b' a' b'' =>
    have h3 := (ordMove_conserves _ _ _ _ he.2.2).2.2
    have h5 : |((a.n - a'.n : ℤ) : ℝ)| = 1 := by
      rcases h3 with h3 | h3
      · rw [show a.n - a'.n = -1 by omega]; norm_num
      · rw [show a.n - a'.n = 1 by omega]; norm_num
    simp only [mvE,abs_mul,h5,mul_one]; split <;> exact abs_le_n3 b _

#print axioms displacement_le
#print axioms move_le
end FH.QG.SH.MF
