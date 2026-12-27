/-
  The oriented split edge has total variation bounded by the actual horizontal and vertical displacements.
-/
import FH.SH_YCurrent
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}

structure Short (a d : Node) : Prop where
  x : |d.site.1 - a.site.1| ≤ 1
  y : |d.site.2 - a.site.2| ≤ 1
  t : |d.time - a.time| ≤ 4

theorem edges_short (hg : FH.GraphOk Q G) (e : Fin G.E) :
    Short (G.node (G.edge e).tl) (G.node (G.edge e).hd) := by
  obtain ⟨e1, e2, e3, e4⟩ := hg.ends e
  have hη : (η : ℝ) = 1 / 200 := rfl
  rw [hη] at e3 e4
  have e3 := abs_le.1 e3; have e4 := abs_le.1 e4
  have loc : |(G.node (G.edge e).hd).site.1 - (G.node (G.edge e).tl).site.1| ≤ 1 ∧ |(G.node (G.edge e).hd).site.2 - (G.node (G.edge e).tl).site.2| ≤ 1 ∧
      |(G.edge e).hd₀.2 - (G.edge e).tl₀.2| ≤ 1 := by
    rw [e1, e2]
    rcases hg.kind e with ⟨h1, h2, -⟩ | ⟨h1, j, h2⟩ | ⟨h1, h2⟩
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
  exact ⟨l1,l2,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem UnitField.wire_edge_le (h : UnitField β) (a d : Node) :
    |edgeWire β a d| ≤ |d.time-a.time| := by
  have hm (x : Site) (s t : ℝ) : |∫ u in s..t, β x u 2| ≤ |t-s| := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:=s) (b:=t) (C:=1)
      (f:=fun u => β x u 2) (fun u _ => by rw [Real.norm_eq_abs]; exact h.point x u 2)
    simpa [Real.norm_eq_abs] using he
  refine (abs_add_le _ _).trans ((add_le_add (hm _ _ _) (hm _ _ _)).trans_eq ?_)
  rw [show mid a d - a.time = (d.time - a.time)/2 by unfold mid;ring,
    show d.time - mid a d = (d.time - a.time)/2 by unfold mid;ring,
    abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  ring

theorem UnitField.edge_bound {a d : Node} (h : UnitField β) (hs : Short a d) :
    |edgeFlow β a d| ≤ 6 := by
  have hm (x : Site) (s : ℝ) (j : Fin 3) (m : ℤ) (h₁ : |m| ≤ 1) :
      |(m:ℝ)*β x s j| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (by exact_mod_cast h₁) (abs_nonneg _) (h.point _ _ _)
  unfold edgeFlow
  dsimp only
  refine (abs_add_le _ _).trans ?_
  rw [show (6:ℝ) = 1+1+4 by norm_num]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add (hm _ _ _ _ hs.x) (hm _ _ _ _ hs.y)))
    ((h.wire_edge_le _ _).trans hs.t)

theorem UnitField.flow_bound (h : UnitField β) (hg : FH.GraphOk Q G) (e : Fin G.E) :
    |flow β G e| ≤ 6 := by
  have hn : |((G.edge e).ne : ℝ)| ≤ 1 := by rcases hg.lab e with h|h|h <;> rw [h] <;> norm_num
  unfold flow
  dsimp only
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hn).trans (h.edge_bound (edges_short hg e))

#print axioms edges_short
#print axioms UnitField.flow_bound
end FH.QG.SH.MF
