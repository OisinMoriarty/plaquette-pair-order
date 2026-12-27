/-
Free word assignments respect both fixed time boundaries, including the two levels next to the core.
-/
import FH.C8_RectWord
import FH.SH_BWall
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
namespace Wall
open Finset Classical
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile
  old layer Good amount mem_layer mem_old diff plane side Port xp yp tile_box tile_card
  oriented paint child paint_children child_bounds valAt val_root val_children actual_flux add_down)
variable {Q V W : Box} {k m n b : ℕ} {P : Params} {c : DConst} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u y : N3} {f : Face}
    {p : ZMod 2} {N : ℤ} {l r : Record} {x : Site} {t : ℝ} {T : Tile} {E : List Ev}
    {w : ℝ → Word}
variable {hk : 5 ≤ k} {lam : Record} {d : CoreDatum}
open FH.QG.SH.B (faceWord)


def Occurs (Q V : Box) (k : ℕ) (x : Site) (t : ℝ) (u : N3) :=
  free (2^k) 2 u ∧ x ∈ (cell Q V k u).sites ∧ t = Z Q V k (u 2)

def initial (Q C : Box) (lam : Record) (d : CoreDatum) : ℝ → Word :=
  fun t => if t = Q.t0 then lam.wlo else if t = Q.t1 then lam.whi else
    if t = C.t0 then d.wlo else d.whi

def words (Pal : Palette) (P : Params) (Q V : Box) (k : ℕ)
    (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) (w : ℝ → Word) : ℝ → Word :=
  fun t x => if h : ∃ u, Occurs Q V k x t u then
    let u := Classical.choose h
    seamWord Pal P (dep P V k) (cell Q V k u) (F 2 u) (Fp 2 u) x
    else w t x

theorem same_ival {f : ℕ → ℤ} {i j : ℕ} {x : ℤ}
    (h : ∀ {i j}, i < j → j ≤ n → f i < f j) (hi : i < n) (hj : j < n)
    (hp : f i ≤ x ∧ x < f (i+1)) (hq : f j ≤ x ∧ x < f (j+1)) : i = j := by
  have p {i j} (a : i ≤ j) (b : j ≤ n) : f i ≤ f j := by
    rcases a.eq_or_lt with rfl|l
    · exact le_rfl
    · exact (h l b).le
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact (hp.2.not_ge ((p h hj.le).trans hq.1))
  · exact (hq.2.not_ge ((p h hi.le).trans hp.1))

namespace Sites
variable (g : Fit c Q V k)
local notation "C" => (coreBox V k hk)
local notation "Wo" => (cell Q V k u)
include g

theorem level_eq {i j : ℕ} (hi : i ≤ 2^k) (hj : j ≤ 2^k)
    (he : Z Q V k i = Z Q V k j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((g.t_strict h hj).ne he).elim
  · exact h
  · exact ((g.t_strict h hi).ne he.symm).elim

theorem column (h : Occurs Q V k x t u) (h' : Occurs Q V k x t y) : u = y := by
  have a := (mem_skin.mp ((free_iff _ _ _).mp h.1).2.2).1
  have b := (mem_skin.mp ((free_iff _ _ _).mp h'.1).2.2).1
  obtain ⟨i,j⟩ := (g.cell_x a).mp h.2.1
  obtain ⟨l,m⟩ := (g.cell_x b).mp h'.2.1
  funext z
  fin_cases z
  · exact same_ival (f:=X Q V k) (fun a b => g.x_strict a b) (a 0) (b 0) i l
  · exact same_ival (f:=Y Q V k) (fun a b => g.y_strict a b) (a 1) (b 1) j m
  · exact level_eq g (a 2).le (b 2).le (h.2.2.symm.trans h'.2.2)

theorem times : Q.t0 < (C).t0 ∧ (C).t1 < Q.t1 := by
  have := g.num
  rw [← g.Z0,← g.ZN,g.bounds.2.2.1,g.bounds.2.2.2]
  exact ⟨g.t_strict (by decide) (by omega),g.t_strict (by omega) le_rfl⟩

theorem init : Ends Q C lam d (initial Q C lam d) := by
  have p := (times (hk:=hk) g).1
  have q := (times (hk:=hk) g).2
  have r : (C).t0 < (C).t1 := by rw [Box.t1]; linarith [(C).hlen]
  refine ⟨fun _ _ => by simp [initial],fun _ _ => ?_,fun _ _ => ?_,fun _ _ => ?_⟩
  · simp [initial,(p.trans (r.trans q)).ne']
  · simp [initial,p.ne',(r.trans q).ne]
  · simp [initial,(p.trans r).ne',q.ne,r.ne']

theorem inner_free (h : Occurs Q V k x t u) (hx : x ∈ (C).sites) :
    t ≠ (C).t0 ∧ t ≠ (C).t1 := by
  have hn := g.num
  obtain ⟨_,hb,ha⟩ := (free_iff _ _ _).mp h.1
  have hu := (mem_skin.mp ha).1
  obtain ⟨⟨a,b⟩,c',d'⟩ := (g.cell_x hu).mp h.2.1
  obtain ⟨hx,hy⟩ := mem_product.mp hx
  have m1 := (g.band_x (hu 0) a b).mp (mem_Ico.mp hx)
  have m2 := (g.band_y (hu 1) c' d').mp (mem_Ico.mp hy)
  unfold InBand at m1 m2
  rw [h.2.2,g.bounds.2.2.1,g.bounds.2.2.2]
  constructor
  · intro he
    have ht := level_eq g (hu 2).le (by omega) he
    exact (mem_sdiff.mp ha).2 (mem_inner.mpr (by
      intro i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> omega))
  · intro he
    have ht := level_eq g (hu 2).le (by omega) he
    apply (mem_sdiff.mp hb).2
    apply mem_inner.mpr
    intro i
    fin_cases i <;> simp [QF.pv] <;> omega
end Sites
end Wall
end FH.C8
#print axioms FH.C8.Wall.Sites.inner_free


