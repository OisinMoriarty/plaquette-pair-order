/-
  For every live history, a free event close in time to a checkerboard
  must be within the propagation radius of a source or an exceptional block.
-/
import FH.I17_Clear
import FH.I17_Radius
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}

theorem anchor_touch (fl : FreeList) (i : Fin fl.1) :
    touches (anchor (fl.2.2 i)) 0 (freeAt fl i) := by
  unfold touches freeAt
  cases he : fl.2.2 i with
  | move x h a b a' b' =>
    exact ⟨⟨nbr x h,b,b'⟩,by simp [FreeEvent.units],Near.self _ _⟩
  | pin x a b =>
    exact ⟨⟨x,a,b⟩,by simp [FreeEvent.units],Near.self _ _⟩

theorem frozen_no (hn : 0 < n) (h : Clear n x (reach n) t u l fl)
    (legal : ∀ i, (fl.2.2 i).ok Q.sites) (v : run (path l fl) w₀ = some w₁)
    (ice : ¬ Mobile R₀ (wordAt w₀ (path l fl) t))
    (s : ∀ y, Near x y (reach n) → y ∈ R₀)
    (span : u ≤ t + 2 * (n:ℝ)^2) :
    ∀ i, t < fl.2.1 i → fl.2.1 i ≤ u → x ≠ anchor (fl.2.2 i) := by
  have p := reach_bound hn
  have q := h.quiet p hn legal
  have o : (path l fl).Pairwise (fun a b => a.t ≤ b.t) := FH.Fin.chron_sorted _
  obtain ⟨z,hz⟩ := run_window o v t u
  have g : ∀ e ∈ window (path l fl) t u,
      clock n t ≤ clock n e.t ∧ clock n e.t < clock n t + ticks n := by
    intro e he
    obtain ⟨-,a,b⟩ := mem_window.mp he
    exact ⟨clock_mono n a.le,(clock_mono n b).trans_lt (clock_span span)⟩
  have a := pulse ((o.sublist (window_sub _ _ _)).imp (fun b => clock_mono n b))
    g hz q (lock ice fun y hy => s y (hy.mono (by omega)))
  rintro i ti ui rfl
  exact a (freeAt fl i) (mem_window.mpr ⟨path_mem.mpr (Or.inr ⟨i,rfl⟩),ti,ui⟩)
    (anchor_touch fl i)

def seed (n : ℕ) (x : Site) (t u : ℝ) (l : List Timed) (fl : FreeList) :=
  (∃ e ∈ l, t < e.t ∧ e.t ≤ u ∧ touches x (reach n) e) ∨
    ∃ i, t < fl.2.1 i ∧ fl.2.1 i ≤ u ∧ Near x (anchor (fl.2.2 i)) (reach n) ∧ ¬ normal n fl i

theorem frozen_near (hn : 0 < n) (legal : ∀ i, (fl.2.2 i).ok Q.sites)
    (v : run (path l fl) w₀ = some w₁) (ice : ¬ Mobile R₀ (wordAt w₀ (path l fl) t))
    (s : ∀ y, Near x y (reach n) → y ∈ R₀) (span : u ≤ t + 2 * (n:ℝ)^2)
    (i : Fin fl.1) (ti : t < fl.2.1 i) (ui : fl.2.1 i ≤ u) (e : x = anchor (fl.2.2 i)) :
    seed n x t u l fl := by
  by_contra no
  refine frozen_no hn ?_ legal v ice s span i ti ui e
  exact ⟨fun a h k l₁ v => no (Or.inl ⟨a,h,k,l₁,v⟩),
    fun i h k l₁ => Classical.byContradiction fun v => no (Or.inr ⟨i,h,k,l₁,v⟩)⟩

#print axioms frozen_near
end FH.I17
