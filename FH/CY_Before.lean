/-
Compare torus and physical left limits, including at exact integer times.
-/
import FH.CY_Event
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.C13 FH.HX.Cu
variable {Y : Finset Cell} {H : History} {A : FHG.Marks}
  {a : Timed} {s t : ℝ} {u : Unit1} {w v : Word} {x y : Site}
  {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres l : List Timed}

variable {d J : ℕ} [NeZero d] [NeZero J]
  {S : Finset (RC d J)} {h : HB d J} {p : Pl d} {j : ℤ}

theorem before_left (ω : Hs d) (p : Pl d) (t : ℝ) :
    ∀ᶠ s in 𝓝[<] t, vl ω p s = vm ω p t := by
  have k : ∀ᶠ s in 𝓝[<] t, ∀ i, ω.2 i < t → ω.2 i < s := by
    refine eventually_all.mpr fun i => ?_
    by_cases b : ω.2 i < t
    · exact ((eventually_gt_nhds b).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    exact Eventually.of_forall fun _ e => (b e).elim
  filter_upwards [k,eventually_mem_nhdsWithin] with s e f
  change s < t at f
  refine (vl_pre (x:=p) (ω:=ω) (le_refl s) ?_).trans (vm_pre f.le ?_).symm
  · exact fun i a b _ => (e i (b.trans_lt f)).not_ge a
  exact fun i a b _ => (e i b).not_ge a

theorem before_chart (c : Chart S Y) (z : zone S (tp d x) t) (b : (x,⌊t⌋) ∈ Y)
    (sh : Shw Y H h) : ∀ᶠ s in 𝓝[<] t, vl h.1 (tp d x) s = wordAt H.w H.acts s x := by
  have l : (⌊t⌋:ℝ)-1 < t := by linarith [Int.floor_le t]
  filter_upwards [(eventually_gt_nhds l).filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin]
    with s a e
  change s < t at e
  rcases le_or_gt (⌊t⌋:ℝ) s with u|u
  · exact (sh _ b s ⟨u,e.trans (Int.lt_floor_add_one _)⟩).1
  exact (sh _ (c.history z b) s (by
    change ((⌊t⌋-1:ℤ):ℝ) ≤ s ∧ s < ((⌊t⌋-1:ℤ):ℝ)+1
    push_cast;constructor <;> linarith)).1

theorem before_view (c : Chart S Y) (sh : Shw Y H h) (r : Fits Y A H.w pres ts ev)
    (f : H.acts = allActs pres ts ev) (i : Fin n) (m : u ∈ (ev i).units)
    (z : zone S (tp d u.x) (ts i)) (b : (u.x,⌊ts i⌋) ∈ Y) :
    vm h.1 (tp d u.x) (ts i) = u.a := by
  obtain ⟨s,⟨e,j⟩,k⟩ := (((before_left h.1 _ _).and (before_chart c z b sh)).and (entry r i m)).exists
  rw [f] at j
  exact e.symm.trans (j.trans k)

#print axioms before_view
end FH.CY
