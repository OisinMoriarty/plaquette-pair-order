/-
Restriction followed by periodic extension gives the same cycle on the fundamental square.
-/
import FH.RS16_Joined
import FH.R4_Refl5
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

open FHG

def pick (d : ℕ) (w : Word) (a : Fin d × Fin d) : Letter :=
  w (a.1.val,a.2.val)

theorem agree_grid (w : Word) (hx : x ∈ grid d) :
    perW (pick d w) x = w x := by
  rw [mem_grid] at hx
  have hd : 0 < d := by omega
  simp only [perW,hd,dif_pos,pick,Int.emod_eq_of_lt hx.1.1 hx.1.2,
    Int.emod_eq_of_lt hx.2.1 hx.2.2,Int.toNat_of_nonneg hx.1.1,Int.toNat_of_nonneg hx.2.1]

theorem run_grid (h : ∀ j, (be j).ok (grid d)) (p : run (b0 bt be) w = some w) :
    run (b0 bt be) (perW (pick d w)) = some (perW (pick d w)) := by
  refine (run_ch _ _ _).mpr (fun x => ?_)
  by_cases hx : x ∈ grid d
  · rw [agree_grid _ hx]
    exact (run_ch _ _ _).mp p x
  rw [no_view h x hx]
  rfl

theorem units_grid (h : e.ok (grid d)) : tunits d e = e.units := by
  have p := (FH.Fin.free_units _ h).2.2.1
  unfold tunits
  conv_rhs => rw [←List.map_id e.units]
  exact List.map_congr_left fun u hu => by rw [bx_red (p u hu)];rfl

theorem list_grid (bt : Fin i → ℝ) (h : ∀ j, (be j).ok (grid d)) :
    bT d bt be = b0 bt be := by
  simp only [bT,b0,units_grid (h _)]

theorem ok_grid (h : e.ok (grid d)) : okT d e := by
  cases e
  · exact ⟨h.1,h.2.2⟩
  exact h

theorem Complete.full (c : Complete Q d ts ev ct ce ot oe st se w v)
    (mono : StrictMono bt) (j : ms bt be = allEv ts ev ct ce ot oe st se) :
    run (b0 bt be) (perW (pick d w)) = some (perW (pick d w)) := by
  apply run_grid (c.in_grid j).1
  rw [c.joined mono j];exact c.cycle

theorem Complete.periodic (c : Complete Q d ts ev ct ce ot oe st se w v)
    (mono : StrictMono bt) (j : ms bt be = allEv ts ev ct ce ot oe st se) :
    Dt d d (perW (pick d w)) bt be := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) c.toFrame.hd
  obtain ⟨o,r⟩ := perW_refl hd false
  obtain ⟨a,b⟩ := c.in_grid j
  refine ⟨mono,b,fun k => ok_grid (a k),(r _).2,(run_bT hd).mp ⟨_,?_,fun x _ => rfl⟩⟩
  rw [list_grid _ a]
  exact c.full mono j

#print axioms Complete.periodic
end FH.RS16
