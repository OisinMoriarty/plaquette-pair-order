/-
The local reading of every strictly interior cell is unchanged, including the letter before each action.
-/
import FH.RS16_Read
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

def insideList (Q : Box) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent)
    (ct : Fin m → ℝ) (ce : Fin m → FreeEvent) :=
  allActs ((demands Q true ts ev).map tm) ct ce

theorem Complete.al (c : Complete Q d ts ev ct ce ot oe st se w v)
    (mono : StrictMono bt) (j : ms bt be = allEv ts ev ct ce ot oe st se)
    (hx : x ∈ Q.sites) (p : ℝ → Bool) (hp : ∀ a, p a = true → a ≤ Q.t1) :
    ((alx x (b0 bt be)).filter fun u => p u.1) =
      ((alx x (insideList Q ts ev ct ce)).filter fun u => p u.1) := by
  rw [c.joined mono j,alx_append,List.filter_append,c.toCross.core c.sideOk hx,
    ← alx_filter x (allActs [] st se) p]
  have e : ((allActs [] st se).filter fun a => p a.t) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha h => (not_le.mpr (c.late ha)) (hp _ h)
  rw [e,show alx x [] = [] from rfl,List.append_nil]
  rfl

theorem Complete.letter (c : Complete Q d ts ev ct ce ot oe st se w v)
    (mono : StrictMono bt) (j : ms bt be = allEv ts ev ct ce ot oe st se)
    (hx : x ∈ Q.sites) (ht : t ≤ Q.t1) :
    wordAt (perW (pick d w)) (b0 bt be) t x = wordAt w (insideList Q ts ev ct ce) t x := by
  have h := word_ch (b_sorted mono be) (c.full mono j) t x
  rw [c.al mono j hx (fun a => decide (a ≤ t)) (fun a q => (of_decide_eq_true q).trans ht),
    agree_grid _ (c.toFrame.sub hx)] at h
  exact Option.some.inj (h.symm.trans (word_ch (chron_so _) c.live t x))

theorem local_read (z : Cell) (l : List Timed)
    (I : ∀ a : Timed, Decidable (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1)) :
    ((l.filter fun a => @decide _ (I a)).map
      fun a => (a.t,a.us.filter (fun u => decide (u.x = z.1)),a.pin)) =
    ((alx z.1 l).filter fun q => decide (q.1 ∈ cellTime z.2)) := by
  unfold alx
  rw [List.filter_map,List.filter_filter]
  congr 1
  exact List.filter_congr fun _ _ => by rw [Bool.eq_iff_iff];simp

theorem Complete.localizes (c : Complete Q d ts ev ct ce ot oe st se w v)
    (mono : StrictMono bt) (j : ms bt be = allEv ts ev ct ce ot oe st se)
    {X : Finset Cell} (s : Str Q X) :
    AgreeOn X ⟨perW (pick d w),b0 bt be⟩ ⟨w,insideList Q ts ev ct ce⟩ := by
  intro z hz
  obtain ⟨a,b⟩ := s z hz
  refine ⟨fun t ht => c.letter mono j a (b t ht).2.le,?_⟩
  dsimp only
  exact (local_read _ _ _).trans ((c.al mono j a (fun t => decide (t ∈ cellTime z.2))
    (fun t ht => (b t (of_decide_eq_true ht)).2.le)).trans (local_read _ _ _).symm)

#print axioms Complete.localizes
end FH.RS16
