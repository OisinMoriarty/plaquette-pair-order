/-
Reading an unwrapped labelled history through the torus lift preserves its sites, times and occupation.
-/
import FH.RS16_Periodic
import FH.HX_WZQ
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

theorem b_sorted (mono : StrictMono bt) (be : Fin i → FreeEvent) :
    So' Timed.t (b0 bt be) := List.pairwise_ofFn.mpr fun _ _ h => (mono h).le

theorem read_grid (hd : 2 ≤ d) (leg : Dt d d w bt be)
    (ok : ∀ i, (be i).ok (grid d)) :
    Nice ⟨w, b0 bt be⟩ ∧
    occupation (tbox d d) w (b0 bt be) = (FH.P.TH d d w bt be).occ ∧
    ∀ X, Str (tbox d d) X → AgreeOn X (liftH d d w (b0 bt be)) ⟨w,b0 bt be⟩ := by
  have hM : ∀ y ∈ lst bt be, ¬Wr d y.2 := by
    refine (lst_forall (p:=fun y => ¬Wr d y.2)).mpr ?_
    intro i h
    obtain ⟨u,hu,hout⟩ := h
    exact hout ((FH.Fin.free_units _ (ok i)).2.2.1 u hu)
  have hp : ([] ++ lst bt be).Perm (lst bt be) := List.Perm.refl _
  have hL : ∀ y ∈ ([] : List Ev), Wr d y.2 := by simp
  have e : chron (rawT d [] (lst bt be)) = b0 bt be := by
    simp only [rawT,List.flatMap_nil,List.map_nil,List.nil_append,FH.HX.Cu.lst,List.map_ofFn]
    exact chron_id (b_sorted leg.mono be)
  have n := nice_bx hd leg hp hL hM
  have o := occ_bx hd leg hp hL hM
  rw [e] at n o
  refine ⟨n,o,?_⟩
  intro X hX
  have h := agree_bx hd leg hp hL hM hX
  rwa [e] at h

theorem Frame.strict (f : Frame Q d) {X : Finset Cell} (h : Str Q X) :
    Str (tbox d d) X := by
  have h0 : 0 < Q.t0 := by rw [f.t];norm_num
  have h1 : Q.t1 < d := by linarith [f.hi]
  have hd : 0 < d := lt_of_lt_of_le (by decide) f.hd
  intro z hz
  obtain ⟨u,v⟩ := h z hz
  refine ⟨f.sub u,?_⟩
  intro t ht
  simpa [tbox,Box.t1,hd] using And.intro (h0.trans (v t ht).1) ((v t ht).2.trans h1)

#print axioms read_grid
end FH.RS16
