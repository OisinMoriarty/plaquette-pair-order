/-
Surface comparison of the actual unmarked torus potential with the core potential.
-/
import FH.RS16_Potential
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

open FH.BR
variable {X : Finset Cell} {Z : FHG.MPot} {ε₀ : ℝ} {H H' : History}

theorem tor_surface (hd : 2 ≤ d) (leg : Dt d d w bt be)
    (ok : ∀ i, (be i).ok (grid d)) (hZ : FHGR.U.PotOkM ε₀ Z) :
    FHG.PhiOnM Z (tbox d d) .open_ [] ⟨w,b0 bt be⟩ ≤
      FHG.PhiT Z d d w (b0 bt be) [] + 100*(d:ℝ)^2 := by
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
  have h := (abs_le.mp (tor_phi hd leg hp hL hM hZ)).1
  rw [e] at h
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have qd : (tbox d d).len = d := by simp only [tbox];rw [if_pos (by omega)]
  have ba : ((bdC (tbox d d)).card : ℝ) ≤ 18 * (d:ℝ) ^ 2 := by
    refine (bdC_card (qd.symm ▸ h1 : 1 ≤ (tbox d d).len)).trans (le_of_eq ?_)
    unfold FH.B.bArea; rw [qd];simp only [tbox];ring
  have u : (2*((bdC (tbox d d)).card:ℝ)+64)*ε₀ ≤ 2*(bdC (tbox d d)).card+64 :=
    mul_le_of_le_one_right (by positivity) hZ.small
  nlinarith

theorem Complete.potential (c : Complete Q d ts ev ct ce ot oe st se w v)
    (mono : StrictMono bt) (j : ms bt be = allEv ts ev ct ce ot oe st se)
    (hZ : FHGR.U.PotOkM ε₀ Z) :
    PhiOpen (bare Z) Q ⟨w,insideList Q ts ev ct ce⟩ ≤
      FHG.PhiT Z d d (perW (pick d w)) (b0 bt be) [] + 3174*(d:ℝ)^2 := by
  have m := tor_surface c.toFrame.hd (c.periodic mono j) (c.in_grid j).1 hZ
  have u := c.toFrame.potential hZ.toPotOkM (fun _ x => c.localizes mono j x)
  linarith

#print axioms Complete.potential
end FH.RS16
