/-
Admitted wall actions, including caps near time faces, are in the surface strip.
-/
import FH.C13_Boundary
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FH.RiskC

variable {P : Params} {U : ℝ≥0∞} {f : Face} {t : ℝ}

theorem floor_shift {s t : ℝ} (h : s-t ≤ 8) : ⌊s⌋ ≤ ⌊t⌋+8 := by
  have u : s ≤ t + ((8:ℤ):ℝ) := by push_cast;linarith
  have v := Int.floor_mono u
  rwa [Int.floor_add_intCast] at v

theorem cap_mem (hx : x ∈ Q.sites) (ht : Q.t0 < t ∧ t < Q.t1) (h : faceDepth Q f x t ≤ 8) :
    (x,⌊t⌋) ∈ bd Q := by
  have eq : ∀ j : ℤ, j ∈ ({⌊Q.t0⌋,⌊Q.t1⌋,⌈Q.t1⌉-1} : Finset ℤ) →
      ⌊t⌋ ∈ pad j → (x,⌊t⌋) ∈ bd Q := by
    intro j hj p
    refine Finset.mem_biUnion.mpr ⟨(x,j),Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hx,hj⟩),?_⟩
    exact Finset.mem_product.mpr ⟨by simp [pad],p⟩
  cases f <;> rw [faceDepth] at h
  · apply near_spatial hx ht
    left
    exact_mod_cast (show (x.1 : ℝ) ≤ Q.x1+8 by linarith)
  · apply near_spatial hx ht
    right;left
    exact_mod_cast (show (Q.x1:ℝ)+Q.L1-1 ≤ x.1+8 by linarith)
  · apply near_spatial hx ht
    right;right;left
    exact_mod_cast (show (x.2:ℝ) ≤ Q.x2+8 by linarith)
  · apply near_spatial hx ht
    right;right;right
    exact_mod_cast (show (Q.x2:ℝ)+Q.L2-1 ≤ x.2+8 by linarith)
  · apply eq ⌊Q.t0⌋ (by simp)
    exact Finset.mem_Icc.mpr ⟨(sub_le_self _ (by decide)).trans (Int.floor_mono ht.1.le),floor_shift h⟩
  apply eq ⌊Q.t1⌋ (by simp)
  exact Finset.mem_Icc.mpr ⟨by have := floor_shift h;omega,(Int.floor_mono ht.2.le).trans (by omega)⟩

theorem wall_mem (h : FHG.Adm P U Q lam) (a : Action) (ha : a ∈ lam.acts) :
    (a.u.x,⌊a.t⌋) ∈ bd Q := by
  obtain ⟨x,t,b,hh,hf⟩ := h.1.1 a ha
  cases e : a.kind with
  | added =>
    have p : a ∈ lam.added := List.mem_filter.mpr ⟨ha,decide_eq_true e⟩
    rw [h.1.2.1] at p
    contradiction
  | cap => exact cap_mem x ⟨t,b⟩ (h.2 a ha e)
  | half =>
    have w := hf (by simp [e])
    have u := (hh e).1
    apply near_spatial x ⟨t,b⟩
    cases g : a.f <;> simp only [g,Face.temporal] at w u
    all_goals first | contradiction | have := w.2 e;omega

#print axioms wall_mem
end FH.C13
