/-
The same one-per-pin comparison on the torus. Both potentials are evaluated with the same torus coefficients.
-/
import FH.C13_Strict
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FHG FH.RiskC
variable {L Ml : List Ev}

open FH.R4

theorem tor_term {u b : ℝ} (h : |u| ≤ b) : |kap d d (tcells d d) X * u| ≤ b := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (kap_le _ _ _ _)).trans h

theorem tor_support {B : Finset Cell → ℝ}
    (p : Weak ε Φ) (q : Weak ε Ψ) (b : LocalBound δ B)
    (ok : ∀ X H mk, Clean X H mk → |Φ X H mk - Ψ X H mk| ≤ B X)
    (hd : 2 ≤ d) (D : Dt d d w ts ev) (off : ¬hits (bd (tbox d d) ∪ mask [] ts ev) X) :
    |kap d d (tcells d d) X * Φ X (liftH d d w (FH.R4.b0 ts ev)) [] -
      kap d d (tcells d d) X * Ψ X (liftH d d w (FH.R4.b0 ts ev)) []| ≤ B X := by
  by_cases hk : kap d d (tcells d d) X = 0
  · simpa [hk] using b.1 X
  by_cases hc : FH.B.Conn X
  · have st := tor_str hd hc (kap_mem hk).2 off
    obtain ⟨H,e,c⟩ := seam_repr hd D off st
    rw [←mul_sub,p.reads X _ H [] [] e rfl,q.reads X _ H [] [] e rfl]
    exact tor_term (ok _ _ _ c)
  simpa [p.conn X hc,q.conn X hc] using b.1 X

theorem Delta.tor (h : Delta δ Φ Ψ) (p : Weak ε Φ) (q : Weak ε Ψ)
    (hd : 2 ≤ d) (D : Dt d d w ts ev) :
    |PhiT Φ d d w (FH.R4.b0 ts ev) [] - PhiT Ψ d d w (FH.R4.b0 ts ev) []| ≤
      ((bd (tbox d d) ∪ mask [] ts ev).card:ℝ)*(ε+ε) + ((tcells d d).card:ℝ)*δ := by
  obtain ⟨A,hA,r⟩ := weighted p
  obtain ⟨B,hB,u⟩ := weighted q
  obtain ⟨C,hC,v⟩ := h
  rw [PhiT_TT,PhiT_TT]
  unfold FH.R4.TT
  have a := comparison (p:=fun _ => True) (U:=tcells d d) (T:=bd (tbox d d) ∪ mask [] ts ev)
    hA hB hC
    (fun X => tor_term (d:=d) (X:=X) (r X (liftH d d w (FH.R4.b0 ts ev)) []))
    (fun X => tor_term (d:=d) (X:=X) (u X (liftH d d w (FH.R4.b0 ts ev)) []))
    (fun X _ e => (kap_mem (d:=d) (J:=d) (A:=tcells d d) (X:=X)
      (by intro z; simp [z] at e)).2)
    (fun _ _ e => tor_support p q hC v hd D e)
  simpa only [if_true] using a

theorem comparison_torus (h : Delta (d:ℝ)⁻¹ Φ Ψ) (p : Weak ε Φ) (q : Weak ε Ψ)
    (hε : ε ≤ 1/2) (hd : 2 ≤ d) (D : Dt d d w ts ev) :
    |PhiT Φ d d w (FH.R4.b0 ts ev) [] - PhiT Ψ d d w (FH.R4.b0 ts ev) []| ≤
      (FHG.nPins ⟨n,ts,ev⟩:ℝ) + 240001*(d:ℝ)^2 := by
  refine (h.tor p q hd D).trans ?_
  have v : ((tcells d d).card:ℝ) = (d:ℝ)^3 := by simp [tcells,tbox,Box.sites];ring
  have d0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have r := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (bd (tbox d d) ∪ mask [] ts ev).card)
    (show ε+ε ≤ 1 by linarith)
  rw [v,show (d:ℝ)^3 * (d:ℝ)⁻¹ = (d:ℝ)^2 by field_simp]
  linarith only [r,tor_blocks (ts:=ts) (ev:=ev) hd]

#print axioms comparison_torus
end FH.C13
