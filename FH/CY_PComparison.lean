/-
No boundary bill in the C.13 torus comparison. The only exceptional supports touch lifted pins.
-/
import FH.CY_PMask
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FHG
variable {i k : Fin n} {p q : ℤ × ℤ × ℤ}
open FH.RiskC
variable {P : Params} {Φ Ψ Υ : FHG.MPot} {ε δ E r : ℝ} {z : Fin 3 → ℝ}

theorem per_term {u b : ℝ} (h : |u| ≤ b) : |kap d J (tcells d J) X * u| ≤ b := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (kap_le _ _ _ _)).trans h

theorem per_support {B : Finset Cell → ℝ}
    (p : Weak ε Φ) (q : Weak ε Ψ) (b : LocalBound δ B)
    (ok : ∀ X H mk, Clean X H mk → |Φ X H mk - Ψ X H mk| ≤ B X)
    (hd : 2 ≤ d) (D : Dt d J w ts ev) (off : ¬hits (copies d J ts ev) X) :
    |kap d J (tcells d J) X * Φ X (liftH d J w (b0 ts ev)) [] -
      kap d J (tcells d J) X * Ψ X (liftH d J w (b0 ts ev)) []| ≤ B X := by
  by_cases hk : kap d J (tcells d J) X = 0
  · simpa [hk] using b.1 X
  obtain ⟨H,e,c⟩ := liftClean hd hk D (fun h => off (pin_charged h))
  rw [←mul_sub,p.reads X _ H [] [] e rfl,q.reads X _ H [] [] e rfl]
  exact per_term (ok _ _ _ c)

def Pay (ε : ℝ) := 0 < ε ∧ (fan:ℝ)*(ε+ε) ≤ 1/8

theorem per_cost (h : Delta δ Φ Ψ) (p : Weak ε Φ) (q : Weak ε Ψ)
    (x : Pay ε) (hd : 2 ≤ d) (D : Dt d J w ts ev) :
    |PhiT Φ d J w (b0 ts ev) [] - PhiT Ψ d J w (b0 ts ev) []| ≤
      (nPins ⟨n,ts,ev⟩:ℝ)/8 + tvol d J*δ := by
  obtain ⟨A,hA,r⟩ := C13.weighted p
  obtain ⟨B,hB,u⟩ := C13.weighted q
  obtain ⟨C,hC,v⟩ := h
  rw [PhiT_TT,PhiT_TT]
  unfold FH.R4.TT
  have a := comparison (p:=fun _ => True) (U:=tcells d J) (T:=copies d J ts ev)
    hA hB hC
    (fun X => per_term (d:=d) (J:=J) (X:=X) (r X (liftH d J w (b0 ts ev)) []))
    (fun X => per_term (d:=d) (J:=J) (X:=X) (u X (liftH d J w (b0 ts ev)) []))
    (fun X _ e => (kap_mem (d:=d) (J:=J) (A:=tcells d J) (X:=X)
      (by intro z; simp [z] at e)).2)
    (fun _ _ e => per_support p q hC v hd D e)
  simp only [if_true] at a
  refine a.trans (add_le_add ?_ ?_)
  · have m : ((copies d J ts ev).card:ℝ) ≤ (fan:ℝ)*(nPins ⟨n,ts,ev⟩:ℝ) := by
      exact_mod_cast copies_size
    have y := x.1
    refine (mul_le_mul_of_nonneg_right m (by positivity)).trans ?_
    rw [mul_comm (fan:ℝ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left x.2 (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [show ((tcells d J).card:ℝ) = tvol d J by simp [tcells,tbox,Box.sites,tvol];ring_nf;simp]

#print axioms per_cost
end FH.CY
