/-
FH.S8_Thin. Each region used in the extension has area-sized
volume and admissible spatial dimensions for the sweep.
-/
import FH.S8_Strips
noncomputable section
namespace FH.S8
open FH
variable {Q W : Box} {s b : ℝ} {a u : ℤ} {N K : ℕ}

theorem Sized.thin (h : Sized s Q) (x : 2 ≤ Q.L1) (y : 2 ≤ Q.L2)
    (short : (Q.L1:ℝ) ≤ b ∨ (Q.L2:ℝ) ≤ b ∨ Q.len ≤ b) : Thin s b Q := by
  have s0 : 0 ≤ s := by linarith [h.lo,h.hi]
  have a := h.x
  have c := h.y
  have d := h.hi
  have l := Q.hlen
  refine ⟨x,y,h.lo,?_,?_⟩
  · have g := mul_le_mul a c (Nat.cast_nonneg Q.L2) (by positivity)
    simp [Box.sites];nlinarith
  · unfold Box.vol
    rcases short with k|k|k
    · have : 0 ≤ b := (Nat.cast_nonneg _).trans k
      calc _ ≤ b*(2*s)*(2*s) := by gcongr
        _ = _ := by ring
    · have : 0 ≤ b := (Nat.cast_nonneg _).trans k
      calc _ ≤ 2*s*b*(2*s) := by gcongr
        _ = _ := by ring
    · calc _ ≤ 2*s*(2*s)*b := by gcongr
        _ = _ := by ring

theorem Margin.whole (h : Margin a N u K s b) : 2 ≤ N := by
  have := h.lo;have := h.hi;omega

theorem Margin.mwidth (h : Margin a N u K s b) : (K:ℝ) ≤ 2*s := by
  have := h.lo;have := h.hi
  exact (Nat.cast_le.mpr (show K ≤ N by omega)).trans h.wide

theorem Margin.low (h : Margin a N u K s b) :
    2 ≤ (u-a).toNat ∧ ((u-a).toNat:ℝ) ≤ 2*s := by
  have := h.lo;have := h.hi
  exact ⟨by omega,(Nat.cast_le.mpr (show (u-a).toNat ≤ N by omega)).trans h.wide⟩

theorem Margin.top (h : Margin a N u K s b) :
    2 ≤ (a+N-(u+K)).toNat ∧ ((a+N-(u+K)).toNat:ℝ) ≤ 2*s := by
  have := h.lo;have := h.hi
  exact ⟨by omega,(Nat.cast_le.mpr (show (a+N-(u+K)).toNat ≤ N by omega)).trans h.wide⟩

theorem Inset.szw (h : Inset Q W s b) : Sized s W := by
  have l := h.lo
  have r := h.hi
  unfold Box.t1 at r
  exact ⟨h.len,by linarith [h.dur],h.x.mwidth,h.y.mwidth⟩

theorem Inset.szq (h : Inset Q W s b) : Sized s Q := by
  have l := h.lo
  have r := h.hi
  unfold Box.t1 at r
  exact ⟨by linarith [h.len],h.dur,h.x.wide,h.y.wide⟩

theorem Inset.szb (h : Inset Q W s b) (i : Fin 4) :
    Sized s (strip Q W i) ∧ Thin s b (strip Q W i) := by
  suffices (strip Q W i).L1 ≥ 2 ∧ (strip Q W i).L2 ≥ 2 ∧
      ((strip Q W i).L1:ℝ) ≤ 2*s ∧ ((strip Q W i).L2:ℝ) ≤ 2*s ∧
      (((strip Q W i).L1:ℝ) ≤ b ∨ ((strip Q W i).L2:ℝ) ≤ b) by
    obtain ⟨x,y,xi,yi,k⟩ := this
    have e : (strip Q W i).len = W.len := (strip_time _ _ _).2
    have z : Sized s (strip Q W i) := ⟨by rw [e];exact h.len, by rw [e];exact h.szw.hi, xi, yi⟩
    exact ⟨z,z.thin x y (k.imp_right Or.inl)⟩
  fin_cases i
  · exact ⟨h.x.low.1,h.y.whole,h.x.low.2,h.y.wide,Or.inl h.x.left⟩
  · exact ⟨h.x.top.1,h.y.whole,h.x.top.2,h.y.wide,Or.inl h.x.right⟩
  · exact ⟨h.x.mid,h.y.low.1,h.x.mwidth,h.y.low.2,Or.inr h.y.left⟩
  · exact ⟨h.x.mid,h.y.top.1,h.x.mwidth,h.y.top.2,Or.inr h.y.right⟩

#print axioms Inset.szb
end FH.S8
