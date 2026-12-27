/-
Two full intervals and an optional strip. The strip is entirely omitted
when L = 2ℓ. Offsets are unrestricted integers in space and real in time.
-/
import FH.P84R_Durations
import FH.HX_WZ
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical HX.Cu
variable {L ℓ i j : ℕ}

def largeAxes : Finset ℕ := {0,1}
def axes (L ℓ : ℕ) := if 2*ℓ < L then insert 2 largeAxes else largeAxes
def width (L ℓ i : ℕ) := if i = 2 then L-2*ℓ else ℓ
def axisZ (x : ℤ) (ℓ i : ℕ) := x + (i:ℤ)*ℓ
def axisR (t : ℝ) (ℓ i : ℕ) := t + (i:ℝ)*ℓ
def cuts (t : ℝ) (ℓ : ℕ) : Set ℝ := {t+ℓ,t+2*ℓ}

theorem mem_axis : i ∈ axes L ℓ ↔ i = 0 ∨ i = 1 ∨ i = 2 ∧ 2*ℓ < L := by
  simp only [axes,largeAxes]
  split <;> simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto

theorem axes_small (L ℓ : ℕ) : (axes L ℓ).card ≤ 3 := by
  unfold axes largeAxes
  split <;> norm_num

theorem axis_pos (a : 0 < ℓ) (m : i ∈ axes L ℓ) : 0 < width L ℓ i := by
  rcases mem_axis.mp m with rfl|rfl|⟨rfl,h⟩ <;> norm_num [width] <;> omega

theorem axis_sum (a : 2*ℓ ≤ L) : ∑ i ∈ axes L ℓ, width L ℓ i = L := by
  unfold axes largeAxes
  split <;> norm_num [width] <;> omega

theorem axis_z (h : 2*ℓ ≤ L) (x : ℤ) :
    AxZ (axes L ℓ) (axisZ x ℓ) (width L ℓ) x L := by
  refine ⟨?_,?_,?_,axis_sum h⟩
  · intro i m
    rcases mem_axis.mp m with rfl|rfl|⟨rfl,w⟩ <;> norm_num [axisZ,width] <;> omega
  · intro z l u
    by_cases y : z < x + ℓ
    · exact ⟨0,mem_axis.mpr (.inl rfl),by norm_num [axisZ,width];omega⟩
    by_cases p : z < x + 2*ℓ
    · exact ⟨1,mem_axis.mpr (.inr (.inl rfl)),by norm_num [axisZ,width];omega⟩
    exact ⟨2,mem_axis.mpr (.inr (.inr ⟨rfl,by omega⟩)),by norm_num [axisZ,width];omega⟩
  intro i m j n z
  rcases mem_axis.mp m with rfl|rfl|⟨rfl,u⟩ <;>
    rcases mem_axis.mp n with rfl|rfl|⟨rfl,v⟩ <;> norm_num [axisZ,width] <;> omega

theorem axis_r (a : 0 < ℓ) (h : 2*ℓ ≤ L) (t : ℝ) :
    AxR (axes L ℓ) (axisR t ℓ) (fun i => width L ℓ i) t L (cuts t ℓ) := by
  have r : 2*(ℓ:ℝ) ≤ L := by exact_mod_cast h
  have lp : 0 < (ℓ:ℝ) := by exact_mod_cast a
  have q : ((L-2*ℓ:ℕ):ℝ) = (L:ℝ)-2*ℓ := by rw [Nat.cast_sub h];push_cast;rfl
  refine ⟨?_,?_,?_,?_,by simp [cuts],?_⟩
  · intro i m
    rcases mem_axis.mp m with rfl|rfl|⟨rfl,p⟩ <;>
      norm_num [axisR,width,q] <;> (first | omega | linarith)
  · intro z l u w
    have y : z ≠ t+ℓ := fun e => w (Or.inl e)
    have y' : z ≠ t+2*ℓ := fun e => w (Or.inr e)
    rcases y.lt_or_gt with y|y
    · exact ⟨0,mem_axis.mpr (.inl rfl),by simpa [axisR,width] using And.intro l y⟩
    rcases y'.lt_or_gt with z'|z'
    · refine ⟨1,mem_axis.mpr (.inr (.inl rfl)),?_⟩
      norm_num [axisR,width]
      constructor <;> linarith
    have b : 2*ℓ < L := by exact_mod_cast (by linarith : 2*(ℓ:ℝ) < L)
    refine ⟨2,mem_axis.mpr (.inr (.inr ⟨rfl,b⟩)),?_⟩
    norm_num [axisR,width,q]
    constructor <;> linarith
  · intro i m j n z i₀ i₁ j₀ j₁
    rcases mem_axis.mp m with rfl|rfl|⟨rfl,u⟩ <;>
      rcases mem_axis.mp n with rfl|rfl|⟨rfl,v⟩ <;> norm_num [axisR,width,q] at i₀ i₁ j₀ j₁ ⊢ <;>
      linarith
  · rw [← Nat.cast_sum,axis_sum h]
  intro i m
  exact_mod_cast (axis_pos a m : 1 ≤ width L ℓ i)

#print axioms axis_pos
#print axioms axis_sum
#print axioms axis_z
#print axioms axis_r
end FH.P84R
