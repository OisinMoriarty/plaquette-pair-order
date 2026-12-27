/-
FH.E9_Blow. Quadratic rescaling about the gradient, with a supporting inequality independent of any second derivative of the integrand.
-/
import FH.E9_Joint
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

/-- The affine part is removed using the slope at the base point. -/
def blow (F : V → ℝ) (A : V → V) (p : V) (s : ℝ) (z : V) :=
  (F (p + s • z) - F p - s * dot (A p) z)/s^2

theorem blow_bounds (h : Law C F A t L) (p z : V) (hs : 0 < s) :
    blow F A p s z ∈ Set.Icc 0 ((L+1)*sq z) := by
  have a := h.sub p (p + s • z)
  have b := h.upper p (p + s • z)
  rw [add_sub_cancel_left,dot_smul] at a b
  rw [sq_smul] at b
  rw [Set.mem_Icc,blow,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [a,b]

theorem blow_plane (h : Law C F A t L) (p r w z : V) (hs : 0 < s) :
    dot (s⁻¹ • (A r - A p)) (w-z) ≤
      blow F A p s w - blow F A p s z + (L+1)*sq (z - s⁻¹ • (r-p)) := by
  have a := h.sub r (p+s • w)
  have b := h.upper r (p+s • z)
  have e : p+s • z - r = s • (z - s⁻¹ • (r-p)) := by
    rw [smul_sub,smul_inv_smul₀ hs.ne']
    abel
  rw [e,sq_smul,←e] at b
  simp only [dot_sub,dot_add,dot_smul] at a b
  rw [dot_smul_left,dot_sub_left,dot_sub,dot_sub]
  unfold blow
  field_simp
  rw [one_div]
  linarith only [a,b]

def blowLimit (F : V → ℝ) (A : V → V) (p : V) (m : ℕ → ℕ) (z : V) :=
  limUnder (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
    (fun n => blow F A p (tick (m n)) z)

theorem blow_tend (h : Law C F A t L) (p : V) (m : ℕ → ℕ) (z : V) :
    Tendsto (fun n => blow F A p (tick (m n)) z)
      (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (blowLimit F A p m z)) := by
  let g := fun n => blow F A p (tick (m n)) z
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have b : (↑(l.map g) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 ((L+1)*sq z)) := by
    rw [le_principal_iff]
    show g ⁻¹' _ ∈ (l : Filter ℕ)
    exact univ_mem' fun _ => blow_bounds h _ _ (tick_pos _)
  obtain ⟨y,_,d⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map g) b
  exact tendsto_nhds_limUnder ⟨y,d⟩

theorem blow_limit_range (h : Law C F A t L) (p : V) (m : ℕ → ℕ) (z : V) :
    blowLimit F A p m z ∈ Set.Icc 0 ((L+1)*sq z) :=
  isClosed_Icc.mem_of_tendsto (blow_tend h p m z)
    (Eventually.of_forall fun _ => blow_bounds h p z (tick_pos _))

#print axioms blow_plane
#print axioms blow_tend
end FHE.Interior
