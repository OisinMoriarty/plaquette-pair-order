/-
FH.Gc7_Mass. Choose a dominating kernel for each event list before integrating. Ties with prescribed times have measure zero.
-/
import FH.Gc7_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
abbrev Density := ∀ n : ℕ, (Fin n → FreeEvent) → (Fin n → ℝ) → ℝ≥0∞
def mass (Q : Box) (f : Density) :=
  ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, f n ev ts

def Safe (pres : List Timed) (ts : Fin n → ℝ) :=
  ∀ i, ∀ j ∈ pres, ts i ≠ j.t

theorem good (pres : List Timed) (n : ℕ) :
    ∀ᵐ ts : Fin n → ℝ, Safe pres ts := by
  have v : {t | t ∈ pres.map Timed.t}.Countable :=
    (show {t | t ∈ pres.map Timed.t}.Finite from (pres.map Timed.t).finite_toSet).countable
  exact (HX.Sh.ne_ae' v).mono fun _ h i j hj e =>
    h i (List.mem_map.mpr ⟨j,hj,e.symm⟩)

theorem one_label {p q : (Fin n → ℝ) → ℝ≥0∞} (h : ∀ ts ∈ simplex Q n, Safe pres ts →
    p ts ≤ E a * q ts) :
    ∫⁻ ts in simplex Q n, p ts ≤ E a * ∫⁻ ts in simplex Q n, q ts := by
  rw [← lintegral_const_mul' _ _ (E_ne a)]
  exact lintegral_mono_ae ((ae_restrict_iff' (DR.simplex_meas Q n)).2
    ((good pres n).mono fun ts hts hq => h ts hq hts))

theorem mass_le {p q : Density} (h : ∀ n ev ts, ts ∈ simplex Q n → Safe pres ts →
    p n ev ts ≤ E a * q n ev ts) : mass Q p ≤ E a * mass Q q := by
  simp only [mass,← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    one_label (h n ev)

theorem split {p q r : Density} (h : ∀ n ev,
    (∀ ts ∈ simplex Q n, Safe pres ts → p n ev ts ≤ E a * q n ev ts) ∨
    (∀ ts ∈ simplex Q n, Safe pres ts → p n ev ts ≤ E t * r n ev ts)) :
    mass Q p ≤ E a * mass Q q + E t * mass Q r := by
  simp only [mass,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_
  rcases h n ev with z|z
  · exact (one_label z).trans (le_self_add)
  · exact (one_label z).trans (le_add_self)
#print axioms split
end FH.Gc7
