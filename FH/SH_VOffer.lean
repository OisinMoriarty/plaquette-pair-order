/-
  Local offers on a dyadic partition. A nonempty offer specifies
  a differentiability point and a slope that can be used inside a cell.
-/
import FH.SH_VBox
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


open FH.K
variable {q : V → ℝ} {M A B : ℝ} {U F : V → V}

def Offer (q : V → ℝ) (M A B : ℝ) (U : V → V) (D : V → ℝ) (p : Cu) : Prop :=
  ∃ a : Option (Slope q M), (a ≠ none → nb p) ∧ ∀ x ∈ dyCube p, price A B a (U x) ≤ D x

theorem Offer.mono {D D' : V → ℝ} {p : Cu} (h : Offer q M A B U D p)
    (hu : ∀ x ∈ dyCube p, F x = U x) (hd : ∀ x ∈ dyCube p, D x ≤ D' x) :
    Offer q M A B F D' p := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,fun x hx => ?_⟩
  rw [hu _ hx]
  exact (h _ hx).trans (hd _ hx)

def Prepared (l : FluxSys_D) (q : V → ℝ) (M A B C : ℝ) : Prop :=
  ∃ (U : V → V) (D : V → ℝ) (j : ℕ), L2v Q U ∧ IsNormal U l ∧ IntegrableOn D Q ∧
    (∫ x in Q, D x) ≤ C ∧ ∀ p ∈ lev j, Offer q M A B U D p

def hit (E : Finset Cu) (x : V) := ∑ p ∈ E, (dyCube p).indicator (fun _ => (1:ℝ)) x

theorem hit_nn (E : Finset Cu) (x : V) : 0 ≤ hit E x :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem hit_ge {E : Finset Cu} {p : Cu} (hp : p ∈ E) {x : V} (hx : x ∈ dyCube p) :
    1 ≤ hit E x := by
  have h := Finset.single_le_sum (f := fun p => (dyCube p).indicator (fun _ => (1:ℝ)) x)
    (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hp
  simpa only [Set.indicator_of_mem hx] using h

theorem hit_int (E : Finset Cu) :
    Integrable (hit E) ∧ (∫ x, hit E x) = ∑ p ∈ E, K.cs 1 p.1 := by
  have hi : ∀ p ∈ E, Integrable ((dyCube p).indicator (fun _ => (1:ℝ))) :=
    fun p _ => (integrable_indicator_iff (dy_meas p)).2 (integrableOn_const
      (by rw [dy_vol]; exact ENNReal.ofReal_ne_top))
  refine ⟨integrable_finset_sum E hi,?_⟩
  unfold hit
  rw [integral_finset_sum E hi]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_indicator (dy_meas p),setIntegral_const,Measure.real,dy_vol,cs_one]
  unfold FHE.er
  rw [ENNReal.toReal_ofReal (wt_pos _).le,smul_eq_mul,mul_one]

structure Stage (p : Cu) where
  Z : V → V
  b : V
  E : Finset Cu
  mz : Measurable Z
  wz : K.WZ Z
  ub : ∃ R, ∀ x i, |Z x i| ≤ R
  supp : ∀ x ∉ dyCube p, Z x = 0
  sub : ∀ a ∈ E, dyCube a ⊆ dyCube p

def Stage.extra {p : Cu} (s : Stage p) (L : ℝ) (x : V) :=
  FHE.dot (s.Z x) s.b + L * hit s.E x

theorem Stage.out {p : Cu} (s : Stage p) (L : ℝ) {x : V} (hx : x ∉ dyCube p) :
    s.extra L x = 0 := by
  have he : hit s.E x = 0 := Finset.sum_eq_zero fun a ha =>
    Set.indicator_of_notMem (fun h => hx (s.sub a ha h)) _
  simp [Stage.extra,s.supp x hx,he,FHE.dot]

#print axioms Offer.mono
#print axioms hit_int
#print axioms Stage.out
end FH.QG.SH.VF
