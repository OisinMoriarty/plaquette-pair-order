/-
Two nonnegative observables on a trajectory, particle count and vacancy count, each monotone under restriction.
-/
import FH.RS16_Surface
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

def obs (a b : ℝ) (R : Finset Site) (w : Word) : ℝ :=
  a * R.card + b * (count R w : ℝ)

theorem obs_mono (h : ∀ α : Letter, 0 ≤ a + b * α.n)
    (sub : R ⊆ S) (hw : ∀ x ∈ R, w x = v x) :
    obs a b R w ≤ obs a b S v := by
  have eq : ∀ T : Finset Site, ∀ u, obs a b T u = ∑ x ∈ T, (a + b * (u x).n) :=
    fun T u => by rw [obs,count,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      Int.cast_sum,Finset.mul_sum,mul_comm a]
  rw [eq,eq]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => h (v x)))
  exact Finset.sum_congr rfl fun x hx => by rw [hw x hx]

theorem obs_nonneg (h : ∀ α : Letter, 0 ≤ a + b * α.n) (S : Finset Site) (w : Word) :
    0 ≤ obs a b S w := by
  simpa only [obs,Finset.card_empty,Nat.cast_zero,count,Finset.sum_empty,Int.cast_zero,
    mul_zero,add_zero] using (obs_mono h (Finset.empty_subset S) (w:=w) (v:=w) (fun _ _ => rfl))

theorem obs_integrable (a b : ℝ) (R : Finset Site) (w : Word) (π : List Timed) (c d : ℝ) :
    IntegrableOn (fun t => obs a b R (wordAt w π t)) (Set.Ioo c d) :=
  (integrableOn_const (by simp : volume (Set.Ioo c d) ≠ ⊤)).add ((cnt_int w π R c d).const_mul b)

theorem obs_value (a b : ℝ) (Q : Box) (w : Word) (π : List Timed) :
    (∫ t in Set.Ioo Q.t0 Q.t1, obs a b Q.sites (wordAt w π t)) =
    a * Q.vol + b * occupation Q w π := by
  have h : IntegrableOn (fun _ => a * Q.sites.card) (Set.Ioo Q.t0 Q.t1) :=
    integrableOn_const (by simp)
  unfold obs
  rw [integral_add h ((cnt_int w π Q.sites _ _).const_mul b),integral_const_mul b,
    setIntegral_const,Real.volume_real_Ioo_of_le (by rw [Box.t1];linarith [Q.hlen]),
    smul_eq_mul,occ_set,← FH.R7.sites_card Q]
  unfold Box.t1
  ring

theorem obs_restrict {V : Box} {π' : List Timed}
    (h : ∀ α : Letter, 0 ≤ a + b * α.n)
    (sub : Q.sites ⊆ V.sites) (lo : V.t0 ≤ Q.t0) (hi : Q.t1 ≤ V.t1)
    (hw : ∀ t ∈ Set.Ioo Q.t0 Q.t1, ∀ x ∈ Q.sites, wordAt w π t x = wordAt v π' t x) :
    a * Q.vol + b * occupation Q w π ≤ a * V.vol + b * occupation V v π' := by
  rw [← obs_value,← obs_value]
  refine le_trans ?_ (setIntegral_mono_set (obs_integrable a b V.sites v π' _ _)
    (Eventually.of_forall fun _ => obs_nonneg h _ _) (Set.Ioo_subset_Ioo lo hi).eventuallyLE)
  exact setIntegral_mono_on (obs_integrable ..) (obs_integrable ..) measurableSet_Ioo
    (fun t ht => obs_mono h sub (hw t ht))

#print axioms obs_restrict
end FH.RS16
