/-
Every small-radius refined support has a tiny ordinary lift including all cells in its hull.
-/
import FH.CY_QRecenter
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6
open FHG (tcells)
open FH.R4 (kap)
variable {d J : ℕ} [NeZero d] [NeZero J]
  {z x y w : Cell} {X Y : Finset Cell} {v : Pl d × Fin J} {T : Finset (Pl d × Fin J)}

variable {f : Finset (Pl d × Fin J) → ℝ} {H : FHG.THist} {Φ : FHG.MPot}

open FHG (V3)
variable {a : V3} {R S : ℝ} {C : Finset (RC d J)}

omit [NeZero d] [NeZero J] in
theorem recentered_bound (h : ∀ v ∈ T, dP d J (pos (FH.SY.z0 v)) a ≤ R) (hr : 0 ≤ R) :
    (cdiam (T.image (recentered a)) : ℝ) ≤ 2*R := by
  refine le_trans (b:=((⌊2*R⌋₊:ℕ):ℝ)) ?_ (Nat.floor_le (by positivity))
  rw [Nat.cast_le,cdiam]
  apply Finset.sup_le
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  apply Finset.sup_le
  intro y hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
  exact Nat.le_floor (local_dist (h u hu) (h v hv))

theorem tight_ball (h : ∀ v ∈ T, dP d J (pos (FH.SY.z0 v)) a ≤ R)
    (hr : 0 ≤ R) (hne : T.Nonempty) (hp : 8*R < min (d:ℝ) J) : Tight d J T := by
  refine ⟨T.image (recentered a),⟨hne.image _,?_⟩,?_⟩
  · have hs := recentered_bound h hr
    have hx : 4 * (cdiam (T.image (recentered a)):ℝ) < min (d:ℝ) J := by linarith
    exact_mod_cast hx
  simp only [projection,Finset.image_image,Function.comp_def,near_reduced,Finset.image_id']

theorem hull_small (h : C ⊆ Bl a R) (hr : 0 ≤ R) (hne : C.Nonempty)
    (hp : 8*(R+1) < min (d:ℝ) J) : Tight d J (hul C) := by
  obtain ⟨x,hx⟩ := hne
  refine tight_ball (a:=a) ?_ (by positivity) ⟨x.1,FH.SY.hul_self hx⟩ hp
  intro v hv
  obtain ⟨c,hc,hv'⟩ := FH.SY.hul_near hv
  have hs := (Finset.mem_filter.mp (h hc)).2
  exact (dP_tri _ _ _).trans (by linarith)

variable {P : Params} {hor : Bool} {g : ℝ} {c : Cst} {R₀ : ℝ} {i : ℕ}

theorem support_small (F : Fam (pmC d J P hor) g)
    (hr : ∀ j < i, 0 ≤ c.Rj R₀ j)
    (hp : ∀ j < i, 8*(4*c.Rj R₀ j+1) < min (d:ℝ) J)
    (hne : ∀ b, ((stage c R₀ F i).1.sup b).Nonempty)
    (b : (stage c R₀ F i).1.ι) :
    Tight d J (hul (d:=d) (J:=J) ((stage c R₀ F i).1.sup b)) := by
  obtain ⟨a,j,hj,he⟩ := FH.SY.sup_ball c R₀ F i b
  exact hull_small (C:=((stage c R₀ F i).1.sup b)) (a:=a) (R:=4*c.Rj R₀ j)
    (fun _ hz => by rw [he] at hz;exact hz)
    (mul_nonneg (by norm_num) (hr _ hj)) (hne _) (hp j hj)

#print axioms support_small
end FH.CY.GT
