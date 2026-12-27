/-
V84Z_Path. The density moment in the primitive B of the path (group B of H.13 (modules C86*)'s
`core`): the integrand is Rt^2 + vv, as in J86S.DensityMoment.
CONDITIONAL on H7 for `zex`, EffInt, measurability of the scalar potential.
-/
import FH.V84Z_Density

open Matrix MeasureTheory FH.HI FH.HX FH.HX.Pm
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84Z
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface
open FH.C86F (singletonCF)
open FH.C86F.Physical (times ordSlope verSlope Aux)
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {μ η : ℝ}

theorem blk_single (p : Fin 4 → Coord T (Pl d) E → ℂ) (i : Fin 4) (X : Jet (Coord T (Pl d) E)) :
    blk p X {i} = ∑ q, p i q * singletonCF i q X := by
  unfold blk
  rw [show (List.finRange 4).filter (· ∈ ({i} : Finset (Fin 4))) = [i] by revert i; decide]
  rfl

theorem row_read {E' : Type} [Fintype E'] (f : HI.Site d → ℝ) (t : T) (F : Coord T (Pl d) E' → ℂ) :
    ∑ q, row f t q * F q = ∑ x, (f x : ℂ) * F (.inl (t, vP d x)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h0 : ∑ e : E', row (E := E') f t (.inr e) * F (.inr e) = 0 :=
    Finset.sum_eq_zero fun e _ => zero_mul _
  rw [h0, add_zero, Finset.sum_eq_single t (fun t' _ h => Finset.sum_eq_zero fun y _ => by
    rw [show row (E := E') f t (.inl (t',y)) = 0 from if_neg h, zero_mul]) (by simp)]
  exact row_sum f t fun y => F (.inl (t,y))

/-- the potential of the law, read in slot i by a row at time k + s t -/
theorem blk_row (hD : D.Good) (h₂ : 2 ≤ d) {k : ℕ} (hk : k < J) {s : T → ℝ}
    (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (γ : HB d J) (t : T) (f : HI.Site d → ℝ) (p : Fin 4 → Coord T (Pl d) (Aux T d E) → ℂ) (i : Fin 4)
    (hp : p i = row f t) :
    ∑ x, (f x : ℂ) * ((vl γ.1 (vP d x) (k + s t)).n : ℝ) +
      blk p ((potN b ε P hor d J c R₀ (times k hk s hs) (ordSlope k s ρ)
        (verSlope b ε hor h₂ k s τ) N).on Finset.univ γ ∅) {i} =
      ((∑ x, f x * (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x (s t) : ℝ) : ℂ) := by
  have he : (potN b ε P hor d J c R₀ (times k hk s hs) (ordSlope k s ρ)
      (verSlope b ε hor h₂ k s τ) N).on Finset.univ γ ∅ =
      fibre (C86Z.Physical.torus b ε P hor d J c.κ (times k hk s hs) (ordSlope k s ρ)
        (verSlope b ε hor h₂ k s τ) c R₀ N 0).pot
        (fun a => ¬ Disjoint ((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a)
          Finset.univ) γ ∅ := by
    unfold PotJ.on fibre PotJ.read
    congr 1
    funext a
    by_cases hd : Disjoint ((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a) Finset.univ
    · rw [if_pos hd, if_neg (not_not_intro hd)]
    · rw [if_neg hd, if_pos hd]
  rw [blk_single, hp, he, row_read, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := FH.C86.read_density (c := c) (R₀ := R₀) (P := P) (N := N) i k hk s hs ρ τ h₂ hD
    (fun a => ¬ Disjoint ((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a)
          Finset.univ) γ ∅ t x
  unfold C86Z.density at h
  rw [h, ← mul_add]
  congr 1
  unfold FH.C86.core FH.C86P.Physical.frame
  simp

/-- **Density moment in the primitive of the path.** The integrand is
Rt^2 + vv with vv = Φ_{vv} contracted with the row in both slots. -/
theorem density_path (hD : D.Good) (h₂ : 2 ≤ d) {k : ℕ} (hk : k < J) {s : T → ℝ}
    (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    {O : ℝ → Aux T d E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ}
    (hZ : (model D ε μ d J (fun t => k + s t) O).Ok)
    (h7 : H7 b ε P hor d J c R₀ (times k hk s hs) (ordSlope k s ρ) (verSlope b ε hor h₂ k s τ) N η
      (zex (model D ε μ d J (fun t => k + s t) O)))
    (hi : EffInt b ε P hor d J c R₀ (times k hk s hs) (ordSlope k s ρ) (verSlope b ε hor h₂ k s τ) N)
    (hm : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
    (t : T) (f : Link d → HI.Site d → ℝ) (a : Link d → ℝ) (e : Link d) {K : ℝ} (hK : 1 ≤ K)
    (hf : ∀ x, |f e x| ≤ K) (ha : |a e| ≤ K) :
    ‖(∫ γ, (((∑ x, f e x * (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x (s t) - a e)^2 : ℝ) : ℂ) +
        blk (![0, row (f e) t, 0, row (f e) t] : Fin 4 → Coord T (Pl d) (Aux T d E) → ℂ)
          ((potN b ε P hor d J c R₀ (times k hk s hs) (ordSlope k s ρ)
            (verSlope b ε hor h₂ k s τ) N).on Finset.univ γ ∅) {1,3}
        ∂law b ε P hor d J c R₀ N) -
      HI.gib (D.τ * J) (two (Hmu D d ε μ)) (Wfld f a e * Wfld f a e)‖ ≤
        (K^2 + (K * (6 * Nn d + 1))^2) * η := by
  have h := density_gibbs hD h₂ hZ h7 hi hm t hK hf ha
  rw [rowop_field] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  refine integral_congr_ae (ae_of_all _ fun γ => ?_)
  have h1 := blk_row (c := c) (R₀ := R₀) (P := P) (N := N) hD h₂ hk hs ρ τ γ t (f e)
    ![0, row (f e) t, 0, row (f e) t] 1 rfl
  have h3 := blk_row (c := c) (R₀ := R₀) (P := P) (N := N) hD h₂ hk hs ρ τ γ t (f e)
    ![0, row (f e) t, 0, row (f e) t] 3 rfl
  beta_reduce
  rw [show ∀ y : ℝ, (((y - a e)^2 : ℝ) : ℂ) = ((y:ℂ) - a e) * ((y:ℂ) - a e) by intro y; push_cast; ring]
  exact congrArg₂ (· + ·) (congrArg₂ (· * ·) (congrArg (· - (a e : ℂ)) h1.symm)
    (congrArg (· - (a e : ℂ)) h3.symm)) rfl

end FH.V84Z
#print axioms FH.V84Z.blk_row
#print axioms FH.V84Z.density_path
