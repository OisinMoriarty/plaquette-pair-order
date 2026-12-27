/-
FH.W14_Chan. Operators for given slopes, and the channels z and l.

`opOf`: for ANY slopes (ro, ve) the operator whose entries in the site basis are those of `genW`. So a tie exists for every
pair of slopes (`tied_of`), and `Data` holds for time-independent slopes with the ℓ¹ bounds (`data_of`); time dependence
is then supplied by `tied_mul`, `tied_cut`, `data_cut`. NOT proved: that opOf is Hermitian, local or bounded uniformly in d.
`data_z`: slopes i move, i flowJ (0 on the skew letters, as in `verSlope`). `data_l`: slopes onLink, 0 at every vertex.
-/
import FH.W14_Reduce
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W14.Chan
open Classical FH.PC FH.PD FH.C86Q FH.W14.Reduce

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d : ℕ) [NeZero d] {E : Type}

/-- occupations of the model as occupations of the shape -/
def occ : (Fock d × Fock d) ≃ ((FHG.tor d).V → Loc) × ((FHG.tor d).V → Loc) :=
  Equiv.prodCongr (Equiv.arrowCongr (vP d) (Equiv.refl _)) (Equiv.arrowCongr (vP d) (Equiv.refl _))

theorem opS_occ (M : M2 (FHG.tor d)) : opS d (M.submatrix (occ d) (occ d)) = M := by
  have h : ∀ p : ((FHG.tor d).V → Loc) × ((FHG.tor d).V → Loc), occ d (fun x => p.1 (vP d x), fun x => p.2 (vP d x)) = p := fun p => by
    unfold occ
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · exact congrArg p.1 ((vP d).apply_symm_apply x)
    · exact congrArg p.2 ((vP d).apply_symm_apply x)
  ext p q
  unfold opS
  simp only [Matrix.submatrix_apply]
  rw [h, h]

/-- the operator with the entries of `genW` -/
def opOf (ro : Ac d → ℂ) (ve : (Ysy b ε hor d).V → ℂ) : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ :=
  ((Um b (FHG.tor d))ᴴ * ((D.τ : ℂ)⁻¹ • (show Matrix ((FHG.tor d).V → b.Λ) ((FHG.tor d).V → b.Λ) ℂ from genW b ε P hor d ro ve)) * Um b (FHG.tor d)).submatrix (occ d) (occ d)

variable {b ε P hor d}
theorem sit_back (A : Matrix ((FHG.tor d).V → b.Λ) ((FHG.tor d).V → b.Λ) ℂ) : sit b (FHG.tor d) ((Um b (FHG.tor d))ᴴ * A * Um b (FHG.tor d)) = A := by
  have h := Um1 b (FHG.tor d)
  unfold sit
  calc _ = (Um b (FHG.tor d) * (Um b (FHG.tor d))ᴴ) * A * (Um b (FHG.tor d) * (Um b (FHG.tor d))ᴴ) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [h]; exact (Matrix.mul_one _).trans (Matrix.one_mul _)

/-- **every pair of slopes is tied to an operator** -/
theorem tied_of (hD : D.Good) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) :
    Tied b ε P hor d (fun r e => opOf b ε P hor d (fun a => ρ (r / D.τ) a e) fun v => τ (r / D.τ) v e) ρ τ := fun s e β α => by
  have t0 : (D.τ : ℂ) ≠ 0 := by exact_mod_cast hD.τpos.ne'
  dsimp only
  rw [mul_div_cancel_left₀ _ hD.τpos.ne']
  unfold opOf
  rw [opS_occ, sit_back, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ t0]

theorem data_of {μ B : ℝ} [Fintype E] (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ)
    (ro : Ac d → E → ℂ) (ve : (Ysy b ε hor d).V → E → ℂ) (h1 : ∀ a, ∑ e, ‖ro a e‖ ≤ B) (h2 : ∀ v, ∑ e, ‖ve v e‖ ≤ B * (1 + (v.1.deg : ℝ))) :
    Data b ε μ P hor d (fun _ => ro) (fun _ => ve) (fun _ e => opOf b ε P hor d (fun a => ro a e) fun v => ve v e) B :=
  ⟨hD, h0, ev, h4, hτ, hμ, tied_of hD (fun _ => ro) fun _ => ve, fun _ => h1, fun _ _ => measurable_const, fun _ => h2, fun _ _ => measurable_const,
    fun _ _ _ => ⟨measurable_const, _, fun _ => le_rfl⟩⟩

theorem link_sum (a : Ac d) (k : ℝ) (hk : 0 ≤ k) (f : Link d → ℝ) (hf : ∀ i, f i ≤ k * onLink i a) : ∑ i, f i ≤ k := by
  have on : ∑ i : Link d, onLink i a ≤ 1 := by
    rcases a with ⟨⟨x,h,p,q,p',q'⟩ | ⟨x,p,p'⟩, m⟩ | p
    · change ∑ i : Link d, (if i = ((vP d).symm (PA.tp d x), !h) then (1:ℝ) else 0) ≤ 1
      rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    · change ∑ i : Link d, (0:ℝ) ≤ 1; simp
    · change ∑ i : Link d, (0:ℝ) ≤ 1; simp
  calc _ ≤ ∑ i, k * onLink i a := Finset.sum_le_sum fun i _ => hf i
    _ = k * ∑ i : Link d, onLink i a := by rw [Finset.mul_sum]
    _ ≤ k * 1 := mul_le_mul_of_nonneg_left on hk
    _ = k := mul_one k

/-- charge moved by an ordinary event -/
theorem move_le (a : Ac d) (i : Link d) : |FH.C86B.move a i| ≤ 1 * onLink i a := by
  rcases a with ⟨⟨x,h,p,q,p',q'⟩ | ⟨x,p,p'⟩, m⟩ | p
  · change |if i = ((vP d).symm (PA.tp d x), !h) then ((p.n - p'.n : ℤ) : ℝ) else 0| ≤ 1 * (if i = ((vP d).symm (PA.tp d x), !h) then (1:ℝ) else 0)
    split_ifs
    · have o : ordMove p q p' q' = true := (evo_mem.1 m).2
      revert o; cases p <;> cases q <;> cases p' <;> cases q' <;> simp [ordMove, Letter.blank, Letter.single, Letter.n]
    · simp
  · change |(0:ℝ)| ≤ 1 * 0; simp
  · change |(0:ℝ)| ≤ 1 * 0; simp

def zro (a : Ac d) (i : Link d) : ℂ := Complex.I * ((FH.C86B.move a i : ℝ) : ℂ)
def zve (h₂ : 2 ≤ d) (v : (Ysy b ε hor d).V) (i : Link d) : ℂ :=
  FH.C86Z.Physical.factor b ε hor d 0 v * (Complex.I * ((FH.C86F.Physical.flowJ b ε hor h₂ v i : ℝ) : ℂ))

/-- **the z channel** -/
theorem data_z {μ : ℝ} (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ) (h₂ : 2 ≤ d) :
    Data b ε μ P hor d (fun _ => zro) (fun _ => zve h₂) (fun _ i => opOf b ε P hor d (fun a => zro a i) fun v => zve h₂ v i) 1 := by
  refine data_of hD h0 ev h4 hτ hμ _ _ (fun a => link_sum a 1 zero_le_one _ fun i => ?_) fun v => ?_
  · unfold zro; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact move_le a i
  · have n : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _
    calc _ ≤ ∑ i, |FH.C86F.Physical.flowJ b ε hor h₂ v i| := Finset.sum_le_sum fun i _ => by
            unfold zve; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            refine mul_le_of_le_one_left (abs_nonneg _) ?_
            unfold FH.C86Z.Physical.factor; split_ifs <;> simp
      _ ≤ (v.1.deg : ℝ) / 2 := FH.C86F.Physical.flow_mass hD b ε hor h₂ v
      _ ≤ _ := by linarith

def lro (a : Ac d) (i : Link d) : ℂ := ((onLink i a : ℝ) : ℂ)

/-- **the l channel** -/
theorem data_l {μ : ℝ} (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ) :
    Data b ε μ P hor d (fun _ => lro) (fun _ _ (_ : Link d) => 0) (fun _ i => opOf b ε P hor d (fun a => lro a i) fun _ => 0) 1 := by
  refine data_of hD h0 ev h4 hτ hμ _ _ (fun a => link_sum a 1 zero_le_one _ fun i => ?_) fun v => ?_
  · have : 0 ≤ onLink i a := by have := (abs_nonneg _).trans (move_le a i); linarith
    unfold lro; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this, one_mul]
  · have n : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _
    simp only [norm_zero, Finset.sum_const_zero]; linarith

/-! ### pin letters
At rate 0 the path measure gives a pin weight 0, while `genW` sums over all letters. So a slope on a pin letter enters the
operator and never the lists: the slopes must vanish there (found by W16_). -/
def PinFree (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop := ∀ s v e, Lt.src v.1 ≠ 0 → τ s v e = 0

theorem pin_a (h₂ : 2 ≤ d) : PinFree (b := b) (ε := ε) (hor := hor) (d := d) (fun _ v i => Complex.I * ((coupA b ε hor d h₂).w v i : ℂ)) := by
  intro s v i h
  have : (coupA b ε hor d h₂).w v i = 0 := by
    change wA b ε hor d h₂ v i = 0
    obtain ⟨l, p⟩ := v
    rcases l with a | p | e | p | p | p | p | p
    all_goals first | rfl | exact absurd rfl h
  show Complex.I * (((coupA b ε hor d h₂).w v i : ℝ) : ℂ) = 0
  rw [this]; simp

/-- the z slopes without the pin letters -/
def zvp (h₂ : 2 ≤ d) (v : (Ysy b ε hor d).V) (i : Link d) : ℂ := if Lt.src v.1 ≠ 0 then 0 else zve h₂ v i

theorem pin_z (h₂ : 2 ≤ d) : PinFree (b := b) (ε := ε) (hor := hor) (d := d) (fun _ => zvp h₂) := fun s v i h => if_pos h

theorem pin_l : PinFree (b := b) (ε := ε) (hor := hor) (d := d) (fun _ _ (_ : Link d) => 0) := fun _ _ _ _ => rfl

/-- **the z channel without pins** -/
theorem data_zp {μ : ℝ} (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ) (h₂ : 2 ≤ d) :
    Data b ε μ P hor d (fun _ => zro) (fun _ => zvp h₂) (fun _ i => opOf b ε P hor d (fun a => zro a i) fun v => zvp h₂ v i) 1 := by
  have z := data_z (b := b) (hor := hor) hD h0 ev h4 hτ hμ h₂
  refine data_of hD h0 ev h4 hτ hμ _ _ (z.ord 0) fun v => ?_
  refine (Finset.sum_le_sum fun i _ => ?_).trans (z.vert 0 v)
  unfold zvp; split_ifs
  · rw [norm_zero]; exact norm_nonneg _
  · exact le_rfl

#print axioms tied_of
#print axioms pin_a
#print axioms data_zp
#print axioms data_of
#print axioms data_z
#print axioms data_l
end FH.W14.Chan
