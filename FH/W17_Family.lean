/-
W17_Family. One family of event probes for the channels a, z, l: E = Fin 3 × Link d,
slopes `phase ch * chO` and `factor * (phase ch * chW)` for the couplings `coupA`, operators
J_e, `zOp`, `HR.D84G.rate`. It satisfies `Tied`, `Reduce.Data`, `Slopes2`, the probe bounds and
the conjugation rule. All three operators are Hermitian, the rate has norm at most 2.
The density channel v is no event probe: it enters through the readout only.
-/
import FH.W17_ZOp
import FH.V84K_Clauses
import FH.D84G_Thermal
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W17
open Classical FH.PC FH.PD FH.C86Q FH.W14 FH.W14.Chan FH.W14.Reduce FH.W13

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d : ℕ) [NeZero d]

/-- channel and bond -/
abbrev Ev3 (d : ℕ) := Fin 3 × Link d

def ro3 (h₂ : 2 ≤ d) (_ : ℝ) (x : Ac d) (e : Ev3 d) : ℂ := phase e.1 * (chO (coupA b ε hor d h₂) e.1 x e.2 : ℂ)
def ve3 (h₂ : 2 ≤ d) (_ : ℝ) (v : (Ysy b ε hor d).V) (e : Ev3 d) : ℂ :=
  FH.C86Z.Physical.factor b ε hor d 0 v * (phase e.1 * (chW (coupA b ε hor d h₂) h₂ e.1 v e.2 : ℂ))
def op3 (h₂ : 2 ≤ d) (e : Ev3 d) : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ :=
  ![Je D.bF e.2, zOp b ε P hor d h₂ e.2, D84G.rate D e.2] e.1
/-- the conjugation phases -/
def sg3 (e : Ev3 d) : ℂ := ![-1, -1, 1] e.1

variable {b ε P hor d}

/-- the a slope vanishes on the skew letters, so the factor changes nothing -/
theorem a_factor (h₂ : 2 ≤ d) (v : (Ysy b ε hor d).V) (i : Link d) :
    FH.C86Z.Physical.factor b ε hor d 0 v * (Complex.I * ((coupA b ε hor d h₂).w v i : ℂ)) = Complex.I * ((coupA b ε hor d h₂).w v i : ℂ) := by
  change _ * (Complex.I * (wA b ε hor d h₂ v i : ℂ)) = Complex.I * (wA b ε hor d h₂ v i : ℂ)
  by_cases h : wA b ε hor d h₂ v i = 0
  · rw [h]; simp
  · have k : v.1.skew = false := by
      unfold wA at h
      split at h
      · rename_i q; rw [q]; rfl
      · exact absurd rfl h
    unfold FH.C86Z.Physical.factor
    rw [k]; simp

theorem ph0 : phase 0 = Complex.I := by unfold phase; simp
theorem ph1 : phase 1 = Complex.I := by unfold phase; simp
theorem ph2 : phase 2 = 1 := by unfold phase; simp

theorem ro_a (h₂ : 2 ≤ d) (s : ℝ) (x : Ac d) (i : Link d) : ro3 b ε hor d h₂ s x (0,i) = Complex.I * ((coupA b ε hor d h₂).u x i : ℂ) := by
  unfold ro3; rw [ph0]; rfl
theorem ro_z (h₂ : 2 ≤ d) (s : ℝ) (x : Ac d) (i : Link d) : ro3 b ε hor d h₂ s x (1,i) = zro x i := by
  unfold ro3; rw [ph1]; rfl
theorem ro_l (h₂ : 2 ≤ d) (s : ℝ) (x : Ac d) (i : Link d) : ro3 b ε hor d h₂ s x (2,i) = lro x i := by
  unfold ro3; rw [ph2, one_mul]; rfl
theorem ve_a (h₂ : 2 ≤ d) (s : ℝ) (v : (Ysy b ε hor d).V) (i : Link d) : ve3 b ε hor d h₂ s v (0,i) = Complex.I * ((coupA b ε hor d h₂).w v i : ℂ) := by
  unfold ve3; rw [ph0]; exact a_factor h₂ v i
theorem ve_z (h₂ : 2 ≤ d) (s : ℝ) (v : (Ysy b ε hor d).V) (i : Link d) : ve3 b ε hor d h₂ s v (1,i) = zve h₂ v i := by
  unfold ve3; rw [ph1]; rfl
theorem ve_l (h₂ : 2 ≤ d) (s : ℝ) (v : (Ysy b ε hor d).V) (i : Link d) : ve3 b ε hor d h₂ s v (2,i) = 0 := by
  unfold ve3; change _ * (_ * ((0:ℝ):ℂ)) = 0; simp

/-- **the combined family is tied to its operators** -/
theorem tied3 (hD : D.Good) (hτ : P.τ = D.τ) (h₂ : 2 ≤ d) :
    Tied b ε P hor d (fun _ => op3 b ε P hor d h₂) (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) := by
  rintro s ⟨ch,i⟩ β α
  fin_cases ch
  · have h := tied_a b ε P hor d hD hτ h₂ s i β α
    simp only [← ro_a h₂ s, ← ve_a h₂ s] at h
    exact h
  · have h := tied_z b ε P hor d hD h₂ s i β α
    simp only [← ro_z (b := b) (ε := ε) (hor := hor) h₂ s, ← ve_z h₂ s] at h
    exact h
  · have h := tied_l b ε P hor d hD hτ h₂ s i β α
    simp only [← ro_l (b := b) (ε := ε) (hor := hor) h₂ s] at h
    exact h.trans (congrArg (fun f => genW b ε P hor d (fun a => ro3 b ε hor d h₂ s a (2,i)) f β α) (funext fun v => (ve_l h₂ s v i).symm))

theorem sum3 (f : Ev3 d → ℝ) : ∑ e, f e = ∑ i, f (0,i) + ∑ i, f (1,i) + ∑ i, f (2,i) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]

/-- bound at an ordinary event, all channels at once -/
theorem ord3 (h₂ : 2 ≤ d) (s : ℝ) (x : Ac d) : ∑ e, ‖ro3 b ε hor d h₂ s x e‖ ≤ 4 := by
  rw [sum3]
  simp only [ro_a, ro_z, ro_l]
  have A : ∑ i, ‖Complex.I * ((coupA b ε hor d h₂).u x i : ℂ)‖ ≤ 2 := link_sum x 2 zero_le_two _ fun i => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact (coupA b ε hor d h₂).u_le x i
  have Z : ∑ i, ‖zro x i‖ ≤ 1 := link_sum x 1 zero_le_one _ fun i => by
    unfold zro; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact move_le x i
  have L : ∑ i, ‖lro x i‖ ≤ 1 := link_sum x 1 zero_le_one _ fun i => by
    have : 0 ≤ onLink i x := by have := (abs_nonneg _).trans (move_le x i); linarith
    unfold lro; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this, one_mul]
  linarith

/-- bound at a vertex, all channels at once -/
theorem vert3 (hD : D.Good) (h₂ : 2 ≤ d) (s : ℝ) (v : (Ysy b ε hor d).V) : ∑ e, ‖ve3 b ε hor d h₂ s v e‖ ≤ 4 * (1 + (v.1.deg : ℝ)) := by
  have n : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _
  rw [sum3]
  simp only [ve_a, ve_z, ve_l, norm_zero, Finset.sum_const_zero, add_zero]
  have A : ∑ i, ‖Complex.I * ((coupA b ε hor d h₂).w v i : ℂ)‖ ≤ 2 * (1 + (v.1.deg : ℝ)) := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (coupA b ε hor d h₂).w_le v
  have Z : ∑ i, ‖zve h₂ v i‖ ≤ (v.1.deg : ℝ) / 2 :=
    (Finset.sum_le_sum fun i _ => by
      unfold zve; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      unfold FH.C86Z.Physical.factor; split_ifs <;> simp).trans (FH.C86F.Physical.flow_mass hD b ε hor h₂ v)
  linarith

/-- **all clauses of `Reduce.Data` for the combined family** -/
theorem data3 {μ : ℝ} (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ) (h₂ : 2 ≤ d) :
    Data b ε μ P hor d (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) (fun _ => op3 b ε P hor d h₂) 4 :=
  ⟨hD, h0, ev, h4, hτ, hμ, tied3 hD hτ h₂, ord3 h₂, fun _ _ => measurable_const, vert3 hD h₂, fun _ _ => measurable_const,
    fun _ _ _ => ⟨measurable_const, _, fun _ => le_rfl⟩⟩

/-- the same after a cut into time bins, with the same constant -/
theorem data3_cut {μ : ℝ} {J m : ℕ} [NeZero J] {I : Fin m → Set ℝ} (hI : FH.Q84.Need.Bins J m I)
    (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ) (h₂ : 2 ≤ d) :
    Data b ε μ P hor d (FH.Q84.Need.cutO d (ro3 b ε hor d h₂) I) (FH.Q84.Need.cutV b ε hor d (ve3 b ε hor d h₂) I)
      (FH.Q84.Need.cutM d (fun _ => op3 b ε P hor d h₂) D I) 4 :=
  data_cut (data3 hD h0 ev h4 hτ hμ h₂) hI

/-- **`Interface.Probes` with the constant 8**, for any readout which satisfies it alone -/
theorem probes3 {J : ℕ} [NeZero J] {T E' : Type} [Fintype T] [Fintype E'] {r : FH.C86Z.Readout J T} {ρ : ℝ → Ac d → E' → ℂ}
    {τ : ℝ → (Ysy b ε hor d).V → E' → ℂ} (hr : Interface.Probes b ε hor d J r ρ τ 8) (hD : D.Good) (h₂ : 2 ≤ d) :
    Interface.Probes b ε hor d J r (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) 8 :=
  ⟨hr.one, hr.read, hr.readm, fun s x => (ord3 h₂ s x).trans (by norm_num), fun _ _ => measurable_const,
    fun s v => (vert3 hD h₂ s v).trans (by have : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _; linarith), fun _ _ => measurable_const⟩

theorem slopes3 (h₂ : 2 ≤ d) : FH.V84K.Slopes2 (coupA b ε hor d h₂) (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) (fun e => (2,e)) (fun e => (0,e)) :=
  ⟨fun s x e => ro_l h₂ s _ e, fun s v e => ve_l h₂ s v e, fun s x e => ro_a h₂ s _ e, fun s v e => by unfold ve3; rw [ph0]; rfl⟩

theorem sg_a (e : Link d) : sg3 d (0,e) = -1 := rfl
theorem op_a (h₂ : 2 ≤ d) (e : Link d) : op3 b ε P hor d h₂ (0,e) = Je D.bF e := rfl
theorem op_z (h₂ : 2 ≤ d) (e : Link d) : op3 b ε P hor d h₂ (1,e) = zOp b ε P hor d h₂ e := rfl
theorem op_l (h₂ : 2 ≤ d) (e : Link d) : op3 b ε P hor d h₂ (2,e) = D84G.rate D e := rfl

theorem conj_phase (e : Ev3 d) : starRingEnd ℂ (phase e.1) = sg3 d e * phase e.1 := by
  obtain ⟨ch,i⟩ := e
  fin_cases ch <;> simp [phase, sg3]

theorem conj_ro (h₂ : 2 ≤ d) (s : ℝ) (x : Ac d) (e : Ev3 d) : starRingEnd ℂ (ro3 b ε hor d h₂ s x e) = sg3 d e * ro3 b ε hor d h₂ s x e := by
  unfold ro3; rw [map_mul, conj_phase, Complex.conj_ofReal, mul_assoc]

theorem conj_ve (h₂ : 2 ≤ d) (s : ℝ) (v : (Ysy b ε hor d).V) (e : Ev3 d) : starRingEnd ℂ (ve3 b ε hor d h₂ s v e) = sg3 d e * ve3 b ε hor d h₂ s v e := by
  have f : starRingEnd ℂ (FH.C86Z.Physical.factor b ε hor d 0 v) = FH.C86Z.Physical.factor b ε hor d 0 v := by
    unfold FH.C86Z.Physical.factor; split_ifs <;> simp
  unfold ve3; rw [map_mul, map_mul, conj_phase, Complex.conj_ofReal, f]; ring

/-- **every operator of the family is Hermitian** -/
theorem herm3 (hD : D.Good) (h₂ : 2 ≤ d) (e : Ev3 d) : Herm (op3 b ε P hor d h₂ e) := by
  obtain ⟨ch,i⟩ := e
  fin_cases ch
  · exact D84G.current_herm D i
  · exact z_herm b ε P hor d hD h₂ i
  · exact D84G.rate_herm D i

/-- locality of all channels at the vertices -/
theorem local3 (hD : D.Good) (h₂ : 2 ≤ d) (s : ℝ) (v : (Ysy b ε hor d).V) (e : Ev3 d) (h : ve3 b ε hor d h₂ s v e ≠ 0) :
    vP d e.2.fst ∈ (Ysy b ε hor d).X v.1 :=
  chW_local hD (coupA_local b ε hor d h₂) e.1 v e.2 fun k => h (by unfold ve3; rw [k]; simp)

/-- **`ExactBounds` for the thermal responses of the family**, in every volume: rate `rate` with
norm bound 2, signed responses of J_e and of the z operator. -/
theorem bounds3 (hD : D.Good) (h₂ : 2 ≤ d) {Y : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} (hY : Herm Y) {β a q η H B M : ℝ}
    (hβ : 0 < β) (ha : 0 ≤ a) (hab : a ≤ β) (hB : a ≤ B) (hq : 0 ≤ q) (hH : 0 ≤ H) (hη : η ≤ 1) (herr : |q-1| ≤ H * η)
    (hM : D84P.heatBudget H B 2 ≤ M) :
    D84P.ExactBounds (D84P.heatResponses β a q Y (D84G.rate D) (D84G.currents D fun e => zOp b ε P hor d h₂ e)) M :=
  D84P.exact_ratio hY (D84G.rate_herm D) (D84G.rate_le hD) (D84G.currents_herm D fun e => z_herm b ε P hor d hD h₂ e) hβ ha hab hB hq hH hη herr hM

#print axioms tied3
#print axioms data3
#print axioms data3_cut
#print axioms probes3
#print axioms slopes3
#print axioms herm3
#print axioms bounds3
end FH.W17
