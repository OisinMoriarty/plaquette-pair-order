import FH.D84G_Ratio

/-! Specialization to finite responses on the doubled Hmu space. A time
cell is taken here to have heat-time length D.τ. The probe derivative
identities remain explicit inputs. -/
open Matrix FH.HI
noncomputable section
namespace FH.HR.D84G

/-- Matrix on the doubled space at size L. -/
abbrev Doubled (L : ℕ) [NeZero L] :=
  Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ

variable {L : ℕ} [NeZero L] {D : Local} {p : Pt} {Zper η : Pt → ℝ}
    {δ₀ : ℝ → ℝ} {Q : Fam} {k : ℕ} {A M S Cs cs νt μs c Cβ : ℝ}

/-- Hermiticity of each current insertion for the a test, before weighting. -/
theorem current_herm (D : Local) (e : Link L) : Herm (Je D.bF e) := by
  unfold Je Herm
  simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- It suffices to supply Hermitian z insertions link by link. -/
def currents (D : Local) (Jz : Link L → Doubled L) (b : Bool) (w : Link L → ℝ) : Doubled L :=
  D84P.weighted (if b then Je D.bF else Jz) w

theorem currents_herm (D : Local) {Jz : Link L → Doubled L}
    (hJ : ∀ i, Herm (Jz i)) (b : Bool) (w : Link L → ℝ) : Herm (currents D Jz b w) := by
  apply D84P.weighted_herm
  cases b
  · exact hJ
  · exact current_herm D

/-- The tested observables are supplied by the probe construction. The a
insertion is Je. The rate O has a norm budget, the z insertion has none. -/
def Thermal (D : Local) (Zper : Pt → ℝ) (p : Pt) (P : Path p.L)
    (k : ℕ) (M η δ₀ A : ℝ) : Prop :=
  ∃ O Jz : Link p.L → Doubled p.L,
    (∀ i, Herm (O i)) ∧ (∀ i, opN (O i) ≤ A) ∧ (∀ i, Herm (Jz i)) ∧
    D84P.Identities P k M η δ₀
      (D84P.heatResponses p.β D.τ (ratio D Zper p) (two (Hmu D p.L p.ε p.μ))
        O (currents D Jz))

/-- In this version the microscopic budget has no dependence on the
ratio error coefficient in H.7. -/
theorem probes_of_thermal {P : Path p.L} {r d : ℝ} (hτ : 0 < D.τ)
    (hβ : Allowed D.τ p.L p.β) (hq : 0 ≤ ratio D Zper p)
    (herr : |ratio D Zper p - 1| ≤ 1) (hM : D84P.heatBudget 1 D.τ A ≤ M)
    (ht : Thermal D Zper p P k M r d A) : D84P.Probes P k M r d := by
  obtain ⟨O, Jz, hO, hA, hj, hi⟩ := ht
  obtain ⟨hb, hab⟩ := time_cell hτ hβ
  refine ⟨_, hi, D84P.exact_ratio (η := 1) (two_herm (Hmu_herm D p.L p.ε p.μ))
    hO hA (currents_herm D hj) hb hτ.le hab le_rfl hq zero_le_one le_rfl ?_ hM⟩
  simpa only [one_mul] using herr

/-- The full conclusion at a point and cell from Hermitian insertions and
the corrected probe identities, with arbitrary support coefficient S. -/
theorem thermal_cell (S : ℝ) {P : Path p.L} {r d : ℝ}
    (hP : P.Wf) (hτ : 0 < D.τ) (hβ : Allowed D.τ p.L p.β)
    (hq : 0 ≤ ratio D Zper p) (herr : |ratio D Zper p-1| ≤ 1)
    (hM : D84P.heatBudget 1 D.τ A ≤ M)
    (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt)
    (hr : 0 ≤ r) (hu : r ≤ (Nn p.L ^ 40)⁻¹) (hd : d ≤ 1)
    (hmod : Modulus P k Cs cs νt d p.R₀) (ht : Thermal D Zper p P k M r d A) :
    let C := microscopic M S
    let B := common C Cs cs νt
    100 ≤ C ∧ S ≤ C ∧ Cs ≤ B ∧ Cell P k C B cs νt d p.R₀ r :=
  cell_at S hP (zero_le_one.trans ((D84P.heatBudget_one _ _ _).trans hM)) hCs hcs hν
    hr hu hd hmod (probes_of_thermal hτ hβ hq herr hM ht)

/-- The exact family statement with only the derivative and variation
inputs on top of H.7, H.9, Wf and the stated finite observables. -/
theorem thermal_family (S : ℝ) (hτ : 0 < D.τ) (hν : 0 < νt)
    (hM : D84P.heatBudget 1 D.τ A ≤ M) (h7 : H_7 D Zper η μs c Cβ)
    (h9 : H_9 D Q δ₀ νt μs c Cβ Cs cs)
    (ht : OnDomain D μs c Cβ (fun p => δ₀ p.R₀ ≤ 1 → (Q p).Wf ∧
      ∀ k < (Q p).J, Thermal D Zper p (Q p) k M (η p) (δ₀ p.R₀) A)) :
    let C := microscopic M S
    let B := common C Cs cs νt
    100 ≤ C ∧ S ≤ C ∧ Cs ≤ B ∧ H_10 D Q δ₀ η νt μs c Cβ C B cs := by
  have hm : 0 ≤ M := zero_le_one.trans ((D84P.heatBudget_one _ _ _).trans hM)
  apply family_at S hm hν h7 h9
  obtain ⟨r, e, l, he, h⟩ := (ratio_domain h7).both ht
  refine ⟨r, e, l, he, ?_⟩
  intro p hu hd
  obtain ⟨⟨_, hq, herr⟩, hp⟩ := h p hu
  obtain ⟨hw, hj⟩ := hp hd
  have hβ : Allowed D.τ p.L p.β := hu.2.2.2.2.2.2.2.1
  exact ⟨hw, fun j hj' => probes_of_thermal hτ hβ hq.le herr hM (hj j hj')⟩

#print axioms current_herm
#print axioms currents_herm
#print axioms probes_of_thermal
#print axioms thermal_cell
#print axioms thermal_family

end FH.HR.D84G
