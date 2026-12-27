import FH.P84T_ListMass
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T.Arena
open FH Classical FH.HX.Cu FH.QG.SH.MF
open FH.P84R (TM expW)
variable (c : Arena) {f : FHG.THist → ℝ≥0∞} {V : Box}

def rate := expW c.cost * FHG.er (c.g ^ (Finset.univ.filter fun v => (c.G.node v).src ≠ 0).card *
    Real.exp (FHG.edgeXT c.G c.y.vec))

def pay (f : FHG.THist → ℝ≥0∞) (h : FHG.THist) :=
  FHG.weightT c.P c.g c.y c.Φ h * (c.base h * f h)

def density (f : FHG.THist → ℝ≥0∞) (i : PA.KT c.d) (ℓ : List Ev) :=
  c.rate * c.pay f (path c.d c.J c.G i ℓ)

def ledger (f : FHG.THist → ℝ≥0∞) (ℓ : List Ev) := ∑ i, c.density f i ℓ

theorem check_meas (x : V3) (u : ℝ) (V : Box) :
    TM c.d c.J c.G (c.check x u V) := by
  intro w n ev
  have b : K.QM (fun _ : Fin n → ℝ => V) :=
    ⟨.const _,measurable_const,measurable_const,measurable_const,measurable_const⟩
  exact Measurable.ite (P84R.record_admitted (K.rkK_M b₀) b measurable_id c.P c.H
    c.d c.J w c.G (c.localGraph x u) ev) measurable_const measurable_const

theorem pay_meas (m : K.PMeas c.Φ) (a : TM c.d c.J c.G f) : TM c.d c.J c.G (c.pay f) :=
  fun w n e => (P84R.weight_meas m _ _ _ _ _ _ _ e).mul ((c.base_meas.mul a) w n e)

theorem density_borel (m : K.PMeas c.Φ) (a : TM c.d c.J c.G f) (i : PA.KT c.d) :
    Borel (c.density f i) :=
  fun k e => measurable_const.mul (path_borel (c.pay_meas m a) i k e)

theorem ledger_borel (m : K.PMeas c.Φ) (a : TM c.d c.J c.G f) : Borel (c.ledger f) :=
  borel_sum _ (c.density_borel m a)

theorem mass_value (m : K.PMeas c.Φ) (a : TM c.d c.J c.G f) :
    mass (FHG.tbox c.d c.J) (c.ledger f) = c.val f := by
  unfold ledger
  rw [mass_finite _ _ (c.density_borel m a),val,FHG.ZT,← mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold density
  rw [RiskF.mass_mul _ c.rate (path_borel (c.pay_meas m a) w),mass_eq]
  simp only [path_lst]
  rfl

variable {c} {ℓ : List Ev} {i j : PA.KT c.d}

theorem density_valid (d : 0 < c.d) (a : P84A.Based c.d c.J c.G) (V : Box)
    (h : c.density f i ℓ ≠ 0) : ∃ j, P84A.Ready c.d c.J V c.G ℓ i j := by
  have g := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2).1
  unfold FHG.weightT at g
  split at g
  next h =>
    have v := (path_valid d a i ℓ).mp h
    exact ⟨_,v.1,v.2,rfl⟩
  exact False.elim (g rfl)

def slice (c : Arena) (f : FHG.THist → ℝ≥0∞) (V : Box) (j : PA.KT c.d) (ℓ : List Ev) :=
  ∑ i, if P84A.Ready c.d c.J V c.G ℓ i j then c.density f i ℓ else 0

theorem split_word (d : 0 < c.d) (a : P84A.Based c.d c.J c.G) (V : Box) :
    c.ledger f ℓ = ∑ j, c.slice f V j ℓ := by
  unfold ledger slice
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : c.density f i ℓ = 0
  · simp [h]
  obtain ⟨j,v⟩ := density_valid d a V h
  rw [Finset.sum_eq_single j,if_pos v]
  · exact fun k _ ne => if_neg fun z => ne (z.2.index.symm.trans v.2.index)
  · simp

theorem pick_word (p : P84A.Regular c.d c.J (P84A.base c.G ℓ))
    (h : P84A.Ready c.d c.J V c.G ℓ i j) :
    c.slice f V j ℓ = c.density f i ℓ := by
  unfold slice
  rw [Finset.sum_eq_single i,if_pos h]
  · exact fun k _ ne => if_neg fun z => ne (z.2.unique p h.2)
  · simp

theorem some_word (h : c.slice f V j ℓ ≠ 0) :
    ∃ i, P84A.Ready c.d c.J V c.G ℓ i j ∧ c.density f i ℓ ≠ 0 := by
  obtain ⟨i,_,y⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at y
  next z => exact ⟨i,z,y⟩
  exact False.elim (y rfl)

#print axioms check_meas
#print axioms density_borel
#print axioms ledger_borel
#print axioms mass_value
#print axioms density_valid
#print axioms split_word
#print axioms pick_word
#print axioms some_word
end P84T.Arena
