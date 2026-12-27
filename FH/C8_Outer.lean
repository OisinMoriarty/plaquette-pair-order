/-
The second gluing in D.17′. Integrate the physical core crossings with their exact rate. No uniform choice of a shell across time vectors is needed.
-/
import FH.C8_Datum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
variable {Q Qc : Box} {S : State} {e : Ext} {lam : Record} {d : CoreDatum} {ts : Fin d.n → ℝ}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)} {x y L : ℝ}

def mass (S : State) (Qc : Box) (d : CoreDatum) (ts : Fin d.n → ℝ) :=
  er ((S.P.τ / 2) ^ d.n) * Zfree S 0 .open_ Qc (d.rcd ts)

def term (S : State) (e : Ext) (Q Qc : Box) (lam : Record) (c : Code) :=
  ∫⁻ t in Sx Q.t0 Q.t1 c.1, HX.Sh.ind (∀ i, Kc Qc (t i) (c.2 i)) *
    rest S e Q Qc lam (lst t c.2)

theorem partition_core (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ) (Q Qc : Box) (e : Ext) (lam : Record) :
    ∑' c, term S e Q Qc lam c = Zfree S 0 e Q lam := by
  have hw : MM (wt S e Q lam) := wk_mm hP hM _ _ _ _ _
  rw [zfree_J]
  change _ = J Q.t0 Q.t1 (wt S e Q lam)
  rw [shuffleT hw _ _ (Kc_meas Qc)]
  refine (ENNReal.tsum_sigma (β := fun n => Fin n → FreeEvent)
    (fun n p => term S e Q Qc lam ⟨n,p⟩)).trans ?_
  simp only [term,rest,lst_ms]

theorem one_core (ht : Q.t0 ≤ Qc.t0) (hu : Qc.t1 ≤ Q.t1)
    {A : Set (Fin d.n → ℝ)} (ha : MeasurableSet A) (hd : d.Ok Qc)
    (hs : ∀ ts ∈ A, StrictMono ts ∧ WellFormed Qc (d.rcd ts) ∧
      er (Real.exp x) * mass S Qc d ts ≤ rest S e Q Qc lam (lst ts (moves d))) :
    er (Real.exp x) * (∫⁻ ts in A, mass S Qc d ts) ≤ term S e Q Qc lam (code d) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hA : A ⊆ Sx Q.t0 Q.t1 d.n := fun ts hts =>
    ⟨(hs ts hts).1, fun i => ⟨lt_of_le_of_lt ht (times (hs ts hts).2.1 i).1,
      lt_of_lt_of_le (times (hs ts hts).2.1 i).2 hu⟩⟩
  refine le_trans ?_ (lintegral_mono_set hA)
  refine setLIntegral_mono' ha fun ts hts => ?_
  dsimp only [code]
  rw [ind_t (kc hd (hs ts hts).2.1), one_mul]
  exact (hs ts hts).2.2

def wordLoss (Qc : Box) := Qc.sites.card * Real.log 16

theorem word_factor : er (Real.exp (wordLoss Qc)) = 16 ^ Qc.sites.card := by
  rw [wordLoss, Real.exp_nat_mul,Real.exp_log (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

theorem glue (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ)
    (ht : Q.t0 ≤ Qc.t0) (hu : Qc.t1 ≤ Q.t1) (hl : wordLoss Qc ≤ L)
    (hin : ∀ i ∈ F, ∀ j ∈ F, dat i = dat j → i = j)
    (hd : ∀ i ∈ F, (dat i).Ok Qc ∧ MeasurableSet (G i) ∧ ∀ t ∈ G i, StrictMono t ∧
      WellFormed Qc ((dat i).rcd t) ∧
      er (Real.exp x) * mass S Qc (dat i) t ≤ rest S e Q Qc lam (lst t (moves (dat i))))
    (hy : lower y (∑ i ∈ F, ∫⁻ t in G i, mass S Qc (dat i) t)) :
    lower (y + x - L) (Zfree S 0 e Q lam) := by
  have hl' : er (Real.exp (wordLoss Qc)) ≠ 0 := by positivity
  refine low_of ((ENNReal.mul_le_mul_left hl' ENNReal.ofReal_ne_top).mp ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (show wordLoss Qc + (y + x - L) ≤ x + y by linarith))) ?_
  rw [Real.exp_add, ENNReal.ofReal_mul (by positivity), word_factor, ← partition_core hP hM Q Qc]
  refine (mul_le_mul_left' (of_lower hy) _).trans ?_
  rw [Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum fun i hi => one_core ht hu (hd i hi).2.1 (hd i hi).1 (hd i hi).2.2)
    (code_sum Qc F dat (fun i hi => (hd i hi).1) hin (term S e Q Qc lam))
end FH.C8
#print axioms FH.C8.glue
