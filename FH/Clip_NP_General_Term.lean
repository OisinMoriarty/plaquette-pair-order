/-
Every C.8 numerator, denominator, ratio and new potential is unchanged
on retained histories. No bounds on the constants and no legality
assumptions about prescribed marks are needed for these identities.
-/
import FH.Clip_NP_General_Keep
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Part
open FH.RiskH.Part
open FH.R5 FH.R6
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

open Classical
variable {E : M.Ext → Prop} (h : Cover M g S E) (U : Pot M) (F : Fam M g)
    (R : ℝ) (W j : ℕ) (c₀ δ : ℝ)
include h

theorem Cover.D (y : Fld) (Q : M.Cb) (e : M.Ext) (he : E e) :
    Dint (g:=g) (pot S U) y Q e = Dint (g:=g) U y Q e :=
  h.ker_int he Q ∅ fun ω => M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω ∅)

theorem Cover.N (L : Label M g) (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n)
    (e : M.Ext) (he : E e) :
    Nint (pot S U) (lab S L) y q i e = Nint U L y q i e := by
  unfold Nint
  apply integral_congr_ae
  filter_upwards with θ
  exact h.ker_int he (q.2 i) (L.marks θ.1) fun ω =>
    M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω (L.marks θ.1)) *
    L.f ω (L.marks θ.1) θ.1 θ.2 y *
    ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) ω (L.marks θ.1) : ℝ) : ℂ)

theorem Cover.ratio (L : Label M g) (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n)
    (ω : S) (G : ML M) :
    GAi (pot S U) (lab S L) y q i ω G = GAi U L y q i ω.1 G := by
  let e := M.ext (q.2 i) ω.1 G
  have he : E e := h.take _ _ _ ω.2
  change (if M.adm g (q.2 i) e then Nint (pot S U) (lab S L) y q i e /
      Dint (g:=g) (pot S U) y (q.2 i) e else 0) = _
  rw [h.N U L y q i e he,h.D (g:=g) U y _ e he]
  rfl

theorem Cover.term (L : Label M g) (ω : S) (G : ML M) (y : Fld) :
    GA (pot S U) (lab S L) R y ω G = GA U L R y ω.1 G := by
  apply congrArg (excl L R ω.1 G)
  apply integral_congr_ae
  filter_upwards with q
  exact Finset.sum_congr rfl fun i _ => h.ratio U L y _ i _ _

theorem Cover.V :
    Vpot (pot S U) (fam S F) R W j = pot S (Vpot U F R W j) := by
  unfold Vpot pot
  congr 1
  funext a ω G y
  exact h.term U R (F.lab a.1) ω G y

theorem Cover.res (Q : M.Cb) (y : Fld) (ω : S) (G : ML M) :
    resF (pot S U) (fam S F) R W j Q y ω G = resF U F R W j Q y ω.1 G := by
  unfold resF
  rw [h.V]
  rfl

end FH.RiskH.NP.Part
#print axioms FH.RiskH.NP.Part.Cover.V
#print axioms FH.RiskH.NP.Part.Cover.res
