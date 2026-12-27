/-
Pointwise marked comparison, with prescribed-source amplitudes and potential
terms retained exactly. The ordinary test may be arbitrary.
-/
import FH.Cut_Good
import FH.Cut_Rotate
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Marked
open FH.R6 FH.RiskH.Bridge Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {Q : Box} {g : ℝ} {V : CbB d J} {e : ExB d J}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)
variable {U : List Timed} {f : FHG.FreeList → ℝ≥0∞} {φ : History → ℝ} {H : Hs d → ℝ≥0∞}
open FH.HX.Sh

def fl (Q : Box) (J : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ev0 Q) (σ : Equiv.Perm (Fin n)) :
    FHG.FreeList := ⟨n,(liftClock Q J ∘ ts) ∘ σ,fun i => (ev (σ i)).1⟩

def upper (P : Params) (g : ℝ) (Q : Box) (lam : Record) (U : List Timed)
    (m : ℕ) (φ : History → ℝ) (f : FHG.FreeList → ℝ≥0∞)
    (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ev0 Q) : ℝ≥0∞ :=
  er (g ^ m) * (weight P g 0 φ Q lam.wlo lam.whi (lam.timed ++ U) ts (fun i => (ev i).1) *
    f ⟨n,ts,fun i => (ev i).1⟩)

/-- Only compare on contributing fillings and with the free labels in sorted open-box order. -/
def Compared (V : CbB d J) (G : Finset (MkB d J)) (e : ExB d J)
    (U : List Timed) (H : Hs d → ℝ≥0∞) (φ : History → ℝ) (f : FHG.FreeList → ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d)
    (σ : Equiv.Perm (Fin n)), ts ∈ Ti V.1 J n → Fresh e ts →
    StrictMono ((liftClock V.1 J ∘ ts) ∘ σ) → Can J (filled V G e ev w ts) →
    Kin V.1 J e.1 e.2.1 (filled V G e ev w ts) →
    H (filled V G e ev w ts) ≤
      er (Real.exp (φ ⟨(rcB V.1 e).wlo,chron (rawM V e U ev ts σ)⟩)) * f (fl V.1 J ts ev σ)

theorem pay_aux (X Y Z c : ℝ) (hc : 0 ≤ c) (f : ℝ≥0∞) :
    er (X * c * Real.exp Y) * (er (Real.exp Z) * f) =
    er c * (er (X * Real.exp (Y + Z)) * f) := by
  rw [← mul_assoc,er,er,← ENNReal.ofReal_mul' (Real.exp_pos _).le,
    ← mul_assoc,er,er,← ENNReal.ofReal_mul hc,Real.exp_add]
  congr 2
  ring

theorem pay (h : adC P g V.1 e) (hg : 0 ≤ g) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (hc : Compared V G e U H φ f) (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts)
    (hs : StrictMono ((liftClock V.1 J ∘ ts) ∘ σ)) (ev : Fin n → Ev0 V.1)
    (w : SeamW V.1 J d) :
    weightTor P g V G e H ev w ts ≤ upper P g V.1 (rcB V.1 e) U (srcs G) φ f n
      ((liftClock V.1 J ∘ ts) ∘ σ) (ev ∘ σ) := by
  unfold weightTor Kf
  split_ifs with hK
  · obtain ⟨ha,hk⟩ := hK
    have hv := (good h hG hU ht hf ha hk σ).1
    have hok : ∀ i, ((ev ∘ σ) i).1.ok V.1.sites := fun i => (ev (σ i)).2
    have hp : (∏ i, amplitude P g ((ev ∘ σ) i).1) = ∏ i, amplitude P g (ev i).1 :=
      Equiv.prod_comp σ (fun i => amplitude P g (ev i).1)
    refine le_trans (mul_le_mul_of_nonneg_left (hc _ _ _ w σ ht hf hs ha hk) (zero_le _))
      (le_of_eq ?_)
    unfold Din upper weight
    simp only [hok,implies_true,true_and,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
      add_zero,hp]
    rw [filled_amp P g hG h.1 ht ev w,← occupation_eq h hG hU ht hf ha hk σ]
    split_ifs
    · exact pay_aux _ _ _ _ (pow_nonneg hg _) _
    · exact absurd hv (by assumption)
  · exact zero_le _

theorem seam_bound (h : adC P g V.1 e) (hg : 0 ≤ g) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (hc : Compared V G e U H φ f) (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts)
    (ev : Fin n → Ev0 V.1) :
    (∑' w, weightTor P g V G e H ev w ts) ≤
      up (upper P g V.1 (rcB V.1 e) U (srcs G) φ f) (ms (liftClock V.1 J ∘ ts) ev) := by
  have inj : Function.Injective (liftClock V.1 J ∘ ts) :=
    fun i j he => ht.1.2.injective (clock_inj V.1 (ht.1.1 i) (ht.1.1 j) he)
  obtain ⟨σ,hσ,_⟩ := sort_unique inj
  rw [← ms_equiv σ _ ev,up_eq _ _ hσ,
    tsum_eq_single (seamLetters V e (chron (rawM V e U ev ts σ))) (fun w hw => ?_)]
  · exact pay h hg hG hU hc ht hf hσ ev _
  · exact if_neg (fun H => hw (good h hG hU ht hf H.1 H.2 σ).2)

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.seam_bound

