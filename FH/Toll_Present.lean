/-
Toll, part 2. The two comparisons of weighted kernels with Above and Below required only at Fine
histories. The density is replaced by 0 (marked side) or ⊤ (unmarked side) at the other histories.
The kernel of a Fine record does not charge them (fine_iff). At g = 0 this is where the zero weight
of a filling with a free pin is used, so no bound of the torus energy is asked there.
-/
import FH.Toll_Energy
import FH.Cut_Present
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.R6 FH.R6.CN FH.RiskH.NP.General FH.RiskH.NP.Part FH.RiskH.Bridge Classical
open FH.RiskH.Marked (energy dens countE ordinary units Presents rawM filled Covers
  pres_eq priced unpriced Interior fl)
open FH.RiskH.Prim (Zplain)
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ} {hor : Bool}
variable {V : CbB d J} {G : Finset (MkB d J)} {e : ExB d J}
variable {Γ : FHG.Graph} {ξ : FHG.ExtM} {C : ℝ} {A : HB d J → ℝ≥0∞} {f : FHG.FreeList → ℝ≥0∞}

/-- Marked.Above at Fine histories only. -/
def Above (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (G : Finset (MkB d J))
    (e : ExB d J) (Γ : FHG.Graph) (ξ : FHG.ExtM) (C : ℝ) : Prop :=
  ∀ n (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) w (σ : Equiv.Perm (Fin n)),
    ts ∈ Ti V.1 J n → Fresh e ts → StrictMono ((liftClock V.1 J ∘ ts) ∘ σ) →
    ∀ ha : Can J (filled V G e ev w ts), Kin V.1 J e.1 e.2.1 (filled V G e ev w ts) →
      Fine s.g (filled V G e ev w ts) →
      energy s k hor V ∅ ⟨_,ha⟩ ≤ C + (countE G : ℝ) / 2 +
        ordinary s k V.1 ξ (rcB V.1 e) (rawM V e (units V.1 Γ) ev ts σ)

/-- Marked.Below at Fine histories only. -/
def Below (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (e : ExB d J)
    (ξ : FHG.ExtM) (C : ℝ) : Prop :=
  ∀ n (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) w (σ : Equiv.Perm (Fin n)),
    ts ∈ Ti V.1 J n → Fresh e ts → StrictMono ((liftClock V.1 J ∘ ts) ∘ σ) →
    ∀ ha : Can J (joined V e ev w ts), Kin V.1 J e.1 e.2.1 (joined V e ev w ts) →
      Fine s.g (joined V e ev w ts) →
      C + ordinary s k V.1 ξ (rcB V.1 e) (raw V e ev ts σ) ≤ energy s k hor V ∅ ⟨_,ha⟩

theorem Above.of (h : Marked.Above s k hor V G e Γ ξ C) : Above s k hor V G e Γ ξ C :=
  fun n ts ev w σ a b c ha hk _ => h n ts ev w σ a b c ha hk
theorem Below.of (h : Marked.Below s k hor V e ξ C) : Below s k hor V e ξ C :=
  fun n ts ev w σ a b c ha hk _ => h n ts ev w σ a b c ha hk

/-- An integral against the kernel of a Fine record only sees Fine histories. -/
theorem same (he : Fine s.g e.2.2.1) (V : CbB d J) (G : Finset (MkB d J))
    (D : HB d J → ℝ≥0∞) (a : ℝ≥0∞) :
    ∫⁻ ω : HB d J, D ω ∂kerC s.P s.g V.1 G e =
      ∫⁻ ω : HB d J, (if ω ∈ chosen s.g d J then D ω else a) ∂kerC s.P s.g V.1 G e := by
  refine lintegral_congr_ae ?_
  filter_upwards [fine_iff s.P s.g V.1 G e] with ω h
  exact (if_pos (h.mpr he)).symm

theorem numerator (hv : s.Valid) (prev : ∀ j < k, General.Good s j)
    (hp : s.Period k d J) (h : adC s.P s.g V.1 e) (hfe : Fine s.g e.2.2.1)
    (hs : Spn (s.initial d J hor) (cls' V.1) G)
    (hG : ∀ z ∈ G, z.cell ∈ cls' V.1) (hi : Interior V.1 G)
    (hu : Presents V G Γ) (hc : Above s k hor V G e Γ ξ C)
    (hA : Measurable A) (hf : Covers V G e A f) :
    (∫⁻ ω : HB d J, dens s k hor V G ω * A ω ∂kerC s.P s.g V.1 G e) ≤
      er (Real.exp (C + 3 * countE G / 4)) *
        Zplain s.P s.g (s.Φ k) ξ V.1 (rcB V.1 e) Γ f := by
  rw [Zplain,pres_eq,hu.src,same hfe V G _ 0]
  have eq : (fun ω : HB d J => if ω ∈ chosen s.g d J then dens s k hor V G ω * A ω else 0) =
      fun ω => (if ω ∈ chosen s.g d J then dens s k hor V G ω else 0) * A ω := by
    funext ω; split_ifs <;> simp
  rw [eq]
  refine priced h hv.hg hi hu.unit ((dens_ext hv prev hp hor V G 0).mul hA) ?_
  intro n ts ev w σ ht he hσ ha hk
  by_cases hF : Fine s.g (filled V G e ev w ts)
  · rw [if_pos (show (⟨_,ha⟩ : HB d J) ∈ chosen s.g d J from hF)]
    have he' := hc n ts ev w σ ht he hσ ha hk hF
    have hm := erase hv prev hp hs hG (ω:=⟨_,ha⟩) hF
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      (hf n ts ev w σ ht he hσ ha hk)
    unfold ordinary at he'
    linarith only [hm,he']
  · rw [if_neg (show (⟨_,ha⟩ : HB d J) ∉ chosen s.g d J from hF),zero_mul]
    exact zero_le _

theorem denominator (hv : s.Valid) (prev : ∀ j < k, General.Good s j)
    (hp : s.Period k d J) (h : adC s.P s.g V.1 e) (hfe : Fine s.g e.2.2.1)
    (hr : Realized (s.M d J hor) V e) (hd : Below s k hor V e ξ C) :
    er (Real.exp C) * FHG.Zo s.P s.g 0 (s.Φ k) ξ V.1 (rcB V.1 e) ≤
      ∫⁻ ω : HB d J, dens s k hor V ∅ ω ∂kerC s.P s.g V.1 ∅ e := by
  rw [same hfe V ∅ _ ⊤]
  refine unpriced h hr (dens_ext hv prev hp hor V ∅ ⊤) ?_
  intro n ts ev w σ ht he hσ ha hk
  by_cases hF : Fine s.g (joined V e ev w ts)
  · rw [if_pos (show (⟨_,ha⟩ : HB d J) ∈ chosen s.g d J from hF)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hd n ts ev w σ ht he hσ ha hk hF))
  · rw [if_neg (show (⟨_,ha⟩ : HB d J) ∉ chosen s.g d J from hF)]
    exact le_top

end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.numerator
#print axioms FH.RiskH.NP.Toll.denominator
