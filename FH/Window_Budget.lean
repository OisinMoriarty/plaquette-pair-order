/-
On a parent with enough remaining graph or flag allowance, the two
absolute errors can be paid without reconstructing an exterior.
-/
import FH.Window_Open
import FH.Trials_Bridge
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Window
open FH.R6 FH.R6.CN FH.BR Classical
variable {c : Cst} {R₀ : ℝ} {j k : ℕ}
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (er V3)
variable {s : Data} {n : ℕ}
variable {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool}
variable {V : CbB d J} {e : ExB d J} {G : Finset (MkB d J)}
variable {x : Fin n → V3} {ρ : Fin n → ℝ} {Γ : FHG.Graph}

open FH.RiskH.Prim (Zplain)
variable {L : ℝ} {A : HB d J → ℝ≥0∞} {Fl : List FHG.Flag}

def Paid (s : Data) (k : ℕ) (G : Finset (MkB d J)) (L : ℝ) : Prop :=
  4 * err s k ≤ (9/10) * countE G + (1 - s.c.ccl) * L

theorem top (hv : s.Valid) (prev : ∀ j < k, s.Good j) (hp : s.Period k d J)
    (h : Input s k hor V e G x ρ) (hg : Presents V G Γ) (hA : Measurable A)
    {f : FHG.FreeList → ℝ≥0∞} (hf : Covers V G e A f) :
    (∫⁻ ω : HB d J, dens s k hor V G ω * A ω ∂kerC s.P s.g V.1 G e) ≤
      er (Real.exp (2 * err s k)) *
        Zplain s.P s.g (s.Φ k) .open_ V.1 (rcB V.1 e) Γ f := by
  rw [Zplain,pres_eq,hg.src]
  refine priced h.adm hv.hg h.interior hg.unit ((dens_meas hv prev hp hor V G).mul hA) ?_
  intro n ts ev w σ ht he hσ ha hk
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    (hf n ts ev w σ ht he hσ ha hk)
  let l : History := ⟨(rcB V.1 e).wlo,chron (rawM V e (units V.1 Γ) ev ts σ)⟩
  exact le_trans (abs_le.mp (tor hv prev hp h ⟨_,ha⟩ G)).2
    (by linarith only [(abs_le.mp (free hv prev h l)).1])

theorem bottom (hv : s.Valid) (prev : ∀ j < k, s.Good j) (hp : s.Period k d J)
    (h : Input s k hor V e G x ρ) :
    er (Real.exp (-(2 * err s k))) *
        FHG.Zo s.P s.g 0 (s.Φ k) .open_ V.1 (rcB V.1 e) ≤
      ∫⁻ ω : HB d J, dens s k hor V ∅ ω ∂kerC s.P s.g V.1 ∅ e := by
  refine denominator hv prev hp h.adm h.realized ?_
  intro n ts ev w σ ht he hσ ha hk
  let l : History := ⟨(rcB V.1 e).wlo,chron (raw V e ev ts σ)⟩
  unfold Marked.ordinary
  exact le_trans (by linarith only [(abs_le.mp (free hv prev h l)).2])
    (abs_le.mp (tor hv prev hp h ⟨_,ha⟩ ∅)).1

omit [NeZero d] [NeZero J] in
theorem balance (hc : Scales s) (hb : Paid s k G L) (hE : Γ.E ≤ countE G)
    {D T Z Z₀ Z₁ : ℝ≥0∞}
    (h1 : T ≤ er (Real.exp (2 * err s k)) * Z)
    (h2 : Z ≤ er (Real.exp ((Γ.E : ℝ) / 10)) * Z₀)
    (h3 : Z₀ ≤ er (Real.exp ((s.q.Λ + 1) * Γ.E - L)) * Z₁)
    (h4 : er (Real.exp (-(2 * err s k))) * Z₁ ≤ D) :
    T ≤ D * unitPrice s G L := by
  refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
    (zero_le _))) (zero_le _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (zero_le _))
  rw [← mul_assoc,← mul_assoc,mul_right_comm (er (Real.exp (-(2 * err s k))))]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le _)
  unfold unitPrice er
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h' : (Γ.E:ℝ) ≤ countE G := Nat.cast_le.mpr hE
  have h₁ := mul_le_mul_of_nonneg_left h' (show 0 ≤ s.q.Λ+1 by linarith [hc.lam])
  have h₂ := mul_le_mul_of_nonneg_right hc.up (Nat.cast_nonneg (countE G) (α:=ℝ))
  unfold Paid at hb
  linarith only [h',h₁,h₂,hb]

theorem fixed (hv : s.Valid) (prev : ∀ j < k, s.Good j) (hp : s.Period k d J)
    (hc : Scales s) (lc : s.LC k)
    (h : Input s k hor V e G x ρ) (hg : Presents V G Γ)
    (hb : Paid s k G L) (hA : Measurable A) (hf : Fits s V.1 Fl L)
    (ht : Covers V G e A (prob s V.1 (rcB V.1 e) Γ Fl)) :
    (∫⁻ ω : HB d J, dens s k hor V G ω * A ω ∂kerC s.P s.g V.1 G e) ≤
      (∫⁻ ω : HB d J, dens s k hor V ∅ ω ∂kerC s.P s.g V.1 ∅ e) * unitPrice s G L :=
  balance hc hb hg.cnt (top hv prev hp h hg hA ht)
    (FH.RiskH.Prim.zplain_cost hv prev _ _ _ hg.ok.noiso _ _)
    (graph_lc hv lc h.lo h.hi h.adm hg (ξ:=.open_) trivial hf)
    (bottom hv prev hp h)

end FH.RiskH.Window
#print axioms FH.RiskH.Window.fixed
