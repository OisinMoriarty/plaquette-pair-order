/-
Converting a graph certificate and two explicit pathwise comparisons into
comparisons of weighted kernels. Every expected price is visible in the types.
-/
import FH.Cut_Energy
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
open FH.R6.CN (Data Realized)
open FH.RiskH.Prim (Zplain)
variable {s : Data} {k : ℕ}
variable {Γ : FHG.Graph} {ξ : FHG.ExtM} {C L : ℝ}
variable {A : HB d J → ℝ≥0∞} {Fl : List FHG.Flag}

def units (Q : Box) (Γ : FHG.Graph) :=
  ((List.finRange Γ.N).filter fun v => decide ((Γ.node v).In Q)).filterMap fun v => (Γ.node v).timed?

omit [NeZero J] in
theorem pres_eq (Q : Box) (e : ExB d J) (Γ : FHG.Graph) :
    FHG.presG Q (rcB Q e) Γ = (rcB Q e).timed ++ units Q Γ := by
  unfold FHG.presG Record.timed units
  rw [List.filter_eq_self.mpr (fun a ha => decide_eq_true (by rw [rcB_half Q e a ha]; decide))]

structure Presents (V : CbB d J) (G : Finset (MkB d J)) (Γ : FHG.Graph) : Prop where
  unit : Units V.1 G (units V.1 Γ)
  src : FHG.nSrc V.1 Γ = srcs G
  cnt : Γ.E ≤ countE G
  ok : FHGR.U.GraphW V.1 Γ
  full : ∀ e, FHG.Full V.1 Γ e
  deep : ∀ v, V.1.gdeep (FHG.pt (Γ.node v)) (V.1.s / 6)

def ordinary (s : Data) (k : ℕ) (Q : Box) (ξ : FHG.ExtM) (lam : Record) (l : List Timed) :=
  FHG.PhiOnM (s.Φ k) Q ξ [] ⟨lam.wlo,chron l⟩

/-- On the marked side the energy comparison has room for an extra error of
half a unit per retained head, even after both mark-erasure costs. -/
def Above (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (G : Finset (MkB d J))
    (e : ExB d J) (Γ : FHG.Graph) (ξ : FHG.ExtM) (C : ℝ) : Prop :=
  ∀ n (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) w (σ : Equiv.Perm (Fin n)),
    ts ∈ Ti V.1 J n → Fresh e ts → StrictMono ((liftClock V.1 J ∘ ts) ∘ σ) →
    ∀ ha : Can J (filled V G e ev w ts), Kin V.1 J e.1 e.2.1 (filled V G e ev w ts) →
      energy s k hor V ∅ ⟨_,ha⟩ ≤ C + (countE G : ℝ) / 2 +
        ordinary s k V.1 ξ (rcB V.1 e) (rawM V e (units V.1 Γ) ev ts σ)

def Below (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (e : ExB d J)
    (ξ : FHG.ExtM) (C : ℝ) : Prop :=
  ∀ n (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) w (σ : Equiv.Perm (Fin n)),
    ts ∈ Ti V.1 J n → Fresh e ts → StrictMono ((liftClock V.1 J ∘ ts) ∘ σ) →
    ∀ ha : Can J (joined V e ev w ts), Kin V.1 J e.1 e.2.1 (joined V e ev w ts) →
      C + ordinary s k V.1 ξ (rcB V.1 e) (raw V e ev ts σ) ≤ energy s k hor V ∅ ⟨_,ha⟩

def Covers (V : CbB d J) (G : Finset (MkB d J)) (e : ExB d J)
    (A : HB d J → ℝ≥0∞) (f : FHG.FreeList → ℝ≥0∞) : Prop :=
  ∀ n (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) w (σ : Equiv.Perm (Fin n)),
    ts ∈ Ti V.1 J n → Fresh e ts → StrictMono ((liftClock V.1 J ∘ ts) ∘ σ) →
    ∀ ha : Can J (filled V G e ev w ts), Kin V.1 J e.1 e.2.1 (filled V G e ev w ts) →
      A ⟨_,ha⟩ ≤ f (fl V.1 J ts ev σ)

theorem numerator (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (hp : s.Period k d J) (h : adC s.P s.g V.1 e)
    (hs : Spn (s.initial d J hor) (cls' V.1) G)
    (hG : ∀ z ∈ G, z.cell ∈ cls' V.1) (hi : Interior V.1 G)
    (hu : Presents V G Γ) (hc : Above s k hor V G e Γ ξ C)
    (hA : Measurable A) (hf : Covers V G e A f) :
    (∫⁻ ω : HB d J, dens s k hor V G ω * A ω ∂kerC s.P s.g V.1 G e) ≤
      er (Real.exp (C + 3 * countE G / 4)) *
        Zplain s.P s.g (s.Φ k) ξ V.1 (rcB V.1 e) Γ f := by
  rw [Zplain,pres_eq,hu.src]
  refine priced h hv.hg hi hu.unit ((dens_meas hv prev hp hor V G).mul hA) ?_
  intro n ts ev w σ ht he hσ ha hk
  have he' := hc n ts ev w σ ht he hσ ha hk
  have hm := erase hv prev hp hs hG ⟨_,ha⟩
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    (hf n ts ev w σ ht he hσ ha hk)
  unfold ordinary at he'
  linarith only [hm,he']

theorem denominator (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (hp : s.Period k d J) (h : adC s.P s.g V.1 e)
    (hr : Realized (s.M d J hor) V e) (hd : Below s k hor V e ξ C) :
    er (Real.exp C) * FHG.Zo s.P s.g 0 (s.Φ k) ξ V.1 (rcB V.1 e) ≤
      ∫⁻ ω : HB d J, dens s k hor V ∅ ω ∂kerC s.P s.g V.1 ∅ e := by
  refine unpriced h hr (dens_meas hv prev hp hor V ∅) ?_
  intro n ts ev w σ ht he hσ ha hk
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hd n ts ev w σ ht he hσ ha hk))

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.numerator
#print axioms FH.RiskH.Marked.denominator

