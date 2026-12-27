/-
Apply the ordinary LC2 price at the same stage to a presented graph and flags.
-/
import FH.Cut_Present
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

def prob (s : Data) (Q : Box) (lam : Record) (Γ : FHG.Graph) (Fl : List FHG.Flag)
    (f : FHG.FreeList) : ℝ≥0∞ :=
  (Fl.map fun F => F.prob s.rk s.P (FHG.Hof s.g) ⟨Q,lam,Γ,f,false⟩).prod

structure Fits (s : Data) (Q : Box) (Fl : List FHG.Flag) (L : ℝ) : Prop where
  ok : FHG.FlagsOk s.P s.q.r₀ Q.s Q Fl
  deep : ∀ F ∈ Fl, Q.gdeep F.x (Q.s / 6)
  mass : L ≤ (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum

theorem graph_lc (hv : s.Valid) (lc : s.LC k)
    (hl : s.R k ≤ V.1.s) (hr : V.1.s ≤ 2 * s.R k) (h : adC s.P s.g V.1 e)
    (hu : Presents V G Γ) (he : FHGR.U.ExtOk ξ V.1 (rcB V.1 e))
    (hf : Fits s V.1 Fl L) :
    FHG.ZG s.P s.g 0 (s.Φ k) ξ V.1 (rcB V.1 e) Γ (prob s V.1 (rcB V.1 e) Γ Fl) ≤
      er (Real.exp ((s.q.Λ + 1) * Γ.E - L)) *
        FHG.Zo s.P s.g 0 (s.Φ k) ξ V.1 (rcB V.1 e) := by
  rw [hv.he k] at hl hr
  have hz := (lc V.1 (rcB V.1 e) ξ V.2.1 hl hr h.2.2 (rcB_half V.1 e) he).1 Γ Fl
    hu.ok hu.full hu.deep hf.ok hf.deep
  rw [FH.P.modelP_pref hv.hsub,one_mul] at hz
  exact hz.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_left hf.mass _))) (zero_le _))

theorem pay_total {K E Ccl ccl Λ : ℝ} (h0 : 0 ≤ E) (hEK : E ≤ K) (hΛ : 0 ≤ Λ)
    (hC : Λ + 2 ≤ Ccl) (hc : ccl ≤ 1) (hL : 0 ≤ L) :
    C + 3 * K / 4 + E / 10 + ((Λ + 1) * E - L) ≤ C + (Ccl * K - ccl * L) := by
  have h1 := mul_le_mul_of_nonneg_left hEK (show 0 ≤ Λ+1 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (h0.trans hEK)
  have h3 := mul_le_mul_of_nonneg_right hc hL
  linarith

def unitPrice (s : Data) (G : Finset (MkB d J)) (L : ℝ) : ℝ≥0∞ :=
  er (Real.exp (s.c.Ccl * countE G - s.c.ccl * L))

omit [NeZero d] [NeZero J] in
theorem settle (hΛ : 0 ≤ s.q.Λ) (hC : s.q.Λ + 2 ≤ s.c.Ccl)
    (hc : s.c.ccl ≤ 1) (hL : 0 ≤ L) (hE : Γ.E ≤ countE G)
    {D T Z Z₀ Z₁ : ℝ≥0∞}
    (h1 : T ≤ er (Real.exp (C + 3 * countE G / 4)) * Z)
    (h2 : Z ≤ er (Real.exp ((Γ.E : ℝ) / 10)) * Z₀)
    (h3 : Z₀ ≤ er (Real.exp ((s.q.Λ + 1) * Γ.E - L)) * Z₁)
    (h4 : er (Real.exp C) * Z₁ ≤ D) :
    T ≤ D * unitPrice s G L := by
  refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
    (zero_le _))) (zero_le _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (zero_le _))
  rw [← mul_assoc,← mul_assoc,mul_right_comm (er (Real.exp C))]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le _)
  unfold unitPrice er
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (pay_total (Nat.cast_nonneg _) (Nat.cast_le.mpr hE) hΛ hC hc hL))

theorem c12_fixed (hv : s.Valid) (prev : ∀ j < k, s.Good j) (hp : s.Period k d J)
    (lc : s.LC k) (hΛ : 0 ≤ s.q.Λ) (hC : s.q.Λ + 2 ≤ s.c.Ccl) (hc : s.c.ccl ≤ 1)
    (hl : s.R k ≤ V.1.s) (hr : V.1.s ≤ 2 * s.R k) (h : adC s.P s.g V.1 e)
    (hs : Spn (s.initial d J hor) (cls' V.1) G)
    (hG : ∀ z ∈ G, z.cell ∈ cls' V.1) (hi : Interior V.1 G)
    (hu : Presents V G Γ) (he : FHGR.U.ExtOk ξ V.1 (rcB V.1 e))
    (ha : Above s k hor V G e Γ ξ C) (hb : Below s k hor V e ξ C)
    (hL : 0 ≤ L) (hA : Measurable A) (hf : Fits s V.1 Fl L)
    (ht : Covers V G e A (prob s V.1 (rcB V.1 e) Γ Fl)) :
    (∫⁻ ω : HB d J, dens s k hor V G ω * A ω ∂kerC s.P s.g V.1 G e) ≤
      (∫⁻ ω : HB d J, dens s k hor V ∅ ω ∂kerC s.P s.g V.1 ∅ e) * unitPrice s G L := by
  by_cases hr' : Realized (s.M d J hor) V e
  · exact settle hΛ hC hc hL hu.cnt (numerator hv prev hp h hs hG hi hu ha hA ht)
      (FH.RiskH.Prim.zplain_cost hv prev _ _ _ hu.ok.noiso _ _)
      (graph_lc hv lc hl hr h hu he hf) (denominator hv prev hp h hr' hb)
  · rw [inactive hor h.1 hi hr',lintegral_zero_measure]
    exact zero_le _

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.c12_fixed

