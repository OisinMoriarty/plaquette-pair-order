/-
Closedness of the exact marked comparison at full exterior weights.
The admitted record has two nonintegral time faces. This supplies the
first two test clocks for any approaching sequence.
-/
import FH.Clip_NP_Glass_Fill
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret s.g d J} {b : ℕ → Ret s.g d J} {Y : ℕ → Set ℝ}
  {X : Finset (RC d J)} {G : Finset (MkB d J)}

variable {V : CbB d J} {e : ExB d J} {n : ℕ} {x : Fin n → FHG.V3} {ρ : Fin n → ℝ}
variable {W : HB d J → ℝ≥0∞}

variable {G₁ : Finset (MkB d J)}
def target (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (e : ExB d J)
    (G : Finset (MkB d J)) (x : Fin n → FHG.V3) (ρ : Fin n → ℝ) : Prop :=
  fill s k hor V G (miss (s.M d J hor) s.g G x ρ) e ≤
    (∫⁻ ω, Marked.dens s k hor V ∅ ω ∂kerC s.P s.g V.1 ∅ e) *
      Marked.unitPrice s G (Tests.total ρ)

theorem closed (hv : s.Valid) (hp : s.Period k d J) (hc : Tests.Scales s)
    (prev : ∀ i < k, General.Good s i)
    (h : Tests.Input s k hor V (extC V.1 a.1.1 G₁) G x ρ)
    (ct : (Tail Y)ᶜ.Countable) (cl : Clear J V.1 (Tail Y))
    (H : Approx Finset.univ Y a b)
    (lim : ∀ᶠ m in atTop, target s k hor V (extC V.1 (b m).1.1 G₁) G x ρ) :
    target s k hor V (extC V.1 a.1.1 G₁) G x ρ := by
  have left := converge hv hp hor prev (watch hv hp hc h) ct cl h.interior H G₁
  have right := converge hv hp hor prev (empty_watch V) ct cl (G:=∅)
    (fun z hz => (Finset.notMem_empty _ hz).elim) H G₁
  simp only [fill,mul_one] at right
  have r := ENNReal.Tendsto.mul_const (b:=Marked.unitPrice s G (Tests.total ρ)) right
    (.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto left r lim

theorem nonzero (J : ℕ) [NeZero J] {t : ℝ} (h : ∀ i : ℤ, η < |t - i|) :
    0 < md J t := by
  obtain ⟨i,hi⟩ := md_ex (J:=J) t
  by_contra! a
  have e : t - (↑(-(J:ℤ) * i) : ℝ) = 0 := by
    push_cast
    linarith [(md_pos (J:=J) t).1]
  have u := h (-(J:ℤ) * i)
  rw [e,abs_zero] at u
  norm_num [η] at u

theorem faces (h : Tests.Input s k hor V e G x ρ) : Clear J V.1 Set.univ := by
  have q := h.adm.2.2.2.2.1.1.1
  exact ⟨⟨nonzero J fun i => (q i).1, Set.mem_univ _⟩,
         ⟨nonzero J fun i => (q i).2, Set.mem_univ _⟩⟩

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.closed
#print axioms FH.RiskH.NP.Lens.faces
