/-
The actual C prefix on this torus. All bounds here use only earlier levels.
-/
import FH.Cut_Cost
import FH.Marks_Price
import FH.Plus_Induction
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

def energy (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J)
    (G : Finset (MkB d J)) (ω : HB d J) : ℝ :=
  (((s.S d J hor k).1).on (cls' V.1) 0 ω G).re

def dens (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J)
    (G : Finset (MkB d J)) (ω : HB d J) : ℝ≥0∞ :=
  er (Real.exp (energy s k hor V G ω))

def countE (G : Finset (MkB d J)) : ℕ := (G.filter fun z => z.head = true).card

theorem dens_meas (hv : s.Valid) (prev : ∀ j < k, s.Good j) (hp : s.Period k d J)
    (hor : Bool) (V : CbB d J) (G : Finset (MkB d J)) :
    Measurable (dens s k hor V G) := by
  have pr := hv.prior hp hor prev
  have hm : Measurable fun ω : HB d J => ((s.S d J hor k).1).on (cls' V.1) 0 ω G := by
    unfold Pot.on
    apply meas_tsum
    intro a
    split_ifs
    · exact measurable_const
    · exact (pr.pot a).2.2.2.2.2.2 G 0
  exact (Real.measurable_exp.comp (Complex.measurable_re.comp hm)).ennreal_ofReal

theorem price160 (hv : s.Valid) : 160 * s.c.C4 ≤ s.q.R₀ := by
  have h : 2 ≤ FH.R6.CN.charge s.c := by
    unfold FH.R6.CN.charge
    have h := one_le_pow₀ (show 1 ≤ 211 * s.c.ϱ by linarith [hv.hc.r.1]) (n:=12)
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right (show 160 ≤ 80 * FH.R6.CN.charge s.c by linarith)
    (by linarith [hv.hc.pos.2.2.2.2])) hv.ho

theorem erase (hv : s.Valid) (prev : ∀ j < k, s.Good j) (hp : s.Period k d J)
    (hs : Spn (s.initial d J hor) (cls' V.1) G)
    (hG : ∀ z ∈ G, z.cell ∈ cls' V.1) (ω : HB d J) :
    energy s k hor V G ω ≤ energy s k hor V ∅ ω + (countE G : ℝ) / 4 := by
  have pr := hv.prior hp hor prev
  have hc := FH.R6.CN.thin_ok hv.hc hv.hA
  have h := FH.RiskH.Prim.erase_cost hc hv.h1 pr.c17 pr.pot (price160 hv)
    (cls' V.1) (y:=0) (by rw [norm_zero]; exact (del0 hc hv.h1 k).le) ω G hs hG
  have h' := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re] at h'
  exact sub_le_iff_le_add'.mp h'

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.dens_meas
#print axioms FH.RiskH.Marked.erase

