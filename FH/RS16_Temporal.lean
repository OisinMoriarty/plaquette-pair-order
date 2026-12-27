/-
Pay the slope factor and temporal field on the difference in occupation and volume.
-/
import FH.RS16_Current
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

open FHG

open FH.BR
variable {X : Finset Cell} {Z : FHG.MPot} {ε₀ : ℝ} {H H' : History}

def plane (P : Params) (β : Fin 3 → ℝ) (Q : Box) (o : ℝ) : ℝ :=
  P.τ*P.μ*o + β 2*(o-P.ν*Q.vol)

theorem temporal_bound (f : Frame Q d) (hμ : |P.μ| ≤ 1) (hν : |P.ν| ≤ 6)
    (hb : FHG.n3 β ≤ 1) (h : |b-a| ≤ 3072*(d:ℝ)^2) :
    plane P β Q a ≤ plane P β (tbox d d) b + (3072*P.τ + 12288)*(d:ℝ)^2 := by
  have ha : |a-b| ≤ 3072*(d:ℝ)^2 := by rwa [abs_sub_comm]
  have hx : |P.τ * P.μ * (a-b)| ≤ P.τ * 1 * (3072*(d:ℝ)^2) := by
    rw [abs_mul,abs_mul,abs_of_pos P.hτ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hμ P.hτ.le) ha (abs_nonneg _)
      (mul_nonneg P.hτ.le zero_le_one)
  have hy : |β 2*((a-b)+P.ν*((tbox d d).vol-Q.vol))| ≤
      1*(3072*(d:ℝ)^2 + 6*(1536*(d:ℝ)^2)) := by
    rw [abs_mul]
    refine mul_le_mul ((abs_le_n3 _ _).trans hb) ((abs_add_le ..).trans ?_) (abs_nonneg _) zero_le_one
    rw [abs_mul]
    exact add_le_add ha (mul_le_mul hν f.vol (abs_nonneg _) (by norm_num))
  unfold plane
  linarith [(le_abs_self _).trans hx,(le_abs_self _).trans hy]

def price (P : Params) (d : ℕ) (D Ce : ℝ) :=
  (3072*P.τ + 20000)*(d:ℝ)^2 + 10*Ce*D^2

def score (P : Params) (β : Fin 3 → ℝ) (Q : Box)
    (ev : Fin n → FreeEvent) (o p : ℝ) :=
  P.τ * P.μ * o + ∑ i, β i * current P Q ev o i + p

theorem score_split (P : Params) (β : Fin 3 → ℝ) (Q : Box)
    (ev : Fin n → FreeEvent) (o p : ℝ) :
    score P β Q ev o p = plane P β Q o + ∑ i, mvE β (ev i) + p := by
  rw [score,cur_eq,plane];ring

theorem Complete.score (c : Complete Q d ts ev ct ce ot oe st se w v)
    (mono : StrictMono bt) (j : ms bt be = allEv ts ev ct ce ot oe st se)
    (bg : Budget D Cq Ce (List.ofFn ts))
    (hμ : |P.μ| ≤ 1) (hν : |P.ν| ≤ 6) (hb : FHG.n3 β ≤ 1) (hZ : FHGR.U.PotOkM ε₀ Z) :
    (∑ i, mvE β (ev i)) +
      score P β Q ce (FH.occupation Q w (insideList Q ts ev ct ce))
        (PhiOpen (bare Z) Q ⟨w,insideList Q ts ev ct ce⟩) ≤
    score P β (tbox d d) be (FH.P.TH d d (perW (pick d w)) bt be).occ
      (FHG.PhiT Z d d (perW (pick d w)) (b0 bt be) []) + price P d D Ce := by
  rw [score_split,score_split,price]
  have a := temporal_bound c.toFrame hμ hν hb (c.occupation mono j)
  linarith only [a,c.potential mono j hZ,c.spatial hb j bg,sq_nonneg (d:ℝ)]

#print axioms Complete.score
end FH.RS16
