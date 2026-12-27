/-
Summing over all the extra event fibres bounds each rooted core kernel by the reference torus partition function.
-/
import FH.RS16_Pay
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

theorem density_integral (P : Params) (g : ℝ) (β : Fin 3 → ℝ) (Z : FHG.MPot)
    (hd : 2 ≤ d) (w : Word) :
    J 0 d (FH.HX.Sh.up (density P g β Z d (perW (pick d w)))) ≤ FHG.Zper P g (FHG.Fld.of β) Z d d := by
  have q1 : (tbox d d).t1 = d := by simp [tbox,Box.t1,show 0 < d by omega]
  have sx : ∀ n, simplex (tbox d d) n = Sx 0 d n := fun n => by unfold simplex Sx;rw [q1];rfl
  have x0 : edgeXT FHG.Graph.empty (FHG.Fld.of β).vec = 0 := Finset.sum_eq_zero fun e _ => Fin.elim0 e
  have c0 : (Finset.univ.filter fun v => (FHG.Graph.empty.node v).src ≠ 0).card = 0 := by
    rw [Finset.card_eq_zero];exact Finset.eq_empty_of_forall_notMem fun v => Fin.elim0 v
  rw [J_up,FHG.Zper,FHG.ZT,x0,c0,pow_zero,Real.exp_zero,mul_one,
    show FHG.er 1 = 1 from ENNReal.ofReal_one,one_mul]
  simp only [mul_one,sx]
  let f := fun z : Fin d × Fin d → Letter =>
    ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
      ∫⁻ ts in Sx 0 d n, density P g β Z d (perW z) n ts ev
  exact Finset.single_le_sum (f:=f) (fun _ _ => zero_le _) (Finset.mem_univ (pick d w))

theorem embed (hμ : |P.μ| ≤ 1) (hν : |P.ν| ≤ 6) (hb : FHG.n3 β ≤ 1)
    (h₀ : 0 ≤ z₀) (hz : z₀ ≤ Real.exp (-h)) (ha : 0 ≤ h)
    (hZ : FHGR.U.PotOkM ε₀ Z) (hD : 0 < D) (hq : 0 < Cq) (f : Frame Q d) (w v : Word) :
    Fixed P z₀ β (bare Z) Q w v D Cq Ce ≤
      er (Real.exp (fullCharge P D Cq Ce h d)) * FHG.Zper P (Real.exp (-h)) (FHG.Fld.of β) Z d d := by
  have mG : MM (FH.HX.Sh.up (density P (Real.exp (-h)) β Z d (perW (pick d w)))) :=
    up_meas _ (fun n ev => FH.P.weightT_meas hZ.toPotOkM P _ d d _ (FHG.Fld.of β) ev)
  refine (fixed ha f mG hD hq (pay hμ hν hb h₀ hz ha hZ Q d w v)).trans ?_
  exact mul_le_mul_left' (density_integral _ _ _ _ f.hd _) _

theorem bare_ok (h : FHG.PotOkM P.ε₀ Z) : PotOk P (bare Z) where
  reads X H H' m := h.reads _ _ _ [] [] m rfl
  norm := by obtain ⟨B,p,r⟩ := h.norm;exact ⟨B,fun X H => p X H [],r⟩
  small := h.small
  periods o j X H a b := h.periods o j X H [] a b
  rev X H a := h.rev X H [] a
  nopin X H a := h.nopin X H [] a

#print axioms embed
#print axioms bare_ok
end FH.RS16
