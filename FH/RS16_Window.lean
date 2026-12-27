/-
Window geometry, small field, and the G30 rate comparison with twice the pin exponent of the enclosing square.
-/
import FH.RS16_Cost
import FH.RS16_Rate
import FH.U_T3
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
variable {X : Finset Cell} {Z : FHG.MPot} {ε₀ : ℝ} 

variable {κ κ' C : ℝ}

open FHGR.U FH.T.U
variable {Cs ps : ℝ}

theorem window {e : ℝ} (he : 0 < e) (he1 : e ≤ 1/20) (hd : 2 ≤ D) (hD : 256/e ≤ D)
    (hc : Q.IsCube) (hl : (Q.L1:ℝ) = Q.s)
    (h₁ : (1-3*e)*D ≤ Q.s) (h₂ : Q.s ≤ (1-2*e)*D)
    (d0 : d = Q.L1 + 2*1*b₀) :
    D/2 ≤ d ∧ (d:ℝ) ≤ D ∧ Q.sites.card ≤ d^2 := by
  change d = Q.L1+512 at d0
  have r : (d:ℝ) = Q.s+512 := by rw [d0];push_cast;rw [hl]
  have a := (div_le_iff₀ he).mp hD
  refine ⟨by nlinarith,by linarith,?_⟩
  rw [Box.sites,Finset.card_product,Int.card_Ico,Int.card_Ico,← hc.2.1,d0]
  simp only [add_sub_cancel_left,Int.toNat_natCast,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem rate (hd : (d:ℝ) ≤ D) (hD : 0 < D)
    (hκ : 0 < κ) (h : 2 ≤ D^(κ'-κ)) (hz : FHGR.G30 D κ' z₀) :
    0 ≤ z₀ ∧ z₀ ≤ Real.exp (-(2*(d:ℝ)^κ)) := by
  rcases hz with rfl|⟨a,b⟩
  · exact ⟨le_rfl,(Real.exp_pos _).le⟩
  refine ⟨a.le,b.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))⟩
  have e : D^(κ'-κ)*D^κ = D^κ' := by rw [← Real.rpow_add hD,sub_add_cancel]
  rw [← e]
  exact mul_le_mul h (Real.rpow_le_rpow (by positivity) hd hκ.le) (by positivity) (by positivity)

theorem std [FHGR.U.Item3] (M : FHG.Model) (h : StdAt M Cs ps) (A : Fix3) (hA : Adm3 A)
    (hτ : A.X.P₀.τ = M.τ) :
    ∃ t : Thr, ∀ (q : Par), q.Ok A t → ∀ D μ m, 1 ≤ D → InI M A q D μ →
      FHG.Sub M q.ε μ m → |μ| ≤ 1 ∧ |(prm M A q μ m).ν| ≤ 6 := by
  obtain ⟨t,u⟩ := h A hA hτ
  refine ⟨t.sup ⟨Cs,fun _ _ _ _ => 0,1,one_pos⟩,?_⟩
  intro q hq D μ m hd hi hs
  obtain ⟨a,b,_⟩ := u q hq.left D μ m hd hi hs
  have x : Cs*q.ε₀ ≤ 1 := (mul_le_mul_of_nonneg_right
    (show Cs ≤ q.Df from hq.right.Df.1) hq.e0.1.le).trans (by rw [mul_comm];exact hq.e0.2.2)
  have y : |(prm M A q μ m).ν-1| ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow];exact b.trans x) zero_le_one
  refine ⟨a.trans x,?_⟩
  rw [abs_le] at y ⊢
  constructor <;> linarith

#print axioms std
end FH.RS16
