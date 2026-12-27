/-
  Uniform translated patch cost for the true free-box law at nonintegral time faces. No field or trace hypothesis beyond the ordinary constant-field pressure.
-/
import FH.SH_JQuote
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}
variable {α ε A J L : ℝ}

open FH.F8
variable {F : Tilt Graph.empty} {rk : RankRule} {w : ℝ} {ι : Type}

def direct (P₀ : Params) (c : DConst) (k cp : ℕ) (ξ Cb Ca Cp ε : ℝ) :=
  major k cp * freePrice P₀.σ (reach ξ) (256*interfaces P₀ c Cp) ε
    (rateA Cb Ca Cp) (rateB P₀ Cp) (lengthCost P₀ c Ca)

theorem free_trace : FreeTrace P₀ c := by
  intro k cp ξ Cb Ca Cp hξ _ ha hp
  obtain ⟨rk₀,-,-,hm⟩ := FH.K.rank_common
  obtain ⟨ε,he⟩ := strong (show 0 ≤ 2*Cp by positivity)
  let C := direct P₀ c k cp ξ Cb Ca Cp ε
  refine ⟨1+|C|,by positivity,max 256 (64/ξ),?_⟩
  intro S Q D b lam a hs hz hd hD ht hb hh r x B hr hu hB hi
  obtain ⟨Φ,hΦ⟩ := hs.rep
  have h : Env P₀ c S Φ D Cp (FH.W.rkF rk₀) := ⟨hs.ok,hΦ,hz,hp,hm⟩
  have g := free_law hs hz hD
  have q := h.quotes g hs ht hb hD ((le_max_left _ _).trans hd) hu he B ξ
  obtain ⟨hA,hJ⟩ := rates P₀ ha hp Cb
  have bound := Patch.bound g hs hh ((le_max_right _ _).trans hd) hξ hr hu hB x hi
    (zero_le_one.trans hA) (zero_le_one.trans hJ) q
  refine bound.mono (fun _ _ _ => le_rfl) (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  rw [hs.ok.same.σ]
  exact (le_abs_self C).trans (le_add_of_nonneg_left zero_le_one)

#print axioms free_trace
end FH.QG.SH.Avg
