/-
  The full source-free integer translation estimate, including the common majorant for continuous times.
-/
import FH.SH_UCover
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}

variable {k₀ : ℤ} {θ : ℝ} {g₀ : Bool}

def freePrice (σ c C ε A B M : ℝ) :=
  32 * Patch.freeC σ c * (2*factor C ε*A + (2*factor C ε*B + 16*M)) + 384*M

theorem freePrice_pos (hs : 0 < σ) (hc : 0 ≤ c) (hC : 0 ≤ C) (he : 0 < ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 < M) : 0 < freePrice σ c C ε A B M := by
  have hf := Patch.freeC_pos hs hc
  have hv := factor_pos hC he
  unfold freePrice
  positivity

theorem free_arith (hs : 0 < σ) (hs' : σ ≤ 1) (hc : 0 ≤ c) (hC : 0 ≤ C) (he : 0 < ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hV : 0 ≤ V) (a : ℝ) (hr : 1 ≤ r) :
    32*(Patch.freeC σ c*(2*(factor C ε*(A*a^2*V)) +
        (2*(factor C ε*(B*V))+16*(M*V))*(2*r)^(σ-1))) +
        32/(2*r)^2*(12*(2*r)*(M*V)) ≤
      freePrice σ c C ε A B M * (a^2 + r^(σ-1))*V := by
  have hf := Patch.freeC_pos hs hc
  have hv := factor_pos hC he
  have hr' := zero_lt_one.trans_le hr
  have ht := Real.rpow_le_rpow_of_nonpos hr' (show r ≤ 2*r by linarith) (sub_nonpos.mpr hs')
  have hu : (2*r)⁻¹ ≤ r^(σ-1) := by
    rw [←one_div]
    refine (one_div_le_one_div_of_le hr' (by linarith : r ≤ 2*r)).trans ?_
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  rw [show 32/(2*r)^2*(12*(2*r)*(M*V)) = 384*M*(2*r)⁻¹*V by field_simp;ring]
  unfold freePrice
  have hp := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 32*Patch.freeC σ c*(2*factor C ε*B+16*M)*V by positivity)
  have hq := mul_le_mul_of_nonneg_left hu (show 0 ≤ 384*M*V by positivity)
  linarith only [hp,hq,show 0 ≤ 32*Patch.freeC σ c*(2*factor C ε*A)*r^(σ-1)*V by positivity,
    show 0 ≤ (32*Patch.freeC σ c*(2*factor C ε*B+16*M)+384*M)*a^2*V by positivity]

theorem Pure.free (h : Pure μ H) (R : Patch) (a : ℝ)
    (hq : Quotes μ H (S.image (rot o)) R.r α ε C (A*a^2*V) (B*V) σ)
    (hm : Paid μ (massBound H) (M*V)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (hc : 0 ≤ c) (hd : R.r ≤ c*(2:ℝ)^R.m)
    (hr : 1 ≤ r) (hr' : R.r = 2*r)
    (hi : Margin H.Q S o (2^R.m) R.a R.b) :
    Paid μ (fun fl => ∑ p ∈ S, R.cover (field H o) (fringe H o R.a R.b) fl p)
      (freePrice σ c C ε A B M * (a^2 + r^(σ-1))*V) := by
  have t := hq.free R h.graph h.moves hm hc hd (h.local_eq hi)
  refine (R.cover_paid t (fringe_tv h.toHonest hm o R)).cost ?_
  rw [hr']
  exact free_arith hq.pos hq.upper hc hq.price hq.tilts.pos hA hB hM hV _ hr

#print axioms Pure.free
#print axioms freePrice_pos
end FH.QG.SH.MF.Tr
