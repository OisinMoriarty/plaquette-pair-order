/-
A linear density bound for every measurable statistic charged to quiet, frozen leaf sections in the open parent.
-/
import FH.DT_FreeMesh
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}
variable {a D Cp Cb M H r w0 σ : ℝ}
open Oct Mirror
variable {j : ℕ} {p : Pad} {cμ cp : ℝ}

structure Certificate (z : State) (Q : Box) (b : V3_D) (lam : Record)
    (m : ℕ) (a D τ σ cμ cp C Cb Cp M : ℝ) : Prop where
  ok : POk z.P τ cμ cp
  eq : z.P.σ = σ
  pos : 0 < σ
  one : σ ≤ 1
  chronology : Chron z.Φ
  rep : ∃ Φ, FH.KQ.Sup z Φ
  bare : Transfer.Bare z.P z.Φ C
  small : z.P.ε₀ ≤ tiny τ cμ cp C
  parent : Parent m Q
  extent : Extent Q m
  wall : Unrestricted 16 Q lam
  scale : (m:ℝ) ≤ D
  hC : 0 ≤ C
  hp : 0 ≤ Cp
  hm : 0 ≤ M
  price : Price z a D Cp
  low : 1 ≤ a^2 * Q.vol
  mass : er (Real.exp (z.P.p*Q.vol-M*(a^2*Q.vol))) ≤ Zfree z b .open_ Q lam
  field : n3 b ≤ Cb*a
  tilt : n3 b ≤ 1/2

def ceiling (τ C Cp Cb σ : ℝ) := max (overhead τ C Cp σ) (Cp*(1+4*Cb^2))

def density (τ C Cp Cb σ M : ℝ) := loss τ (ceiling τ C Cp Cb σ) M

theorem density_pos (g : 0 < gross τ) (hp : 0 ≤ Cp) (hm : 0 ≤ M) :
    0 < density τ C Cp Cb σ M := by
  have hg := net_pos g
  unfold density loss ceiling
  positivity

theorem certificate_gross (h : Certificate z Q b lam m a D τ σ cμ cp C Cb Cp M) :
    0 < gross τ := h.ok.tau ▸ gross_pos z.P

theorem certificate_moment (h : Certificate z Q b lam m a D τ σ cμ cp C Cb Cp M)
    (hm : 2 ≤ m) (hd : 2^j ≤ m) (hi : 8 ≤ j) (s : Spaced u)
    (f : Counted (mesh m j) Pad.box lam u l F) (r : Seen F) :
    expected z 0 Q lam (moment τ F) ≤
      er (Real.exp (z.P.p * Q.vol + ceiling τ C Cp Cb σ *
        ((a^2+drift σ ((2:ℕ)^j))*Q.vol))) := by
  obtain ⟨Φ,hs⟩ := h.rep
  have hσ : 0 < z.P.σ := h.eq ▸ h.pos
  have hσ' : z.P.σ ≤ 1 := h.eq ▸ h.one
  have hk : 1 ≤ (2:ℕ)^j := by exact Nat.one_le_pow _ _ (by decide)
  have hD : (↑((2:ℕ)^j) : ℝ) ≤ D := le_trans (by exact_mod_cast hd) h.scale
  have c : Cubic z (2^j) 16 Cp (adjust Cp a (drift z.P.σ ↑((2:ℕ)^j))) := leaf_price h.price h.hp hσ' hk hD
  have he := adjust_nn h.hp a (drift_pos z.P.σ (show (0:ℝ) < ↑((2:ℕ)^j) by positivity)).le
  have e : Local z.P Φ (2^j) τ C (adjust Cp a (drift z.P.σ ↑((2:ℕ)^j))) :=
    local_estimate h.ok hs h.chronology h.bare h.hC (by norm_num : (0:ℝ) ≤ 16) he c hσ h.small
  have d := mesh_divide (j:=j) hm τ u l
  refine (bound h.parent hm d hs h.wall Set.subset_union_right (certificate_gross h) f
    (fun _ q => mesh_domain q) c e s hσ h.ok.tau r).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,h.eq,h.parent.vol,Nat.cast_pow]
  apply add_le_add (le_refl _)
  have hp := drift_pos σ (show (0:ℝ) < ((2:ℕ)^j) by positivity)
  exact (mesh_fee hd hi h.pos h.hp).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

theorem count_bound (h : Certificate z Q b lam m a D τ σ cμ cp C Cb Cp M)
    (hm : 2 ≤ m) (hd : 2^j ≤ m) (hi : 8 ≤ j) (s : Spaced u)
    (f : Counted (mesh m j) Pad.box lam u l F) (r : Seen F) :
    expected z b Q lam (fun ℓ => er (F ℓ)) ≤
      er (density τ C Cp Cb σ M * ((a^2+drift σ ((2:ℕ)^j))*Q.vol)) *
      Zfree z b .open_ Q lam := by
  obtain ⟨Φ,hs⟩ := h.rep
  have hk : 1 ≤ (2:ℕ)^j := by exact Nat.one_le_pow _ _ (by decide)
  have hD : (↑((2:ℕ)^j) : ℝ) ≤ m := by exact_mod_cast hd
  have hx : Extent Q ↑((2:ℕ)^j) := ⟨hD.trans h.extent.1,hD.trans h.extent.2.1,hD.trans h.extent.2.2⟩
  have h2 := doubled h.price h.hp hk (hD.trans h.scale) hx h.wall h.field h.tilt
    (le_max_right (overhead τ C Cp σ) _)
  rw [h.eq,Nat.cast_pow] at h2
  have hr := drift_pos σ (show (0:ℝ) < ((2:ℕ)^j) by positivity)
  have hv : 0 ≤ Q.vol := by rw [h.parent.vol]; positivity
  have hl := h.low.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr.le) hv)
  have hH : 0 ≤ ceiling τ C Cp Cb σ := le_trans (overhead_nn h.hp h.pos) (le_max_left ..)
  exact released hs r (net_pos (certificate_gross h)) hr.le hv h.hm hH hl h2
    (certificate_moment h hm hd hi s f r) (by rw [mul_assoc M]; exact h.mass)

end Free
end FH.DT
#print axioms FH.DT.Free.count_bound

