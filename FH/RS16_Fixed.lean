/-
Decompose the fixed-word integral into two disjoint prescribed classes. The resulting comparison only needs the weight of completed paths.
-/
import FH.RS16_Extend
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

def charge (P : Params) (β : Fin 3 → ℝ) (Q : Box) (ev : Fin n → FreeEvent) :=
  er ((∏ i, amplitude P 0 (ev i)) * Real.exp
      (β 0 * current P Q ev 0 0 + β 1 * current P Q ev 0 1))

def Fixed (P : Params) (z₀ : ℝ) (β : Fin 3 → ℝ) (Φ : Potential)
    (Q : Box) (w v : Word) (D Cq Ce : ℝ) :=
  ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
    ∫⁻ ts in simplex Q n, if (∀ i, FHGR.CrossEv Q (ev i)) ∧ Budget D Cq Ce (List.ofFn ts) then
      charge P β Q ev *
        kernel P z₀ β (PhiOpen Φ Q) Q w v ((demands Q true ts ev).map tm)
    else 0

def inner (P : Params) (z₀ : ℝ) (β : Fin 3 → ℝ) (Φ : Potential) (Q : Box) (w v : Word)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (ct : Fin m → ℝ) (ce : Fin m → FreeEvent) :=
  weight P z₀ β (PhiOpen Φ Q) Q w v ((demands Q true ts ev).map tm) ct ce

def Pay (P : Params) (z₀ : ℝ) (β : Fin 3 → ℝ) (Φ : Potential) (h D Cq Ce Y : ℝ)
    (d : ℕ) (Q : Box) (w v : Word) (G : Config → ℝ≥0∞) : Prop :=
  ∀ {n m l k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {ct : Fin m → ℝ} {ce : Fin m → FreeEvent} {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}
    {st : Fin k → ℝ} {se : Fin k → FreeEvent} {v' : Word},
    Budget D Cq Ce (List.ofFn ts) →
    Complete Q d ts ev ct ce ot oe st se w v' →
    er (Real.exp (cost P D Cq Ce h d n - Y)) * charge P β Q ev * inner P z₀ β Φ Q w v ts ev ct ce *
      massA P (Real.exp (-h)) oe * massA P (Real.exp (-h)) se ≤
      G (ms ts ev + (ms ct ce + (ms ot oe + ms st se)))

theorem pull_mul (s t : ℝ) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (W : ∀ n, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞) :
    K * (∑' n, ∑' ev, ∫⁻ ts in Sx s t n, W n ts ev) =
      ∑' n, ∑' ev, ∫⁻ ts in Sx s t n, K * W n ts ev := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr (fun ev => (lintegral_const_mul' _ _ hK).symm)

theorem fix_inside (ha : 0 ≤ h) (f : Frame Q d) (mG : MM G)
    (hD : 0 < D) (hq : 0 < Cq) (pay : Pay P z₀ β Φ h D Cq Ce Y d Q w v G)
    (cr : Cross Q ts ev) (bg : Budget D Cq Ce (List.ofFn ts)) :
    er (Real.exp (-Y)) * (charge P β Q ev *
      kernel P z₀ β (PhiOpen Φ Q) Q w v ((demands Q true ts ev).map tm)) ≤
        J 0 d (remainder (lateral Q) G ts ev) := by
  have q₀ : 0 ≤ Q.t0 := by rw [f.t];norm_num
  have q₁ : Q.t1 ≤ d := by linarith [f.hi]
  have fin : er (Real.exp (-Y)) * charge P β Q ev ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [←mul_assoc]
  refine le_trans (pull_mul Q.t0 Q.t1 _ fin (fun _ ct ce => inner P z₀ β Φ Q w v ts ev ct ce)).le ?_
  refine peel (mm_rest mG (lat_meas _)) (int_meas Q) q₀ q₁ (Set.countable_range ts) _ ?_
  intro m ct ce time fresh
  by_cases z : inner P z₀ β Φ Q w v ts ev ct ce = 0
  · rw [z,mul_zero];exact zero_le _
  unfold inner weight at z
  dsimp only at z
  split at z
  · rename_i active
    obtain ⟨ok,u,r,_⟩ := active
    rw [ind_t (fun i => ⟨time.2 i,ok i⟩),one_mul]
    have a : Active Q ts ev ct ce w u := ⟨cr,time,ok,fresh,r⟩
    have b := extend P ha f mG hD hq a bg (fun v => pay bg v)
    apply le_trans _ b
    set C := cost P D Cq Ce h d n
    have eq : er (Real.exp (C-Y)) * er (Real.exp (-C)) = er (Real.exp (-Y)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
        show C-Y + -C = -Y by ring]
    rw [←eq]
    exact le_of_eq (by ac_rfl)
  contradiction
end FH.RS16
