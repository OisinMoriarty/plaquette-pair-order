import FH.R22_Sites
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
def ramp (δ s : ℝ) := max 0 (min 1 ((s-3*δ)/δ))
def face (δ : ℝ) (a b x : Vec) (o : Fin 3) :=
  ramp δ (x o - a o) * ramp δ (b o - x o)
def bump (δ : ℝ) (a b x : Vec) := ∏ o, face δ a b x o
def probe (δ : ℝ) (a b : Vec) (o : Fin 3) := fun x => bump δ a b x • axis o

theorem ramp_nn (δ s) : 0 ≤ ramp δ s := le_max_left _ _
theorem ramp_le (δ s) : ramp δ s ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_off (h : 0 < δ) (e : s ≤ 3*δ) : ramp δ s = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) h.le))

theorem ramp_on (h : 0 < δ) (e : 4*δ ≤ s) : ramp δ s = 1 := by
  rw [ramp,min_eq_left ((one_le_div h).mpr (by linarith)),max_eq_right zero_le_one]

theorem bump_nn (δ : ℝ) (a b x : Vec) : 0 ≤ bump δ a b x :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (ramp_nn ..) (ramp_nn ..)

theorem bump_le (δ : ℝ) (a b x : Vec) : bump δ a b x ≤ 1 :=
  Finset.prod_le_one (fun _ _ => mul_nonneg (ramp_nn ..) (ramp_nn ..))
    (fun _ _ => mul_le_one₀ (ramp_le ..) (ramp_nn ..) (ramp_le ..))

theorem core (h : 0 < δ) (e : bump δ a b x ≠ 0) (o) :
    3*δ < x o - a o ∧ 3*δ < b o - x o := by
  constructor <;> by_contra! t <;> apply e <;> apply Finset.prod_eq_zero (Finset.mem_univ o) <;>
    simp [face,ramp_off h t]

theorem middle (h : 0 < δ) (e : ∀ o, 4*δ ≤ x o - a o ∧ 4*δ ≤ b o - x o) :
    bump δ a b x = 1 :=
  Finset.prod_eq_one fun i _ => by simp [face,ramp_on h (e i).1,ramp_on h (e i).2]

theorem continuous_probe (δ : ℝ) (a b : Vec) (o) : Continuous (probe δ a b o) := by
  unfold probe bump face ramp
  fun_prop

#print axioms core
#print axioms continuous_probe
end FH.R22
