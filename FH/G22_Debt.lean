import FH.G22_Form
import FH.G22_Eval
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

def debt (Y : Fixd) (c : Case) (w : Wit) (fl : FreeList) :=
  increment Y c * (((w.h fl).M:ℝ) - |(w.m:ℝ)|) / c.T

def shift (c : Case) (w : Wit) (_ : Ix) : Vec := fun o => w.b o / c.a

theorem actual (e : w.Q.s = c.D) (a : Ix → Vec) (fl : FreeList) (j : ℕ) :
    readout c j a w.b (w.h fl) =
      form (watch c w) fl (boardN j) (blocks w.Q j) (fun i => V22.scale c (a i) - w.b) := by
  rw [←strip_read,form,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [blocks,e,reading_dot]
  rfl

theorem score_eq (u : 0 < c.D) (e : w.Q.s = c.D) (m : c.a = primary c)
    (a : Ix → Vec) (fl : FreeList) (j : ℕ) (Y : Fixd) :
    score Y c w j a fl =
      c.T * (debt Y c w fl + val c w fl j a - val c w fl j (shift c w)) := by
  have h : 0 < c.a := amp_pos _ _ u
  have r : (fun i => V22.scale c (a i) - w.b) = fun i => c.a • (a i - shift c w i) := by
    ext i o
    change primary c * a i o - w.b o = c.a * (a i o - w.b o / c.a)
    rw [←m,mul_sub,mul_div_cancel₀ _ h.ne']
  have b : ∀ H I f (a : Ix → Vec), form H fl I f (fun i => c.a • a i) =
      c.a * form H fl I f a := by
    intros
    simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [score,incrementRead,actual e,r,b,form_sub,debt,val,val,time_eq,M22.stock]
  field_simp;ring

#print axioms score_eq
end FH.G22
