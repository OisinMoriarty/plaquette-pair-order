/-
  The difference between consecutive smoothed fluxes is a sum of four strips. Removing the final smoothing also needs only strips.
-/
import FH.SH_TPrism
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

def sm (n a b : ℕ) (f : Sheet) := sample n n (plate a b f)

theorem sm_one (a b : ℕ) (f : Sheet) : sm 1 a b f = plate a b f := by
  simp [sm,sample]

theorem strip_y (n a b : ℕ) (f : Sheet) :
    sm n a b f - sample (2*n) n (plate a b f) =
      (1/2:ℝ) • (sm n n b f - slide (a•Y) (sm n n b f)) := by
  unfold sm sample plate
  rw [mix_roll Z Y,mix_roll Z Y,mix_step]

theorem strip_z (n a b : ℕ) (f : Sheet) :
    sample (2*n) n (plate a b f) - sm (2*n) a b f =
      (1/2:ℝ) • (sample (2*n) n (plate a n f) - slide (b•Z) (sample (2*n) n (plate a n f))) := by
  unfold sm sample plate
  rw [mix_roll Z Y,mix_roll Z Y,mix_roll Z Y,←map_sub,←map_sub,mix_step,map_smul,
    map_smul,map_sub,map_sub,slide_mix (b•Z) Y,slide_roll (b•Z) Y]

theorem strip (n a b : ℕ) (f : Sheet) :
    sm n a b f - sm (2*n) a b f =
      (1/2:ℝ) • (sm n n b f - slide (a•Y) (sm n n b f)) +
      (1/2:ℝ) • (sample (2*n) n (plate a n f) - slide (b•Z) (sample (2*n) n (plate a n f))) := by
  rw [←strip_y,←strip_z];abel

def rimY (n b : ℕ) (f : Sheet) := mix X n (drift Y n (mix Z n (roll Z b f)))
def rimZ (n a : ℕ) (f : Sheet) := mix X n (drift Z n (roll Y a f))

theorem end_shift (hn : 0 < n) (a b : ℕ) (f : Sheet) :
    endX n n n a b f - mix X n (plate a b f) =
      (slide (a•Y) (rimY n b f) - rimY n b f) + (slide (b•Z) (rimZ n a f) - rimZ n a f) := by
  have e₁ : sm n a b f - mix Z n (plate a b f) =
      slide (a•Y) (drift Y n (mix Z n (roll Z b f))) -
        drift Y n (mix Z n (roll Z b f)) := by
    rw [sm,sample,plate,mix_roll Z Y,mix_defect Y hn]
  have e₂ : mix Z n (plate a b f) - plate a b f =
      slide (b•Z) (drift Z n (roll Y a f)) - drift Z n (roll Y a f) := by
    rw [plate,roll_comm Y Z,mix_defect Z hn]
  have ee : endX n n n a b f = mix X n (sm n a b f) := by
    unfold endX sm sample
    rw [mix_comm Z X,mix_comm Y X]
  rw [ee,rimY,rimZ,slide_mix,slide_mix,←map_sub,←map_sub,←map_sub,←map_add,←e₁,←e₂]
  congr 1
  abel

#print axioms strip
#print axioms end_shift
end FH.QG.SH.MF.Tr
