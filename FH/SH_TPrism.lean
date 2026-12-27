/-
  Exact prism transfer. Tangential boundary terms become rectangular currents after the two independent translations.
-/
import FH.SH_TTranslate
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

structure Field where
  nx : Sheet
  ay : Sheet
  bz : Sheet

def Field.src (F : Field) := diff X F.nx + diff Y F.ay + diff Z F.bz

def plate (a b : ℕ) (f : Sheet) := roll Y a (roll Z b f)
def sample (u v : ℕ) (f : Sheet) := mix Y u (mix Z v f)

def endX (n u v a b : ℕ) (f : Sheet) :=
  sample u v (mix X n (plate a b f))

def sideY (n u v a b : ℕ) (f : Sheet) :=
  (u:ℝ)⁻¹ • mix Z v
    (slide (a • Y) (drift X n (plate u b f)) - drift X n (plate u b f))

def sideZ (n u v a b : ℕ) (f : Sheet) :=
  (v:ℝ)⁻¹ • mix Y u
    (slide (b • Z) (drift X n (plate a v f)) - drift X n (plate a v f))

def pins (n u v a b : ℕ) (f : Sheet) :=
  sample u v (drift X n (plate a b f))

theorem pins_x (hn : 0 < n) (u v a b : ℕ) (f : Sheet) :
    pins n u v a b (diff X f) = endX n u v a b f - sample u v (plate a b f) := by
  unfold pins endX sample plate
  rw [←diff_roll,←diff_roll,drift_diff X hn,map_sub,map_sub]

theorem pins_y (n u v a b : ℕ) (f : Sheet) :
    pins n u v a b (diff Y f) = sideY n u v a b f := by
  unfold pins sample sideY plate
  rw [←diff_roll,roll_diff,map_sub,←slide_drift, mix_comm,mix_eval Y,
    map_smul, map_sub,←slide_roll,←drift_roll]

theorem pins_z (n u v a b : ℕ) (f : Sheet) :
    pins n u v a b (diff Z f) = sideZ n u v a b f := by
  unfold pins sample sideZ plate
  rw [roll_diff,map_sub,←slide_roll,map_sub,←slide_drift,mix_eval Z,
    map_smul,map_sub,←slide_roll,←drift_roll,roll_comm Z Y]

def prism (F : Field) (P : Sheet) (n u v a b : ℕ) :=
  endX n u v a b F.nx + sideY n u v a b F.ay + sideZ n u v a b F.bz - pins n u v a b P

theorem prism_eq (F : Field) (hn : 0 < n) (u v a b : ℕ) :
    sample u v (plate a b F.nx) = prism F F.src n u v a b := by
  have he : pins n u v a b F.src = pins n u v a b (diff X F.nx) +
      pins n u v a b (diff Y F.ay) + pins n u v a b (diff Z F.bz) := by
    simp only [Field.src,pins,sample,plate,map_add]
  rw [prism,he,pins_x hn,pins_y,pins_z]
  abel

#print axioms prism_eq
end FH.QG.SH.MF.Tr
