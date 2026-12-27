/-
  The exact dyadic strip formula and the terminal central prism, with only the prescribed source field.
-/
import FH.SH_TScope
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

def change (F : Field) (P : Sheet) (n a b : ℕ) : Sheet :=
  (1/2:ℝ) • (prism F P n n n n b - slide (a•Y) (prism F P n n n n b)) +
  (1/2:ℝ) • (prism F P n (2*n) n a n - slide (b•Z) (prism F P n (2*n) n a n))

def finish (F : Field) (P : Sheet) (n a b : ℕ) : Sheet :=
  (slide (a•Y) (rimY n b F.nx) - rimY n b F.nx) +
    (slide (b•Z) (rimZ n a F.nx) - rimZ n a F.nx) +
    sideY n n n a b F.ay + sideZ n n n a b F.bz - pins n n n a b P

theorem Local.change_eq (h : Local μ S F P n a b) (hn : 0 < n) {fl : FreeList}
    (hf : μ.live fl) {p : Pos} (hp : p ∈ S) :
    sm n a b F.nx fl p - sm (2*n) a b F.nx fl p = change F P n a b fl p := by
  have h₁ := h.at_prism (u:=n) (v:=n) hn hf hp n b 0 0 (by omega) (by omega)
  have h₂ := h.at_prism (u:=n) (v:=n) hn hf hp n b a 0 (by omega) (by omega)
  have h₃ := h.at_prism (u:=2*n) (v:=n) hn hf hp a n 0 0 (by omega) (by omega)
  have h₄ := h.at_prism (u:=2*n) (v:=n) hn hf hp a n 0 b (by omega) (by omega)
  simp only [at3,zero_smul,zero_add,add_zero] at h₁ h₂ h₃ h₄
  change (sm n a b F.nx - sm (2*n) a b F.nx) fl p = _
  rw [strip]
  simp only [Tr.change,sm,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,slide_apply,h₁,h₂,h₃,h₄]

theorem Local.finish_eq (h : Local μ S F P n a b) (hn : 0 < n) {fl : FreeList}
    (hf : μ.live fl) {p : Pos} (hp : p ∈ S) :
    sm n a b F.nx fl p = finish F P n a b fl p + mix X n (plate a b F.nx) fl p := by
  have he : prism F P n n n a b =
      finish F P n a b + mix X n (plate a b F.nx) := by
    unfold prism finish
    rw [←end_shift hn];abel
  rw [h.center hn hf hp, he, Pi.add_apply, Pi.add_apply]

#print axioms Local.change_eq
#print axioms Local.finish_eq
end FH.QG.SH.MF.Tr
