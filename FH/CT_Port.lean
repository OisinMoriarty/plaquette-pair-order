import FH.CT_View
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Tags
open Classical

def station (x : Pl d) (j : ℤ) : RC d J := ((x,tj J (j-1)),some 2)
lemma stamp (x : Pl d) (j : ℤ) :
    token (J:=J) (.ps x (tj J j)) = (station x j,.ps) := by
  refine Prod.ext (Prod.ext (Prod.ext rfl (Fin.ext ?_)) rfl) rfl
  change (((((j % J).toNat : ℕ) : ℤ) - 1) % J).toNat = ((j-1) % J).toNat
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne J)),
      Int.emod_sub_emod]

def endPt (x : Pl d) (j : ℤ) (p : Fin 2 × Bool) : RC d J :=
  ((x,tj J (j - if p.2 then 1 else 0)),some p.1.castSucc)

def vertex (X : Finset (Sl d)) (x : Pl d) (j : ℤ) (u : {u : ℝ // 0 < u ∧ u < J})
    (l r : Letter) (s : ℤ) (k L n : ℕ) (P : Prop) [Decidable P] : Finset (MkB d J) :=
  {.un x u l r s,.ps x (tj J j)} ∪
  (Finset.range (max 1 L)).biUnion (fun m =>
    {.ed (cellR (x,u.1)) (3*k,x,m) true,.ed (station x j) (3*k,x,m) false}) ∪
  (if P then (Finset.range n).image fun m => .ed (station x j) (3*k+1,x,m) true else ∅) ∪
  (Finset.univ.filter (fun p : Fin 2 × Bool =>
    (nxt (d:=d) (J:=J) (x,tj J j) p.1.castSucc).1 ∈ X)).image fun p =>
      .ed (endPt x j p) (3*k+1,x,0) false

def V (X : Finset (Sl d)) (x : Pl d) (j : ℤ) (u : ℝ) (l r : Letter) (s : ℤ)
    (z : Token d J) : Prop :=
  (cellR (x,u),Role.un u l r s) = z ∨ (station x j,Role.ps) = z ∨
  (cellR (x,u),Role.ed) = z ∨ (station x j,Role.ed) = z ∨
  ∃ p : Fin 2 × Bool, (nxt (d:=d) (J:=J) (x,tj J j) p.1.castSucc).1 ∈ X ∧
    (endPt x j p,Role.ed) = z

end Tags

#print axioms Tags.stamp
end FH.CT
