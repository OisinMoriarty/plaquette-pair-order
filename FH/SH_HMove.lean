/-
  The two spatial differences of a jump cancel its instantaneous occupation change, except for a pin.
-/
import FH.SH_HResponse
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


def span (x : Site) (b : Bool) (κ : ℝ → ℝ) (j : Jump) :=
  (mark j.site (nbr x b) - mark j.site x) * j.w * κ j.t

def localSrc (x : Site) (κ : ℝ → ℝ) (y : Ev) :=
  if y.2.isPin then impact x κ (tmE y) else 0

theorem carry_span (H : Observer) (o : Fin 3) (fl : FreeList) (κ : ℝ → ℝ) (x : Site) (b : Bool) :
    carry H o fl κ (nbr x b) - carry H o fl κ x = stock H o fl (span x b κ) := by
  simp only [carry,stock,add_sub_add_comm,←Finset.sum_sub_distrib,span,sub_mul]

theorem mark_nbr (y x : Site) (b : Bool) : mark (nbr y b) (nbr x b) = mark y x := by
  cases b <;> simp [mark,nbr,Prod.ext_iff]

theorem mark_mul (y x : Site) (z : ℤ) :
    ((if y = x then z else 0 : ℤ):ℝ) = mark y x * z := by
  unfold mark
  split <;> simp

theorem move_src {y : Ev} (h : y.2.ok Q.sites) (x : Site) (κ : ℝ → ℝ) :
    impact x κ (tmE y) + span x true κ (move 0 y) + span x false κ (move 1 y) =
      localSrc x κ y := by
  rcases y with ⟨t, e⟩
  cases e with
  | pin => simp [localSrc,FreeEvent.isPin,span,move,BR.mvE]
  | move z b a db a' d' =>
    have hc := (ordMove_conserves a db a' d' h.2.2).1
    have hdu : d'.n-db.n = a.n-a'.n := by omega
    cases b <;> simp only [impact,FH.B.siteDn,tmE,FreeEvent.units,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,Unit1.dn,hdu,Int.cast_add,mark_mul,span,move,anchor,
      mark_nbr,BR.mvE,axis,localSrc,FreeEvent.isPin] <;> norm_num <;> ring

def rawSrc (fl : FreeList) (x : Site) (κ : ℝ → ℝ) :=
  ∑ i, localSrc x κ (fl.2.1 i,fl.2.2 i)

theorem record_total (H : Observer) (fl : FreeList) (x : Site) (κ : ℝ → ℝ) :
    record x κ (logbook (H.hist fl)) =
      record x κ (H.hist fl).pres + ∑ i, impact x κ (tmE (fl.2.1 i,fl.2.2 i)) := by
  unfold logbook allActs record
  rw [((R4.chron_perm _).map _).sum_eq,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
  rfl

#print axioms move_src
#print axioms record_total
end FH.QG.SH.MF.Tr
