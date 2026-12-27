/-
  Summing the node rule after testing yields the exact graph contribution to the source.
-/
import FH.SH_HNodes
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


def incidence (G : Graph) (i : Fin G.N) (e : Fin G.E) : ℤ :=
  (if (G.edge e).tl = i then (G.edge e).ne else 0) -
  (if (G.edge e).hd = i then (G.edge e).ne else 0)

theorem drive_inc (G : Graph) (e : Fin G.E) (x : Site) (κ : ℝ → ℝ) :
    drive x κ G e = ∑ i, (incidence G i e:ℝ) * lead x κ (G.node i) := by
  simp only [incidence,Int.cast_sub,apply_ite (Int.cast (R:=ℝ)),Int.cast_zero,sub_mul,ite_mul,
    zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,drive,mul_sub]

open Classical in
def forced (H : Observer) (x : Site) (κ : ℝ → ℝ) :=
  ∑ i, if (H.G.node i).In H.Q then ((H.G.node i).src:ℝ) * lead x κ (H.G.node i) else 0

theorem Inner.rule {x : Site} (h : Inner H.Q x κ) (hg : GraphOk H.Q H.G) :
    (∑ i, ((H.G.node i).dn:ℝ) * lead x κ (H.G.node i)) +
      ∑ e ∈ active H, drive x κ H.G e = forced H x κ := by
  classical
  have he : ∑ e ∈ active H, drive x κ H.G e = ∑ e, drive x κ H.G e := by
    rw [active,Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with h₀
    · rfl
    · exact (h.drive_zero hg h₀).symm
  rw [he]
  simp only [drive_inc]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun e i =>
    (incidence H.G i e:ℝ) * lead x κ (H.G.node i)),←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_mul,←add_mul,←Int.cast_sum,←Int.cast_add]
  by_cases hi : (H.G.node i).In H.Q
  · rw [if_pos hi]
    have hr := (hg.rule i hi).1
    have he' : (H.G.node i).dn + ∑ e, incidence H.G i e = (H.G.node i).src := by
      unfold incidence
      rw [Finset.sum_sub_distrib]
      omega
    rw [he']
  · have hn : lead x κ (H.G.node i) = 0 := by
      by_contra hn
      exact hi (h.detect hn).contains
    rw [if_neg hi,hn,mul_zero]

#print axioms Inner.rule
end FH.QG.SH.MF.Tr
