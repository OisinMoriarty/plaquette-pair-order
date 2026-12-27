/-
  Use one color per residue modulo twice the scale in each coordinate. The rectangles of each color are disjoint.
-/
import FH.SH_QBrick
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

def colors (n : ℕ) := grid 0 (2*n) (2*n) (2*n)
def color (n : ℕ) (p : Pos) : Pos := (p.1%(2*n),p.2.1%(2*n),p.2.2%(2*n))

theorem color_ok (hn : 0 < n) (p : Pos) : color n p ∈ colors n := by
  have ht : (0:ℤ) < 2*(n:ℤ) := by positivity
  rw [colors,grid_mem]
  simp only [color,Prod.fst_zero,Prod.snd_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat]
  exact ⟨Int.emod_nonneg _ ht.ne',Int.emod_lt_of_pos _ ht,
    Int.emod_nonneg _ ht.ne',Int.emod_lt_of_pos _ ht,
    Int.emod_nonneg _ ht.ne',Int.emod_lt_of_pos _ ht⟩

theorem colors_card (n : ℕ) : ((colors n).card:ℝ) = 8*(n:ℝ)^3 := by
  rw [colors,grid_card];push_cast;ring

theorem residue {x y w z : ℤ} (h : x%(2*n) = y%(2*n)) (hd : d ≤ 2*n)
    (hx : x+w ≤ z) (hx' : z < x+w+d) (hy : y+w ≤ z) (hy' : z < y+w+d) : x = y := by
  have hdv := Int.ModEq.dvd (show x ≡ y [ZMOD (2*n:ℤ)] from h)
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv (by omega)
  omega

theorem color_disjoint (hb : 0 < b) (hd : d ≤ 2*n) (ha : a ≤ 2*n) (hu : b ≤ 2*n)
    (S : Finset Pos) (x v : Pos) :
    (↑(S.filter fun p => color n p = v) : Set Pos).PairwiseDisjoint
      (fun p => region (brick (p+x) d a b hb)) := by
  intro p hp q hq hpq
  have h := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  refine Set.disjoint_left.mpr fun z hz hz' => hpq ?_
  obtain ⟨p1,p2,p3,p4,p5,p6⟩ := grid_mem.mp (brick_mem.mp hz)
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := grid_mem.mp (brick_mem.mp hz')
  obtain ⟨h1,h2,h3⟩ := (show p.1%(2*n) = q.1%(2*n) ∧ p.2.1%(2*n) = q.2.1%(2*n) ∧
      p.2.2%(2*n) = q.2.2%(2*n) by simpa [color] using h)
  exact Prod.ext (residue h1 hd (w:=x.1) p1 p2 q1 q2)
    (Prod.ext (residue h2 ha (w:=x.2.1) p3 p4 q3 q4) (residue h3 hu (w:=x.2.2) p5 p6 q5 q6))

#print axioms color_disjoint
end FH.QG.SH.MF.Tr
