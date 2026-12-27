/-
  The central physical slab in each orientation and the overlap constraints on its lattice origin.
-/
import FH.SH_LEnvelope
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

variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ}

namespace Thin

def offset (o : Fin 3) : Pos := if o = 2 then -Z else 0

def slab (o : Fin 3) (p : Pos) (k a b : ℕ) (hb : 0 < b) :=
  let q := rot o p + offset o
  if o = 0 then brick q (2^k) a b hb
  else if o = 1 then brick q a (2^k) b hb
  else brick q b a (2^k) (Nat.two_pow_pos _)

theorem inside {z : V3} (hb : 0 < b) (h : z ∈ region (slab o p k a b hb)) :
    rot o (slot z - offset o) ∈ grid p (2^k) a b := by
  fin_cases o <;>
    simp [slab,offset,rot,brick_mem,grid_mem,Z,Prod.fst_sub,Prod.snd_sub] at h ⊢ <;>
    omega

theorem slab_vol (o : Fin 3) (p : Pos) (k : ℕ) (hb : 0 < b) :
    (slab o p k a b hb).vol = (2:ℝ)^k*a*b := by
  unfold slab
  dsimp only
  split_ifs <;> simp only [Box.vol,brick,Nat.cast_pow,Nat.cast_ofNat] <;> ring

theorem slab_wide (o : Fin 3) (p : Pos) (k : ℕ) (hb : 0 < b)
    (hd : 2^k ≤ 2*n) (ha : a ≤ 2*n) (hu : b ≤ 2*n)
    (ht : 0 ≤ t) (hw : t ≤ 256*n) :
    wide (slab o p k a b hb) t ^ 2 ≤ (262*(n:ℝ))^2 := by
  unfold slab
  dsimp only
  split_ifs
  · exact brick_wide _ _ hd ha hu ht hw
  · exact brick_wide _ _ ha hd hu ht hw
  · exact brick_wide _ _ hu ha hd ht hw

def stripe (n : ℕ) (p : Pos) : Pos := (0,p.2.1%(2*n),p.2.2%(2*n))
def strips (n : ℕ) := grid 0 1 (2*n) (2*n)
theorem stripe_ok (hn : 0 < n) (p : Pos) : stripe n p ∈ strips n := by
  have h := grid_mem.mp (color_ok hn p)
  rw [strips,grid_mem]
  exact ⟨le_rfl,by simp [stripe],h.2.2⟩

theorem strips_card (n : ℕ) : ((strips n).card:ℝ) = 4*(n:ℝ)^2 := by
  rw [strips,grid_card];push_cast;ring

theorem meet (hb : 0 < b) (ha : a ≤ 2*n) (hu : b ≤ 2*n) (hl : stripe n p = stripe n q)
    (h : ¬Disjoint (region (slab o p k a b hb)) (region (slab o q m a b hb))) :
    q.2 = p.2 ∧ (gap p q:ℝ) ≤ 2^k + 2^m := by
  obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp h
  obtain ⟨p1,p2,p3,p4,p5,p6⟩ := grid_mem.mp (inside hb hz)
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := grid_mem.mp (inside hb hz')
  refine ⟨?_,?_⟩
  · simp only [stripe,Prod.mk.injEq] at hl
    exact (Prod.ext (residue hl.2.1 ha (w:=0) (by simpa using p3) (by simpa using p4)
      (by simpa using q3) (by simpa using q4)) (residue hl.2.2 hu (w:=0) (by simpa using p5)
      (by simpa using p6) (by simpa using q5) (by simpa using q6))).symm
  · exact_mod_cast (show gap p q ≤ 2^k + 2^m by unfold gap;omega)

end Thin

#print axioms Thin.meet
#print axioms Thin.slab_vol
#print axioms Thin.slab_wide
end FH.QG.SH.MF.Tr
