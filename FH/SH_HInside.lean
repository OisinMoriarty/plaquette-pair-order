/-
  A fixed margin of twenty sites supports all unit interpolation tests.
-/
import FH.SH_HBalance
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


structure Interior (Q : Box) (p : Pos) : Prop where
  x₁ : Q.x1 + 20 ≤ p.1
  x₂ : p.1 + 20 ≤ Q.x1 + Q.L1
  y₁ : Q.x2 + 20 ≤ p.2.1
  y₂ : p.2.1 + 20 ≤ Q.x2 + Q.L2
  t₁ : Q.t0 + 20 ≤ p.2.2
  t₂ : (p.2.2:ℝ) + 20 ≤ Q.t1

theorem Interior.site (h : Interior Q p) : xy p ∈ Q.sites := by
  simp only [xy,Box.sites,Finset.mem_product,Finset.mem_Ico]
  obtain ⟨a,b,c,d,-⟩ := h
  omega

theorem Interior.locality (h : Interior Q p)
    (hκ : ∀ t, κ t ≠ 0 → (p.2.2:ℝ)-2 ≤ t ∧ t ≤ p.2.2+2) :
    Inner Q (xy p) κ := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have a' : (Q.x1:ℝ)+20 ≤ p.1 := by exact_mod_cast a
  have b' : (p.1:ℝ)+20 ≤ Q.x1+Q.L1 := by exact_mod_cast b
  have c' : (Q.x2:ℝ)+20 ≤ p.2.1 := by exact_mod_cast c
  have d' : (p.2.1:ℝ)+20 ≤ Q.x2+Q.L2 := by exact_mod_cast d
  intro t ht l
  have hm := hκ t ht
  cases l <;> simp only [faceDepth,xy] <;> linarith

theorem Interior.hatInner (h : Interior Q p) : Inner Q (xy p) (hat p.2.2) :=
  h.locality fun t ht => by
    have hl := hat_support ht
    exact ⟨by linarith,by linarith⟩

theorem Interior.vertical (h : Interior H.Q p) (hv : validPath H fl) :
    soft H 2 fl p = beginAt H (xy p) + response H fl (xy p) (ramp ((p.2.2:ℝ)-1)) := by
  have he : p + -Z = clock (xy p) (p.2.2-1) := by simp [Z,clock,xy,sub_eq_add_neg,Prod.ext_iff]
  rw [soft,if_pos rfl,slide_apply,he,hard_z hv h.site
    (by push_cast;linarith [h.t₁]) (by push_cast;linarith [h.t₂])]
  push_cast
  rfl

theorem Interior.vertical_diff (h : Interior H.Q p) (hv : validPath H fl) :
    diff Z (soft H 2) fl p = response H fl (xy p) (hat p.2.2) := by
  rw [diff_eval,Pi.sub_apply,Pi.sub_apply,h.vertical hv]
  rw [slide_apply,soft,if_pos rfl,slide_apply,add_neg_cancel_right]
  have h₁ := hard_z (k:=p.2.2) hv h.site (by linarith [h.t₁]) (by linarith [h.t₂])
  rw [show clock (xy p) p.2.2 = p from rfl] at h₁
  rw [h₁,add_sub_add_left_eq_sub,response_sub]
  rfl

#print axioms Interior.vertical_diff
#print axioms Interior.hatInner
end FH.QG.SH.MF.Tr
