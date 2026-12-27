/-
A box of side 2.8 r about the centre of a flag. It holds every trial cube with
room to spare and embeds in the torus as soon as 8r is at most the period. The
small time shift keeps its upper face away from the prescribed nodes.
-/
import FH.P84B_Bill
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84B
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu P84T
open FH.HX.Sh hiding tmE
open FH.P84A FH.BP
open FH.P84R (Dom fixedPhase)
open FHG.Anchor (Inner)
variable {d J : ℕ} {G : FHG.Graph} {R : Box} {x : V3} {r τ : ℝ}

def yard (x : V3) (r τ : ℝ) : Box := FH.cand fixedPhase x (2.8*r) (0,0,τ)

structure Fits (d J : ℕ) (x : V3) (r τ : ℝ) : Prop where
  dom : Dom d J x
  lo : 8192 ≤ r
  hi : 8*r ≤ d
  per : d ≤ J
  t0 : 0 ≤ τ
  t1 : τ ≤ 1

namespace Fits
variable (h : Fits d J x r τ)
include h

theorem core : R6.Tb x (2.8*r) (yard x r 0) := by
  have p : 0 < 2.8*r := by linarith [h.lo]
  have q : 0 ≤ 1/8*(2.8*r) := by linarith
  exact R6.tb_cand fixedPhase x p le_rfl (by linarith)
    (show ((0:ℝ),(0:ℝ),(0:ℝ)) ∈ cubeS (1/8) (2.8*r) from
      ⟨⟨neg_nonpos.mpr q,q⟩,⟨neg_nonpos.mpr q,q⟩,neg_nonpos.mpr q,q⟩)

theorem data : ((yard x r τ).L1:ℝ) = (yard x r τ).L2 ∧ |((yard x r τ).L1:ℝ)-2.8*r| ≤ 128 ∧
    |((yard x r τ).x1:ℝ) - (x.1+1/2-(yard x r τ).L1/2)| ≤ 256 ∧
    |((yard x r τ).x2:ℝ) - (x.2.1+1/2-(yard x r τ).L1/2)| ≤ 256 ∧
    (yard x r τ).len = 2.8*r ∧ (yard x r τ).t0 = x.2.2+τ-1.4*r := by
  have p : 0 < 2.8*r := by linarith [h.lo]
  have k := h.core
  refine ⟨rfl,k.L.2,?_,?_,if_pos p,?_⟩
  · have := rndR_near fixedPhase.o.1 fixedPhase.up1 (x.1+1/2+0-Lof (2.8*r)/2)
    simpa [yard,cand] using this
  · have := rndR_near fixedPhase.o.2 fixedPhase.up2 (x.2.1+1/2+0-Lof (2.8*r)/2)
    simpa [yard,cand] using this
  · simp only [yard,cand]; ring

theorem cube : (yard x r τ).IsCube := by
  have p : 0 < 2.8*r := by linarith [h.lo]
  have k := h.core
  exact ⟨k.lat,rfl,by norm_num [b₀]; exact k.L.2,h.data.2.2.2.2.1⟩

theorem deep : (yard x r τ).deep x (1.3*r+17) := by
  obtain ⟨e,a,b,c,l,t⟩ := h.data
  have lo := h.lo
  have u := h.t0
  have v := h.t1
  rw [abs_le] at a b c
  intro y hy
  simp only [Q3,Set.mem_setOf_eq,abs_le] at hy
  obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩,c1,c2⟩ := hy
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  unfold Box.t1; linarith

theorem close : (yard x r τ).set ⊆ Q3 x (1.4*r+400) := by
  obtain ⟨e,a,b,c,l,t⟩ := h.data
  have lo := h.lo
  have u := h.t0
  have v := h.t1
  rw [abs_le] at a b c
  intro y hy
  obtain ⟨a1,a2,b1,b2,c1,c2⟩ := hy
  unfold Box.t1 at c2
  simp only [Q3,Set.mem_setOf_eq,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem small : Small d J (yard x r τ) := by
  have n : (d:ℝ) ≤ J := by exact_mod_cast h.per
  have a := h.lo
  have b := h.hi
  exact small_of h.close (by linarith) (by linarith)

theorem place : P84A.Place d J (yard x r τ) := by
  obtain ⟨p,q,s,t,i,j⟩ := h.dom
  have n : (d:ℝ) ≤ J := by exact_mod_cast h.per
  have lo := h.lo
  have hi := h.hi
  obtain ⟨e,a,b,c,l,m⟩ := h.data
  have w : (yard x r τ).L1 < d := by
    rw [abs_le] at a; exact_mod_cast (show ((yard x r τ).L1:ℝ) < d by linarith)
  refine ⟨by exact_mod_cast (show (2:ℝ) ≤ d by linarith),by exact_mod_cast (show (0:ℝ) < J by linarith),
    w,by have e' : (yard x r τ).L1 = (yard x r τ).L2 := rfl
         rwa [← e'],by rw [l]; linarith,?_,by rw [m]; linarith [h.t0],by
         unfold Box.t1; rw [m,l]; linarith [h.t1]⟩
  intro v hv
  rw [mem_s] at hv
  rw [abs_le] at a b c
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hv
  have g1 : ((yard x r τ).x1:ℝ) ≤ v.1 := by exact_mod_cast h1
  have g2 : (v.1:ℝ) < (yard x r τ).x1+(yard x r τ).L1 := by exact_mod_cast h2
  have g3 : ((yard x r τ).x2:ℝ) ≤ v.2 := by exact_mod_cast h3
  have g4 : (v.2:ℝ) < (yard x r τ).x2+(yard x r τ).L2 := by exact_mod_cast h4
  have q' : -(d:ℝ) ≤ v.1 ∧ (v.1:ℝ) < 2*d ∧ -(d:ℝ) ≤ v.2 ∧ (v.2:ℝ) < 2*d :=
    ⟨by linarith,by linarith,by linarith,by linarith⟩
  exact_mod_cast q'

theorem inside {F : FHG.Flag} (e : F.x = x) (f : F.r = r) (q : Reads F R) :
    Room (yard x r τ) R := by
  obtain ⟨ph,u,v,hu,hv,rfl⟩ := q
  subst e f
  exact (trial_box ph h.lo h.deep hu hv).2

end Fits

theorem room_nest {V : Box} (h : Room V R) : FH.QG.SH.MF.Nest V R :=
  ⟨by linarith [h.x.1],by linarith [h.x.2],by linarith [h.y.1],by linarith [h.y.2],
    by linarith [h.lo],by linarith [h.hi]⟩

/-- the shift can avoid any countable set of upper faces -/
theorem shift_exists (x : V3) (r : ℝ) {s : Set ℝ} (hs : s.Countable) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ 1 ∧ (yard x r τ).t1 ∉ s := by
  let c := (yard x r 0).t1
  have e (τ) : (yard x r τ).t1 = τ + c := by
    simp only [c,yard,cand,Box.t1]; ring
  have a : ((fun t => t - c) '' s).Countable := hs.image _
  have b : ¬ (Set.Icc (0:ℝ) 1) ⊆ (fun t => t - c) '' s := fun h =>
    (Cardinal.Real.Icc_countable_iff.mp (a.mono h)).not_gt one_pos
  obtain ⟨τ,i,j⟩ := Set.not_subset.mp b
  exact ⟨τ,i.1,i.2,fun h => j ⟨_,h,by rw [e]; ring⟩⟩

theorem seat {A : Fold d J G} {W : Window G} (h : Fits d J x r τ) (w : Wide A W)
    (f : (yard x r τ).t1 ∉ faces J G) :
    Seat d J (yard x r τ) G (Cut.localG A W) (outside d J (yard x r τ) G) := by
  have p := h.place
  have c : Cut A W (yard x r τ) := ⟨h.small,w.cover (inner p)⟩
  exact ⟨p,based A,c.before p.pos p.hJ,apart f⟩

#print axioms Fits.place
#print axioms shift_exists
#print axioms seat
end P84B
