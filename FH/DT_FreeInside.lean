/-
Locate an observation on one leaf, including integer times on the lower boundary. A guard of one leaf plus the parent wall suffices.
-/
import FH.DT_FreePack
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}
variable {a D Cp Cb M H r w0 σ : ℝ}
open Oct Mirror
variable {j : ℕ} {p : Pad} {cμ cp : ℝ}
variable {x y : ℤ} {v : Site} {t g : ℝ}

structure Origin (m : ℕ) (Q : Box) : Prop where
  x : Q.x1 = 0
  y : Q.x2 = 0
  w : Q.L1 = m
  h : Q.L2 = m
  lo : Q.t0 = 0
  hi : Q.t1 = m

theorem box_contact (hx : v ∈ (FHG.tbox m m).sites) (a : 0 < t)
    (h : Oct.place v t ∈ region p) :
    v ∈ p.box.sites ∧ p.box.t0 ≤ t ∧ t < p.box.t1 := by
  have hx' : (0 ≤ v.1 ∧ v.1 < m) ∧ 0 ≤ v.2 ∧ v.2 < m := (mem_bx v).mp hx
  rw [region_mem] at h
  dsimp [Oct.place] at h
  have t0 : (p.T:ℝ) ≤ t := (Nat.cast_le.2 h.2.2.2.2.1).trans (Nat.floor_le a.le)
  have t1 := (Nat.floor_lt a.le).1 h.2.2.2.2.2
  rw [Pad.fin]
  refine ⟨mem_s.2 ?_,t0,t1⟩
  dsimp [Pad.box]
  omega

def rect (x y : ℤ) (w h : ℕ) :=
  Finset.Ico x (x+w) ×ˢ Finset.Ico y (y+h)

def mark (x y : ℤ) (n : ℕ) : Site := (x+n,y+n)

variable {W Ht : ℕ}

theorem mark_leaf (h1 : 2*n ≤ W) (h2 : 2*n ≤ Ht)
    (h : mark x y n ∈ p.box.sites) (s : p.side ≤ n) : p.box.sites ⊆ rect x y W Ht := by
  intro z hz
  rw [mem_s] at h hz
  rw [rect,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ico]
  dsimp [mark,Pad.box] at h hz
  omega

theorem mark_parent (h : 1 ≤ n) (h1 : 2*n ≤ W) (h2 : 2*n ≤ Ht)
    (u : g ≤ x) (v : x+(W:ℝ)+g ≤ m) (u' : g ≤ y) (v' : y+(Ht:ℝ)+g ≤ m) (hg : 0 ≤ g) :
    mark x y n ∈ (FHG.tbox m m).sites := by
  have xl : 0 ≤ x := by exact_mod_cast hg.trans u
  have yl : 0 ≤ y := by exact_mod_cast hg.trans u'
  have xr : x+W ≤ (m:ℤ) := by exact_mod_cast (show x+(W:ℝ) ≤ m by linarith)
  have yr : y+Ht ≤ (m:ℤ) := by exact_mod_cast (show y+(Ht:ℝ) ≤ m by linarith)
  apply (mem_bx _).mpr
  dsimp [mark]
  omega

theorem rect_quiet (o : Origin m Q) (wall : Unrestricted 16 Q lam)
    (p1 : p.box.sites ⊆ rect x y W Ht)
    (u : g ≤ x) (v : x+(W:ℝ)+g ≤ m) (u' : g ≤ y) (v' : y+(Ht:ℝ)+g ≤ m)
    (t0 : g ≤ t) (t1 : t+g ≤ m) (g0 : p.side+(17:ℝ) ≤ g)
    (tq : p.box.t0 ≤ t) (tr : t < p.box.t1) : quiet lam p.box := by
  intro a ha hit
  obtain ⟨_,_,_,f,hf⟩ := wall a ha
  obtain ⟨hx,hl,hr⟩ := hit
  obtain ⟨⟨x1,x2⟩,⟨y1,y2⟩⟩ := (show
      (x ≤ a.u.x.1 ∧ a.u.x.1 < x+W) ∧ (y ≤ a.u.x.2 ∧ a.u.x.2 < y+Ht) from
    by simpa only [rect,Finset.mem_product,Finset.mem_Ico] using p1 hx)
  have x1' : (x:ℝ) ≤ a.u.x.1 := by exact_mod_cast x1
  have x2' : (a.u.x.1:ℝ) + 1 ≤ x+(W:ℝ) := by exact_mod_cast (show a.u.x.1+1 ≤ x+W by omega)
  have y1' : (y:ℝ) ≤ a.u.x.2 := by exact_mod_cast y1
  have y2' : (a.u.x.2:ℝ) + 1 ≤ y+(Ht:ℝ) := by exact_mod_cast (show a.u.x.2+1 ≤ y+Ht by omega)
  have q : p.box.t1 = p.box.t0 + (p.side:ℝ) := rfl
  have h : 0 ≤ (p.side:ℝ) := by positivity
  cases f <;> simp only [faceDepth,o.x,o.y,o.w,o.h,o.lo,o.hi,Int.cast_zero] at hf <;> linarith


theorem located (o : Origin m Q) (wall : Unrestricted 16 Q lam)
    (h1 : 2 * 2^j ≤ W) (h2 : 2 * 2^j ≤ Ht)
    (u : g ≤ x) (v : x+(W:ℝ)+g ≤ m) (u' : g ≤ y) (v' : y+(Ht:ℝ)+g ≤ m)
    (t0 : g ≤ t) (t1 : t+g ≤ m) (g0 : (2:ℝ)^j + 17 ≤ g) :
    ∃ p ∈ mesh m j, Interior lam (mark x y (2^j)) (rect x y W Ht) t p := by
  have hg : 0 < g := lt_of_lt_of_le (by positivity) g0
  have hx := mark_parent (by exact Nat.one_le_pow _ _ (by decide)) h1 h2 u v u' v' hg.le
  have h := pt_space hx (hg.trans_le t0) (show t < m by linarith)
  let p := pick m j (clear m) (Oct.place (mark x y (2^j)) t)
  have hp : p ∈ mesh m j := pick_leaf h
  have hr : Oct.place (mark x y (2^j)) t ∈ region p := self_region .. 
  obtain ⟨hs,ha,hb⟩ := box_contact hx (hg.trans_le t0) hr
  have sub := mark_leaf h1 h2 hs (cap hp)
  have q : (p.side:ℝ) ≤ 2^j := by exact_mod_cast cap hp
  exact ⟨p,hp,hs,sub,ha,hb.le,rect_quiet o wall sub u v u' v' t0 t1 (by linarith) ha hb⟩

end Free
end FH.DT
#print axioms FH.DT.Free.located

