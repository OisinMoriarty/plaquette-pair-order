/- A finite alphabet with O(perimeter) symbols for crossing labels.
   Both halves are included. The word pair is kept separately. -/
import FH.HX_WZ
import FH.D_Stmt1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR
local notation "er" => ENNReal.ofReal
variable {Q : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
variable {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}

abbrev Mark (Q : Box) := Face × Fin (Q.L1 + Q.L2) × Letter × Letter × Letter × Letter

def tangent (Q : Box) (f : Face) (x : Site) : ℕ :=
  match f with
  | .x1lo | .x1hi => (x.2 - Q.x2).toNat
  | _ => (x.1 - Q.x1).toNat

lemma tangent_lt {x : Site} (hx : x ∈ Q.sites) (f : Face) :
    tangent Q f x < Q.L1 + Q.L2 := by
  obtain ⟨⟨a,b⟩,c,d⟩ := HX.Cu.mem_s.1 hx
  cases f <;> simp only [tangent] <;> omega

def mark (h : d.Ok Q) (i : Fin d.n) : Mark Q :=
  (d.f i, ⟨tangent Q (d.f i) (d.inn i).x,tangent_lt (h.2 i).2.1 _⟩,
    (d.inn i).a,(d.inn i).a',(d.out i).a,(d.out i).a')

lemma location {f : Face} {x y x' y' : Site}
    (hf : f.temporal = false) (hx : x ∈ Q.sites) (hx' : x' ∈ Q.sites)
    (a : adjacent x y) (a' : adjacent x' y')
    (b : faceDepth Q f x 0 = 0) (c : faceDepth Q f y 0 = -1)
    (b' : faceDepth Q f x' 0 = 0) (c' : faceDepth Q f y' 0 = -1)
    (ht : tangent Q f x = tangent Q f x') : x = x' ∧ y = y' := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := HX.Cu.mem_s.1 hx
  obtain ⟨⟨t1,t2⟩,t3,t4⟩ := HX.Cu.mem_s.1 hx'
  unfold adjacent at a a'
  cases f <;> simp only [Face.temporal, Bool.true_eq_false, faceDepth, tangent] at hf b c b' c' ht
  all_goals
    norm_cast at b c b' c'
    constructor <;> apply Prod.ext <;> omega

lemma mark_eq {d' : CoreDatum} (h : d.Ok Q) (h' : d'.Ok Q)
    (i : Fin d.n) (j : Fin d'.n) (e : mark h i = mark h' j) :
    d.f i = d'.f j ∧ d.inn i = d'.inn j ∧ d.out i = d'.out j := by
  simp only [mark,Prod.mk.injEq,Fin.mk.injEq] at e
  obtain ⟨ef,et,e1,e2,e3,e4⟩ := e
  obtain ⟨hf,hx,_,a,b,c,_⟩ := h.2 i
  obtain ⟨_,hx',_,a',b',c',_⟩ := h'.2 j
  rw [← ef] at b' c' et
  obtain ⟨u,v⟩ := location hf hx hx' a a' b c b' c' et
  have ext {j k : Unit1} (e : j.x = k.x) (e' : j.a = k.a) (g : j.a' = k.a') : j = k := by
    cases j; cases k; congr
  exact ⟨ef,ext u e1 e2,ext v e3 e4⟩

end FH.J8
#print axioms FH.J8.mark_eq
