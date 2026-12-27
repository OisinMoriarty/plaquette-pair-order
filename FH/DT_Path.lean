/-
The graph of one interior move uses the two physical nodes and two floor stations. There are three edges per move. All original ends are unchanged.
-/
import FH.DT_Marked
import FH.DT_Invar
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

def Interior (Q : Box) (t : ℝ) (e : FreeEvent) : Prop :=
  Q.t0 < t ∧ t < Q.t1 ∧ ∃ x o a b a' b', e = .move x o a b a' b' ∧
    x ∈ Q.sites ∧ nbr x o ∈ Q.sites ∧ ordMove a b a' b' = true

def pair : FreeEvent → Bool → Unit1
  | .move x o a b a' b' => fun i => if i then ⟨nbr x o,b,b'⟩ else ⟨x,a,a'⟩
  | .pin x a a' => fun _ => ⟨x,a,a'⟩

def nd (t : ℝ) (u : Unit1) := Node.phys u.x t u.a u.a' 0 none
def num (e : FreeEvent) : ℤ := (pair e false).a.n - (pair e false).a'.n
def parityE (e : FreeEvent) : ZMod 2 := (pair e false).a'.par - (pair e false).a.par

def idx (n : ℕ) : Fin n × Bool ≃ Fin (n*2) := Fintype.equivFinOfCardEq (by simp)
theorem ord_labels {a b a' b' : Letter} (h : ordMove a b a' b' = true) :
    (a.n-a'.n = -1 ∨ a.n-a'.n = 0 ∨ a.n-a'.n = 1) ∧
    a'.par-a.par = b'.par-b.par := by
  revert h; cases a <;> cases b <;> cases a' <;> cases b' <;> decide

theorem Interior.nodeIn {t : ℝ} {e : FreeEvent} (h : Interior Q t e) (b : Bool) :
    (nd t (pair e b)).In Q := by
  obtain ⟨ht,ht',x,o,a,b',a',b'',rfl,hx,hn,_⟩ := h
  exact ⟨by cases b; exacts [hx,hn],ht,ht'⟩

theorem Interior.adj {t : ℝ} {e : FreeEvent} (h : Interior Q t e) :
    adjacent (pair e false).x (pair e true).x := by
  obtain ⟨_,_,x,o,a,b,a',b',rfl,_⟩ := h
  cases o <;> norm_num [pair,adjacent,nbr]

theorem Interior.ne {t : ℝ} {e : FreeEvent} (h : Interior Q t e) :
    (pair e false).x ≠ (pair e true).x := fun u => by
  have a := h.adj
  simp [u,adjacent] at a

theorem Interior.lab {t : ℝ} {e : FreeEvent} (h : Interior Q t e) :
    num e = -1 ∨ num e = 0 ∨ num e = 1 := by
  obtain ⟨_,_,x,o,a,b,a',b',rfl,_,_,h⟩ := h
  exact (ord_labels h).1

theorem Interior.rule {t : ℝ} {e : FreeEvent} (h : Interior Q t e) :
    num e = (nd t (pair e true)).dn ∧ parityE e = (nd t (pair e true)).dpar := by
  obtain ⟨_,_,x,o,a,b,a',b',rfl,_,_,h⟩ := h
  exact ⟨show a.n-a'.n = b'.n-b.n by linarith [ord_cons h],(ord_labels h).2⟩


abbrev V (n : ℕ) := Fin (n*2+n*2)
abbrev E (n : ℕ) := Fin (n+(n+n))
def phys (i : Fin n) (b : Bool) : V n := Fin.castAdd (n*2) (idx n (i,b))
def stat (i : Fin n) (b : Bool) : V n := Fin.natAdd (n*2) (idx n (i,b))

def unitV (ev : Fin n → FreeEvent) (v : Fin (n*2)) : Unit1 :=
  pair (ev ((idx n).symm v).1) ((idx n).symm v).2
def node (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : V n → Node :=
  Fin.append (fun v => nd (ts ((idx n).symm v).1) (unitV ev v))
    (fun v => Node.station (unitV ev v).x ⌊ts ((idx n).symm v).1⌋)

def link (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (Λ : ℝ)
    (i : Fin n) (v w : V n) : GEdge (n*2+n*2) :=
  ⟨v,w,num (ev i),parityE (ev i),((node ts ev v).site,(node ts ev v).time),
    ((node ts ev w).site,(node ts ev w).time),true,Λ⟩
def inserted (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (Λ : ℝ) : Graph where
  N := n*2+n*2
  node := node ts ev
  E := n+(n+n)
  edge := Fin.append (fun i => link ts ev Λ i (phys i false) (stat i false))
    (Fin.append (fun i => link ts ev Λ i (stat i false) (stat i true))
      (fun i => link ts ev Λ i (stat i true) (phys i true)))

theorem node_phys (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (i : Fin n) (b : Bool) :
    node ts ev (phys i b) = nd (ts i) (pair (ev i) b) := by
  simp only [node,phys,Fin.append_left,unitV,Equiv.symm_apply_apply]
theorem node_stat (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (i : Fin n) (b : Bool) :
    node ts ev (stat i b) = Node.station (pair (ev i) b).x ⌊ts i⌋ := by
  simp only [node,stat,Fin.append_right,unitV,Equiv.symm_apply_apply]

theorem vertex (v : V n) : ∃ i b, v = phys i b ∨ v = stat i b := by
  refine Fin.addCases (m := n*2) (n := n*2) (fun z => ?_) (fun z => ?_) v
  · obtain ⟨⟨i,b⟩,rfl⟩ := (idx n).surjective z
    exact ⟨i,b,Or.inl rfl⟩
  · obtain ⟨⟨i,b⟩,rfl⟩ := (idx n).surjective z
    exact ⟨i,b,Or.inr rfl⟩

theorem phys_inj {i j : Fin n} {a b : Bool} : phys i a = phys j b ↔ i = j ∧ a = b := by
  simp only [phys,Fin.castAdd_inj,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
theorem stat_inj {i j : Fin n} {a b : Bool} : stat i a = stat j b ↔ i = j ∧ a = b := by
  simp only [stat,Fin.natAdd_inj,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
theorem diff {i j : Fin n} {a b : Bool} : phys i a ≠ stat j b := by
  intro e
  have p := congrArg Fin.val e
  have t := (idx n (i,a)).isLt
  simp [phys,stat] at p
  omega

def l (i : Fin n) : E n := Fin.castAdd (n+n) i
def c (i : Fin n) : E n := Fin.natAdd n (Fin.castAdd n i)
def r (i : Fin n) : E n := Fin.natAdd n (Fin.natAdd n i)

theorem edges (e : E n) : ∃ i, e = l i ∨ e = c i ∨ e = r i := by
  refine Fin.addCases (m := n) (n := n+n) (fun i => ⟨i,Or.inl rfl⟩) (fun z => ?_) e
  refine Fin.addCases (m := n) (n := n)
    (fun i => ⟨i,Or.inr (Or.inl rfl)⟩) (fun i => ⟨i,Or.inr (Or.inr rfl)⟩) z

theorem edge_l (i : Fin n) :
    (inserted ts ev Λ).edge (l i) = link ts ev Λ i (phys i false) (stat i false) := by
  simp only [l,inserted,Fin.append_left]
theorem edge_c (i : Fin n) :
    (inserted ts ev Λ).edge (c i) = link ts ev Λ i (stat i false) (stat i true) := by
  simp only [c,inserted,Fin.append_left,Fin.append_right]
theorem edge_r (i : Fin n) :
    (inserted ts ev Λ).edge (r i) = link ts ev Λ i (stat i true) (phys i true) := by
  simp only [r,inserted,Fin.append_right]
end Charge
end FH.DT
#print axioms FH.DT.Charge.vertex
#print axioms FH.DT.Charge.edges
