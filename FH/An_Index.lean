/-
FH.An_Index. Coordinates of vertices and edges in the finite window. The last vertex receives only ends outside it.
-/
import FH.An_Test
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000
abbrev Copy := ℤ × ℤ × ℤ
abbrev keys := cps 2
abbrev Index := Fin keys.length

def ix (G : FHG.Graph) (c : Copy) (i : Fin G.N) : Fin (keys.length*G.N+1) :=
  if h : ∃ j : Index, keys.get j = c then (finProdFinEquiv (h.choose,i)).castSucc
  else Fin.last _

def offset (d J : ℕ) (p : Site × ℝ) : Copy :=
  (p.1.1 / d,p.1.2 / d,⌊p.2 / J⌋)
def label (G : FHG.Graph) (j : Index) (e : Fin G.E) : Fin (keys.length*G.E) :=
  finProdFinEquiv (j,e)
def dummy (d J : ℕ) : FHG.Node := .station (100*d,100*d) (100*J)

theorem at_index (d J : ℕ) (G : FHG.Graph) (c : Copy) (i : Fin G.N) :
    (liftWindow d J G).node (ix G c i) =
      if c ∈ keys then shNode d J c (G.node i) else dummy d J := by
  by_cases h : ∃ j : Index, keys.get j = c
  · have hm : c ∈ keys := List.mem_iff_get.2 h
    rw [ix,dif_pos h,if_pos hm]
    let j := h.choose
    let u := finProdFinEquiv (j,i)
    let z (v : Fin (keys.length*G.N)) := shNode d J (keys.get (finProdFinEquiv.symm v).1)
      (G.node (finProdFinEquiv.symm v).2)
    change (if s : u.val < keys.length*G.N then z ⟨u.val,s⟩ else dummy d J) = _
    rw [dif_pos u.isLt]
    change z u = _
    simp only [z,u,Equiv.symm_apply_apply]
    rw [show keys.get j = c from h.choose_spec]
  have hm : c ∉ keys := mt List.mem_iff_get.1 h
  rw [ix,dif_neg h,if_neg hm]
  let z (v : Fin (keys.length*G.N)) := shNode d J (keys.get (finProdFinEquiv.symm v).1)
    (G.node (finProdFinEquiv.symm v).2)
  change (if s : keys.length*G.N < keys.length*G.N then z ⟨_,s⟩ else dummy d J) = _
  rw [dif_neg (lt_irrefl _)]

theorem step_pair (d J : ℕ) (G : FHG.Graph) (j : Index) (e : Fin G.E) :
    let L := liftWindow d J G
    let a := L.edge (label G j e)
    a.tl = ix G (keys.get j + offset d J (G.edge e).tl₀) (G.edge e).tl ∧
    a.hd = ix G (keys.get j + offset d J (G.edge e).hd₀) (G.edge e).hd ∧
    a.pe = (G.edge e).pe ∧ a.ne = (G.edge e).ne := by
  simp only [liftWindow,label,Equiv.symm_apply_apply]
  exact ⟨rfl,rfl,trivial,trivial⟩

#print axioms at_index
#print axioms step_pair

theorem nd2 : keys.Nodup := by decide +kernel

theorem unique_addr (G : FHG.Graph) {a c : Copy} (h : a ∈ keys) (v u : Fin G.N) :
    ix G c v = ix G a u ↔ c = a ∧ v = u := by
  have ha := List.mem_iff_get.mp h
  by_cases k : c ∈ keys
  · have hc := List.mem_iff_get.mp k
    rw [ix,ix,dif_pos ha,dif_pos hc,Fin.castSucc_inj,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    rw [← nd2.get_inj_iff,hc.choose_spec,ha.choose_spec]
  rw [ix,ix,dif_neg (mt List.mem_iff_get.mpr k),dif_pos ha]
  exact iff_of_false (Fin.castSucc_lt_last _).ne' (fun e => k (e.1.symm ▸ h))
#print axioms unique_addr
end FHG.Anchor
