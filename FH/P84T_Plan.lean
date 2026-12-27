import FH.P84T_Ends
import FH.An_Link
noncomputable section
namespace P84T
open FH Classical
open FHG (GEdge)
open FHG.Anchor (Copy)

/-- An edge table over arbitrary addresses. Only the incident vertices enter
the resulting graph, and edge identifiers never change. -/
structure Plan (V : Type) where
  size : ℕ
  node : V → FHG.Node
  addr : Fin size → Bool → V
  orig : Fin size → Bool → Site × ℝ
  n : Fin size → ℤ
  p : Fin size → ZMod 2
  loc : Fin size → Bool
  fee : Fin size → ℝ

namespace Plan
variable {V : Type} (S : Plan V)

def used : Finset V :=
  Finset.univ.image fun u : Fin S.size × Bool => S.addr u.1 u.2

def index := (S.used.equivFin)

def point (v : Fin S.used.card) : V := (S.index.symm v).val

def idx (e : Fin S.size) (b : Bool) : Fin S.used.card :=
  S.index ⟨S.addr e b,Finset.mem_image.mpr ⟨(e,b),Finset.mem_univ _,rfl⟩⟩

def graph : FHG.Graph :=
  ⟨S.used.card, fun v => S.node (S.point v), S.size, fun e =>
    ⟨S.idx e false, S.idx e true, S.n e, S.p e, S.orig e false, S.orig e true, S.loc e, S.fee e⟩⟩

theorem injective : Function.Injective S.point :=
  fun _ _ h => S.index.symm.injective (Subtype.ext h)

@[simp] theorem at_idx (e b) : S.point (S.idx e b) = S.addr e b := by
  simp [point,idx]

theorem id_iff (e b v) : S.idx e b = v ↔ S.addr e b = S.point v := by
  rw [← S.injective.eq_iff,S.at_idx]

theorem occurs (v : Fin S.used.card) : ∃ e b, S.idx e b = v := by
  have h : S.point v ∈ S.used := (S.index.symm v).property
  obtain ⟨⟨e,b⟩,_,u⟩ := Finset.mem_image.mp h
  exact ⟨e,b,(S.id_iff ..).mpr u⟩

theorem live : FHGR.U.NoIso S.graph := by
  intro v
  obtain ⟨e,b,h⟩ := S.occurs v
  refine ⟨e,?_⟩
  cases b
  · exact Or.inl h
  · exact Or.inr h

theorem at_tip (e b) : tip S.graph e b = S.node (S.addr e b) := by
  cases b <;> simp [tip,graph]

def rule (v : V) :=
  (∑ e, if S.addr e true = v then S.n e else 0) -
    (∑ e, if S.addr e false = v then S.n e else 0) = (S.node v).dn - (S.node v).src ∧
    (∑ e, ((if S.addr e true = v then S.p e else 0) +
      (if S.addr e false = v then S.p e else 0))) = (S.node v).dpar

theorem local_rule (v : Fin S.used.card) :
    FHG.LocalRule S.graph v ↔ S.rule (S.point v) := by
  simp only [FHG.LocalRule,graph,id_iff,rule]

def Valid (Q : Box) : Prop :=
  (∀ e, S.n e = -1 ∨ S.n e = 0 ∨ S.n e = 1) ∧
  (∀ e, FHG.EdgeKind (S.orig e false) (S.orig e true)) ∧
  (∀ e b, let x := S.node (S.addr e b)
          x.site = (S.orig e b).1 ∧ |x.time - (S.orig e b).2| ≤ 1 + η/2 ∧
          FHGR.U.EndH x (S.orig e b)) ∧
  (∀ v x u l r s b, S.node v = .phys x u l r s b → s = 0 ∨ s = 1 ∨ s = -1) ∧
  (∀ v x u l r s j, S.node v = .phys x u l r s (some j) →
    |u - (j:ℝ)| ≤ η/2 ∧ s = 0 ∧ ∀ e f b c, S.addr e b = v → S.addr f c = v → e = f) ∧
  (∀ v w, (S.node v).isPhys = true → (S.node w).isPhys = true →
    (S.node v).site = (S.node w).site → (S.node v).time = (S.node w).time → v = w) ∧
  ∀ v, (S.node v).In Q → S.rule v

theorem ok {Q : Box} (h : S.Valid Q) : FHGR.U.GraphOk Q S.graph := by
  obtain ⟨lab,kind,ends,src,cap,dist,loc⟩ := h
  refine ⟨⟨lab,kind,?_,fun v => src (S.point v),fun v _ => S.live v,?_,?_,?_⟩,
    S.live,fun v _ _ _ _ _ _ h => (cap (S.point v) _ _ _ _ _ _ h).1,?_⟩
  · intro e
    simp only [graph,at_idx]
    exact ⟨(ends e false).1,(ends e true).1,(ends e false).2.1,(ends e true).2.1⟩
  · intro v x u l r s j h
    obtain ⟨_,p,q⟩ := cap (S.point v) x u l r s j h
    obtain ⟨e,b,z⟩ := S.occurs v
    refine ⟨p,e,?_,?_⟩
    · cases b
      · exact Or.inl z
      · exact Or.inr z
    · intro f hf
      rcases hf with t|t
      · exact q f e false b ((S.id_iff ..).mp t) ((S.id_iff ..).mp z)
      · exact q f e true b ((S.id_iff ..).mp t) ((S.id_iff ..).mp z)
  · exact fun v w ne a b x y => ne (S.injective (dist _ _ a b x y))
  · exact fun v i => (S.local_rule v).mpr (loc _ i)
  · intro e
    simp only [graph,at_idx]
    exact ⟨(ends e false).2.2,(ends e true).2.2⟩

#print axioms live
#print axioms at_tip
#print axioms local_rule
#print axioms ok
end Plan
end P84T
