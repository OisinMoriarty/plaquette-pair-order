import FH.CT_Lattice
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}


abbrev One (d : ℕ) := Pl d × Letter × Letter

def single (A : Tile d J L) (B : Tile e K L) (x : One d) : One e :=
  (A.s.xy B.s x.1, x.2)

def anchor (A : Tile d J L) (B : Tile e K L) (x : Site) : Site :=
  unp (A.s.xy B.s (tp d x))

def bear (A : Tile d J L) (B : Tile e K L) : FreeEvent → FreeEvent
  | .move x b m n p q => .move (A.anchor B x) b m n p q
  | .pin x m p => .pin (A.anchor B x) m p

lemma ok (A : Tile d J L) (B : Tile e K L) {x : FreeEvent} (h : FHG.okT d x) :
    FHG.okT e (A.bear B x) := by
  cases x <;> exact ⟨dom _,h.2⟩

def carry (A : Tile d J L) (B : Tile e K L) (x : EvT d) : EvT e :=
  ⟨A.bear B x.1,evo_mem.2 (A.ok B (evo_mem.1 x.2))⟩

def act (A : Tile d J L) (B : Tile e K L) : Ac d → Ac e
  | .inl x => .inl (A.carry B x)
  | .inr p => .inr (p.1.map (A.single B),p.2)

def tick (A : Tile d J L) (B : Tile e K L) (x : ℝ × Ac d) : ℝ × Ac e :=
  (x.1 + A.t.off B.t, A.act B x.2)

def Safe (A : Tile d J L) (a : Ac d) : Prop := ∀ x ∈ uo a, x.1 ∈ A.s.sites

lemma marker (A : Tile d J L) (B : Tile e K L) (a : Ac d) : isMk (A.act B a) = isMk a := by
  cases a <;> rfl

lemma act_gd (A : Tile d J L) (B : Tile e K L) {a : Ac d} (h : gd a) : gd (A.act B a) := by
  cases a with
  | inl _ => trivial
  | inr p =>
    obtain ⟨x,l,r,s,rfl⟩ := h
    exact ⟨A.s.xy B.s x,l,r,s,rfl⟩

lemma pin (A : Tile d J L) (B : Tile e K L) (a : Ac d) : isPn (A.act B a) = isPn a := by
  rcases a with ⟨_|_,_⟩|_ <;> rfl

end Tile
#print axioms Tile.act_gd
end FH.CT
