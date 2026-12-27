import FH.CT_Star
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

/-- Information about a mark used by the one-cube record, edge test and insertion. -/
inductive Role where
  | un (t : ℝ) (l r : Letter) (s : ℤ)
  | ps
  | ed

def Role.slide (k : ℤ) : Role → Role
  | .un t l r s => .un (t+k) l r s
  | .ps => .ps
  | .ed => .ed

abbrev Token (d J : ℕ) := RC d J × Role

def role : MkB d J → Role
  | .un _ t l r s => .un t.val l r s
  | .ps .. => .ps
  | .ed .. => .ed

def token (z : MkB d J) : Token d J := (z.cell,role z)

def See (G : Finset (MkB d J)) (p : Token d J) : Prop :=
  ∃ z ∈ G, token z = p

lemma See.mono {G H : Finset (MkB d J)} {p : Token d J} (h : See G p) (l : G ⊆ H) :
    See H p := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z,l hz,rfl⟩

namespace Gate
variable {a : Gate d J e K}

def tok (a : Gate d J e K) (p : Token d J) : Token e K := (a.phi p.1,p.2.slide a.k)

def Sends (a : Gate d J e K) (G : Finset (MkB d J)) (H : Finset (MkB e K)) : Prop :=
  ∀ z ∈ G, See H (a.tok (token z))

def MR (a : Gate d J e K) (G : Finset (MkB d J)) (H : Finset (MkB e K)) : Prop :=
  a.Sends G H ∧ a.rev.Sends H G

theorem MR.empty : a.MR ∅ ∅ := by simp [MR,Sends]

open Classical in
theorem MR.union {G G' H H'} (h : a.MR G G') (m : a.MR H H') : a.MR (G∪H) (G'∪H') := by
  constructor
  · intro z hz
    rcases Finset.mem_union.1 hz with g|u
    · exact (h.1 z g).mono Finset.subset_union_left
    · exact (m.1 z u).mono Finset.subset_union_right
  · intro z hz
    rcases Finset.mem_union.1 hz with g|u
    · exact (h.2 z g).mono Finset.subset_union_left
    · exact (m.2 z u).mono Finset.subset_union_right

end Gate

#print axioms Gate.MR.union
end FH.CT
