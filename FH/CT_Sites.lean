import FH.CT_Axis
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
namespace Axis
variable {A : Axis d L} {B : Axis e L}


def sites (A : Axis d L) : Finset (Pl d) := A.set ×ˢ A.set
def xy (A : Axis d L) (B : Axis e L) (p : Pl d) : Pl e := (A.push B p.1,A.push B p.2)

lemma site {x : Pl d} : x ∈ A.sites ↔ A.Pad x.1.val ∧ A.Pad x.2.val := by
  rw [sites,Finset.mem_product,mem,mem]

def spatial (A : Axis d L) (B : Axis e L) : Frame (Pl d) (Pl e) where
  X := A.sites
  Y := B.sites
  u := A.xy B
  v := B.xy A
  forth _ h := site.2 ⟨(site.1 h).1.fwd _,(site.1 h).2.fwd _⟩
  back _ h := site.2 ⟨(site.1 h).1.fwd _,(site.1 h).2.fwd _⟩
  vu _ h := Prod.ext (back _ (site.1 h).1) (back _ (site.1 h).2)
  uv _ h := Prod.ext (back _ (site.1 h).1) (back _ (site.1 h).2)

lemma lex (x y : Pl d) :
    ord (FHG.tor d) x < ord (FHG.tor d) y ↔
    x.1.val < y.1.val ∨ x.1.val = y.1.val ∧ x.2.val < y.2.val := by
  change x.1.val * d + x.2.val < y.1.val * d + y.2.val ↔ _
  rcases lt_trichotomy x.1.val y.1.val with h|h|h
  · have := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at this
    omega
  · rw [h]; omega
  · have := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at this
    omega

theorem sorted (A : Axis d L) (B : Axis e L) :
    (A.spatial B).Ordered (ord (FHG.tor d)) (ord (FHG.tor e)) := by
  intro x hx y hy
  rw [lex, lex]
  have x₁ := cast B (site.1 hx).1
  have x₂ := cast B (site.1 hx).2
  have y₁ := cast B (site.1 hy).1
  have y₂ := cast B (site.1 hy).2
  dsimp only [spatial,xy]
  omega

end Axis
#print axioms Axis.sorted
end FH.CT
