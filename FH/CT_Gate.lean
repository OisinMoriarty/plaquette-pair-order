import FH.CT_Matrix
import FH.R6_Fj
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

/-- A partial translation of spatial sites, bonds and time levels. -/
structure Gate (d J e K : ℕ) where
  xy : Route (FHG.tor d) (FHG.tor e)
  yx : Route (FHG.tor e) (FHG.tor d)
  inv : yx.fr = xy.fr.rev
  sorted : xy.fr.Ordered (ord _) (ord _)
  clk : Frame (Fin J) (Fin K)
  k : ℤ
  time : ∀ j ∈ clk.X, ((clk.u j).val : ℤ) = j.val + k
  int : ∀ j ∈ clk.X, 0 < j.val ∧ j.val + 1 < J
  int' : ∀ j ∈ clk.Y, 0 < j.val ∧ j.val + 1 < K

namespace Gate
variable (a : Gate d J e K)
def rev : Gate e K d J where
  xy := a.yx
  yx := a.xy
  inv := by rw [a.inv,Frame.rev_rev]
  sorted := by rw [a.inv]; exact a.sorted.rev
  clk := a.clk.rev
  k := -a.k
  time j hj := by
    have h := a.time (a.clk.v j) (a.clk.back j hj)
    rw [a.clk.uv j hj] at h
    change ((a.clk.v j).val : ℤ) = j.val + -a.k; omega
  int := a.int'
  int' := a.int

@[simp] theorem rev_rev : a.rev.rev = a := by simp [rev]

def nodes : Frame (Sl d × Fin J) (Sl e × Fin K) where
  X := a.xy.fr.X ×ˢ a.clk.X
  Y := a.xy.fr.Y ×ˢ a.clk.Y
  u z := (a.xy.fr.u z.1,a.clk.u z.2)
  v z := (a.xy.fr.v z.1,a.clk.v z.2)
  forth _ hz := Finset.mem_product.2
    ⟨a.xy.fr.forth _ (Finset.mem_product.1 hz).1,a.clk.forth _ (Finset.mem_product.1 hz).2⟩
  back _ hz := Finset.mem_product.2
    ⟨a.xy.fr.back _ (Finset.mem_product.1 hz).1,a.clk.back _ (Finset.mem_product.1 hz).2⟩
  vu _ hz := Prod.ext (a.xy.fr.vu _ (Finset.mem_product.1 hz).1) (a.clk.vu _ (Finset.mem_product.1 hz).2)
  uv _ hz := Prod.ext (a.xy.fr.uv _ (Finset.mem_product.1 hz).1) (a.clk.uv _ (Finset.mem_product.1 hz).2)

lemma nodes_rev : a.rev.nodes = a.nodes.rev := by
  simp only [rev,nodes,a.inv]
  rfl

lemma mem {z : Sl d × Fin J} : z ∈ a.nodes.X ↔ z.1 ∈ a.xy.fr.X ∧ z.2 ∈ a.clk.X :=
  Finset.mem_product

end Gate

#print axioms Gate.nodes_rev
end FH.CT
