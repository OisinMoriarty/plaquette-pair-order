import FH.K_Rk
import FH.R7_Hist
import FH.Trials_Tests

noncomputable section
namespace P84T
open FH FH.RiskH.Translate Classical

/-- Crossing identifiers are retained even if a period seam changes the copy.
No hypothesis about noncrossing edges or the ambient vertex list. -/
structure Chart (Q : Box) (a : Site) (j : ℤ) (G L : B.Graph) : Prop where
  cr : L.crossing (shift a j Q) = G.crossing Q
  face : ∀ e ∈ G.crossing Q, L.face (shift a j Q) e = G.face Q e
  sign : ∀ e ∈ G.crossing Q, L.sne (shift a j Q) e = G.sne Q e
  site : ∀ e ∈ G.crossing Q, (L.inner (shift a j Q) e).site = (G.inner Q e).site + a
  base : ∀ e ∈ G.crossing Q, B.baseOf (shift a j Q) (L.inner (shift a j Q) e) =
    B.baseOf Q (G.inner Q e) + j
  parity : ∀ e ∈ G.crossing Q, L.pe e = G.pe e

theorem lattice (Q : Box) (a : Site) (j : ℤ) :
    (shift a j Q).OnLattice ↔ Q.OnLattice := by simp [Box.OnLattice,shift]

namespace Chart
variable {Q : Box} {a : Site} {j : ℤ} {G L : B.Graph} (h : Chart Q a j G L)
include h

theorem tree {f : Face} (hf : f.temporal = true) (m n : ℕ) (k : ℕ × ℕ) :
    B.capTree L (shift a j Q) f m n k = B.capTree G Q f m n k := by
  induction m generalizing n k with
  | zero =>
    rw [B.capTree,B.capTree,h.cr]
    congr 2
    apply Finset.filter_congr
    intro e he
    have r := region (a:=a) (j:=j) (Q:=Q) ⟨f,n,k.1,k.2⟩ (G.site2 Q e)
    have u : L.site2 (shift a j Q) e = tag a j f (G.site2 Q e) := by
      cases f <;> simp [Face.temporal] at hf <;> simp [B.Graph.site2,h.site e he,tag]
    rw [h.face e he,u]
    exact and_congr_right fun _ => r
  | succ m ih =>
    rw [B.capTree,B.capTree]
    exact congrArg _ (funext fun i => ih _ _)

theorem data (b : ℕ) : K.dat b (shift a j Q) L = K.dat b Q G := by
  unfold K.dat
  have s : (shift a j Q).s = Q.s := rfl
  rw [h.cr,s,h.tree (f:=.tlo) rfl,h.tree (f:=.thi) rfl]
  congr 1
  · funext e; split_ifs with he
    · exact h.face e he
    · rfl
  · funext e; split_ifs with he
    · exact h.sign e he
    · rfl
  · rw [lattice]
    exact propext (and_congr_right fun _ => forall_congr' fun e =>
      forall_congr' fun he => by rw [h.sign e he])

theorem ranks (b : ℕ) : K.rkK b (shift a j Q) L = K.rkK b Q G := congrArg K.pick (h.data b)

theorem action {e : ℕ} (he : e ∈ G.crossing Q) (l : ℕ) :
    L.capAct (shift a j Q) e l = move a j (G.capAct Q e l) := by
  have t (z : ℤ) : B.capTime (shift a j Q) (z+j) l = B.capTime Q z l + j := by
    simp only [B.capTime,shift,Int.cast_add]; ring
  have u (f : Face) (x : Site) (v : ℝ) :
      faceFoot f (x+a) (v+j) = tag a j f (faceFoot f x v) := by
    cases f <;> simp [faceFoot,tag]
  simp only [B.Graph.capAct,h.sign e he,h.parity e he,h.base e he,h.face e he,
    h.site e he,t,u,move]
  rfl

theorem caps (b : ℕ) :
    B.capsOf (K.rkK b) (shift a j Q) L = (B.capsOf (K.rkK b) Q G).map (move a j) := by
  rw [B.capsOf,B.capsOf,h.cr,h.ranks,List.map_map]
  exact List.map_congr_left fun e he => h.action ((Finset.mem_sort _).mp he) _

#print axioms tree
#print axioms data
#print axioms ranks
#print axioms action
#print axioms caps
end Chart

abbrev project (G : FHG.Graph) := W.toB (T.tG G)
abbrev actual := T.pull (W.rkF (K.rkK b₀))

variable {Q : Box} {a : Site} {j : ℤ} {G L : FHG.Graph}

theorem transport (h : Chart Q a j (project G) (project L)) :
    (FHG.capsOf actual (shift a j Q) L).Perm ((FHG.capsOf actual Q G).map (move a j)) := by
  unfold actual
  rw [← T.capsOf_eq,← T.capsOf_eq]
  have x := R7.caps_eqF (K.rkK b₀) (shift a j Q) (T.tG L)
  have y := (R7.caps_eqF (K.rkK b₀) Q (T.tG G)).map (move a j)
  exact x.trans ((h.caps b₀) ▸ y.symm)

#print axioms transport
end P84T
