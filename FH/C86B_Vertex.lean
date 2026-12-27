/-
H.8. The signed probe carried by a full primitive. The physical current
runs on actual HI links, with positive arrival. Its row applied at each
vertex combines with the whole prescribed list from C86B_Pieces.
-/
import FH.C86B_Pieces
import FH.C86F_Letters

open FH.PA FH.PB FH.HI FH.AR FH.R6
noncomputable section
namespace FH.C86B
open Classical

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {κ : ℝ}

def vertexJ (b : SBas D) (ε : ℝ) (hor : Bool) (h₂ : 2 ≤ d)
    (v : (Ysy b ε hor d).V) (i : HI.Link d) : ℝ :=
  C86F.current b v.1 v.2.2 v.2.1 (FH.P.lkB d h₂ i)

variable (p : Piece b ε P hor d J κ)

def extraC (h₂ : 2 ≤ d) (i : HI.Link d) (t : ℝ) : ℝ :=
  ∑ k : Fin (config p).1.1, if (config p).2 k ≤ t then
    vertexJ b ε hor h₂ ((config p).1.2.1 k) i else 0

variable {p}

theorem Visible.vertex_row (hp : Visible p) (hD : D.Good) (h₂ : 2 ≤ d)
    (hs : ∀ z ∈ marks p, z.src = 0) (k : Fin (config p).1.1) (g : HI.Site d → ℝ) :
    ∑ x, g x * stepQ b ε hor ((config p).1.2.1 k) (vP d x) =
      ∑ i : HI.Link d, (g i.snd - g i.fst) * vertexJ b ε hor h₂ ((config p).1.2.1 k) i := by
  have h := C86F.current_row hD (hp.sources hs k) (hp.data.2 k)
    (fun x => g ((HX.vE d).symm x))
  rw [← Equiv.sum_comp (HX.vE d), ← Equiv.sum_comp (FH.P.lkB d h₂)] at h
  simpa only [FH.P.lkB_fs, FH.P.lkB_sn, Equiv.symm_apply_apply, vP, vertexJ, stepQ] using h

theorem Visible.vertex_mass (hp : Visible p) (hD : D.Good) (h₂ : 2 ≤ d)
    (hs : ∀ z ∈ marks p, z.src = 0) (k : Fin (config p).1.1) :
    ∑ i : HI.Link d, |vertexJ b ε hor h₂ ((config p).1.2.1 k) i| ≤
      (((config p).1.2.1 k).1.deg : ℝ) / 2 := by
  have h := C86F.current_half_mass hD (hp.sources hs k) (hp.data.2 k)
  rw [← Equiv.sum_comp (FH.P.lkB d h₂)] at h
  exact h

theorem Visible.vertex_support (hp : Visible p) (hD : D.Good) (h₂ : 2 ≤ d)
    (hs : ∀ z ∈ marks p, z.src = 0) (k : Fin (config p).1.1) (i : HI.Link d)
    (hn : vertexJ b ε hor h₂ ((config p).1.2.1 k) i ≠ 0) :
    vP d i.fst ∈ ((config p).1.2.1 k).1.X D ∧ vP d i.snd ∈ ((config p).1.2.1 k).1.X D := by
  have h := C86F.current_support hD (hp.sources hs k) (hp.data.2 k) (FH.P.lkB d h₂ i) hn
  rw [FH.P.lkB_fs, FH.P.lkB_sn] at h
  exact h

theorem Visible.prefix (hp : Visible p) (hD : D.Good) (h₂ : 2 ≤ d)
    (hs : ∀ z ∈ marks p, z.src = 0) (g : HI.Site d → ℝ) (u : ℝ) :
    ∑ x, g x * ((extra p (vP d x) u - residual b ((config p).1.2.2 (vP d x))) +
      markPrefix (marks p) (vP d x) u) =
    ∑ i : HI.Link d, (g i.snd - g i.fst) * extraC p h₂ i u := by
  simp only [extra,failed_prefix b ε hor hD hp.data.1.1 hp.data.1.2.1.2,
    hp.markPrefix_eq, ← Finset.sum_add_distrib, extraC, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (HI.Link d)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : (config p).2 k ≤ u
  · simp only [if_pos hk, sub_add_cancel]
    exact hp.vertex_row hD h₂ hs k g
  · simp [hk]

/-- This identity is intrinsic to the piece and uses no cube. Equality
at an endpoint includes the right jump and excludes the left one. -/
theorem Visible.defect (hp : Visible p) (hD : D.Good) (h₂ : 2 ≤ d)
    (hs : ∀ z ∈ marks p, z.src = 0) (g : HI.Site d → ℝ) (s t : ℝ) :
    (∑ x, g x * (extra p (vP d x) t - extra p (vP d x) s)) -
    (∑ i : HI.Link d, (g i.snd - g i.fst) * (extraC p h₂ i t - extraC p h₂ i s)) =
    -(∑ x, g x * (markPrefix (marks p) (vP d x) t - markPrefix (marks p) (vP d x) s)) := by
  have a := hp.prefix hD h₂ hs g s
  have c := hp.prefix hD h₂ hs g t
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at a c ⊢
  linarith

theorem Visible.cell_defect (hp : Visible p) (hD : D.Good) (h₂ : 2 ≤ d)
    (hs : ∀ z ∈ marks p, z.src = 0) (k : ℕ) (g : HI.Site d → ℝ) (s t : ℝ) :
    (∑ x, g x * (cellB (extra p) k x t - cellB (extra p) k x s)) -
    (∑ i : HI.Link d, (g i.snd - g i.fst) *
      (cellC (extraC p h₂) k i t - cellC (extraC p h₂) k i s)) =
    -(∑ x, g x * (markPrefix (marks p) (vP d x) (k+t) -
      markPrefix (marks p) (vP d x) (k+s))) := by
  simpa only [cellB,cellC,sub_sub_sub_cancel_right] using hp.defect hD h₂ hs g (k+s) (k+t)

end FH.C86B
#print axioms FH.C86B.Visible.vertex_row
#print axioms FH.C86B.Visible.vertex_mass
#print axioms FH.C86B.Visible.vertex_support
#print axioms FH.C86B.Visible.prefix
#print axioms FH.C86B.Visible.defect
#print axioms FH.C86B.Visible.cell_defect
