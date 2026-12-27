/- Cap contributions away from the tangential boundary coincide exactly with the endpoint signed jumps. -/
import FH.P12_Orientation
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}

def CapReach (rk : RankRule) (V : Box) (G : Graph) (D : ℝ) :=
  ∀ e, Crossing V G e → |(capOf rk V G e).t - (tail G e).time| ≤ D

theorem close_caps (h : Short u v) (hd : 4 ≤ D) (ht : |t-u.time| ≤ D)
    (hs : Stable W V u D) :
    (hit W V (st u.site t) ↔ hit W V (FH.pt u)) ∧
    (hit W V (st v.site t) ↔ hit W V (FH.pt u)) := by
  exact ⟨hs _ ⟨by simp [st,FH.pt];linarith,by simp [st,FH.pt];linarith,ht⟩,
    hs _ ⟨(short_space h).1.trans (by linarith),(short_space h).2.trans (by linarith),ht⟩⟩

theorem crosses (hw : Fits W V T) (h : Short u v) (hd : 4 ≤ D) (hs : Stable W V u D)
    (hu : live V u) (hv : live V v) (hV : Wide V) (hu' : hit W V (FH.pt u))
    (hj : jump V T.f (FH.pt u) (FH.pt v) ≠ 0) :
    (u.In V ∧ ¬v.In V ∧ faceOut V v = T.f) ∨ (¬u.In V ∧ v.In V ∧ faceOut V u = T.f) := by
  obtain ⟨nu,nv⟩ := near_both h hj
  have hv' := (hs _ (head_close h hd)).mpr hu'
  by_cases a : interior V T.f u <;> by_cases b : interior V T.f v
  · unfold interior at a b
    simp [jump,side,a,b] at hj
  · exact Or.inl ⟨hw.enter hu' hu hV nu a,fun x => b (member x _),hw.leaves hv' hv b⟩
  · exact Or.inr ⟨fun x => a (member x _),hw.enter hv' hv hV nv b,hw.leaves hu' hu a⟩
  · unfold interior at a b
    simp [jump,side,a,b] at hj

theorem cap_stable (hw : Fits W V T) (hg : GraphOk Q G) (hV : Wide V)
    (hu : live V (tail G e)) (hv : live V (head G e))
    (hd : 4 ≤ D) (hl : D+4 ≤ L) (hc : CapReach rk V G D)
    (hm : W.index V ∉ bands (base W.dir (tail G e)) L W.along W.tall) :
    cap rk V T G e = (G.edge e).ne * rough W V T (tail G e) (head G e) := by
  classical
  by_cases hj : jump V T.f (FH.pt (tail G e)) (FH.pt (head G e)) = 0
  · rw [cap_zero hw hg hj,rough]
    simp [hj]
  have h := edges_short hg e
  have hs := stable hw (jump_near h hj) hd hl hm
  have hhit (hx : Crossing V G e) := close_caps h hd (hc _ hx) hs
  rw [cap_eq hw hg,rough]
  by_cases ha : hit W V (FH.pt (tail G e))
  · rw [if_pos ha]
    rcases crosses hw h hd hs hu hv hV ha hj with ⟨a,b,hf⟩|⟨a,b,hf⟩
    · have hx : Crossing V G e := fun h => b (h.mp a)
      rw [if_pos hx,if_neg b,registered,if_pos ⟨hf,(hhit hx).1.mpr ha⟩,jump_out a b hf,mul_one]
    · have hx : Crossing V G e := fun h => a (h.mpr b)
      rw [if_pos hx,if_pos b,registered,if_pos ⟨hf,(hhit hx).2.mpr ha⟩,jump_in a b hf,mul_neg_one]
  rw [if_neg ha,mul_zero]
  split_ifs with hx
  · exact if_neg (fun h => ha ((hhit hx).2.mp h.2))
  · exact if_neg (fun h => ha ((hhit hx).1.mp h.2))
  · rfl

#print axioms cap_stable
end FH.QG.SH.MF.Tr.R12
