/- Invoke D.17 for the zero-total, infinite-price branch and D.19 in all finite-price cases, including divergence to infinite price. -/
import FH.V22_Net
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd}  {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ}
   {L : FluxSys} {s : ℕ → ℕ} {y N : ℝ}

def WallLower (c : Case) (w : Wit) (y : ℝ) :=
  ((c.P.p*w.Q.vol - y*c.T : ℝ) : EReal) ≤
    logZ (Zo c.P c.g 0 c.Φ w.ext w.Q w.wall) + (Hm c.Hact w.m : EReal)

theorem Trace.lower (h : Trace cs ws L N)
    (r : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg) (v : Regular cs)
    (hy : FixOk Y) (hk : (b₀:ℝ)/2 ≤ kmax) (hc : FH.U.Need_CapsNear rk Y)
    (p : Cost q ℓ L < er y) : ∀ᶠ n in atTop, WallLower (cs n) (ws n) y := by
  have t := h.total r
  have d : FH.U.Need_D_17 kmax cs q ∧ FH.U.Need_D_19 cs q ∧ FH.U.Need_D_20 cs :=
    r.tasks id strictMono_id
  have cn := fun n => hc _ _ _ (r.fails n)
  let Q := fun n => (ws n).Q
  let w := fun n => (ws n).wall
  let E := fun n => (ws n).ext
  rcases r.cases with a|a
  · obtain ⟨u,m,rfl⟩ := r.full_top v hy a
    have total : L.tot = 0 := by
      refine tendsto_nhds_unique t (tendsto_const_nhds.congr fun n => ?_)
      simp [m n]
    have same (n : ℕ) : {cs n with H:=⊤,Hact:=⊤} = cs n := by
      have e : {cs n with H:=(cs n).H,Hact:=(cs n).Hact} = cs n := rfl
      rwa [a n,u n] at e
    have l : FluxLim (fun n => {cs n with H:=⊤,Hact:=⊤}) Q w L := by
      simp only [same]
      exact h.lim
    have adm (n : ℕ) : Admitted (cs n).P ⊤ (Q n) (w n) := a n ▸ (r.fails n).adm.2.1
    have b := d.1 1 1 (b₀/2) Q w E L hk (fun n => by
      have f := r.fails n
      have s := (r.normal.sq.old.pri n).same
      have q' := f.cube.1
      refine ⟨⟨q'.1,q'.2.2.1,?_,?_⟩,f.cube.2,classA_of_admitted _ 1 ?_ ?_ ?_ (adm n),cn n,f.ext⟩
      · unfold Q;rw [←q'.2.1];exact q'.2.2.1
      · unfold Q;rw [q'.2.2.2];norm_num [b₀]
      · unfold Q;rw [f.cube.2];exact one_pos.trans (v.large n)
      · rw [s.2.2.2.2.2.2.1];exact hy.pos.1.le
      · rw [s.2.2.2.2.2.2.2.1];exact hy.pos.2.1.le) l h.add h.levels total _ p
    filter_upwards [b] with n t
    unfold WallLower
    simp [m n,Hm,Case.g,gOf,u n,Case.T,a n]
    exact t
  · exact d.2.1 ℓ Q w E L r.nonzero r.normal.lim (fun n =>
      ⟨a n,v.openSide n,(r.fails n).cube.1,(r.fails n).cube.2,
        ⟨(r.fails n).adm.2.1,cn n⟩,(r.fails n).ext⟩) h.lim h.add h.levels y p

#print axioms Trace.lower
end FH.V22
