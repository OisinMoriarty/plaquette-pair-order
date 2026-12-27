import FH.J40_Ice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J40
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J14 (Sample)
open FH.J23 (Frame)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}
open FHG (RankRule)
variable {rk : RankRule} {X₀ : Fixd} {Cp ν₀ : ℝ}
  {g : ℕ → V3_D → ℝ} {Y : V3_D → ℝ}

open FH.QG.SH.Avg (Patch)
open FH.HX.Sh (ind_t ind_f ind_meas)

variable {E : Patch} {Φ : MPot} {ι : Type} [Fintype ι]
variable {M H X σ τ cμ cP Cb Ca : ℝ}

open FH.DT.Free (ratio ratio_pos drift Certificate density)
open FH.J39 (total)


lemma origin (D : ℝ) (j : ℕ) :
    DT.Free.Origin (Qj D j).L1 (Qj D j) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,by simp [Qj,cubeBox,Box.t1]⟩

lemma parent (g : DT.Free.Origin Q.L1 Q) (q : Exact Q) : DT.Free.Parent Q.L1 Q := by
  have h : Q.sites = (FHG.tbox Q.L1 Q.L1).sites := by
    simp [Box.sites,g.x,g.y,g.h,FHG.tbox]
  exact ⟨h,g.lo,g.hi,by rw [Box.vol,g.h,q.s3,← q.s1];ring⟩

lemma cert
    (s : Sample P₀ c S Q (aR S.P D) (aR S.P D • z) lam M)
    (p : J13.Press S D Cp) (org : DT.Free.Origin Q.L1 Q) (le : Q.s ≤ D)
    (t : n3 (aR S.P D • z) ≤ 1/2)
    (ch : DT.Mirror.Chron S.Φ) (ok : F4.POk S.P P₀.τ c.cμ cP)
    (hC : 0 ≤ C) (hp : 0 ≤ Cp) (bare : DT.Transfer.Bare S.P S.Φ C)
    (sm : S.P.ε₀ ≤ DT.Inspect.tiny P₀.τ c.cμ cP C) :
    Certificate S Q (aR S.P D • z) lam Q.L1 (aR S.P D) D P₀.τ P₀.σ c.cμ cP C (n3 z) Cp M := by
  have ex := s.ok.exp
  refine ⟨ok,s.ok.same.σ,s.ok.same.σ ▸ ex.σpos,?_,ch,s.rep,bare,sm,parent org s.cube,?_,
    s.wall,s.cube.s1.le.trans le,hC,hp,s.price,p,s.low,s.mass,?_,t⟩
  · rw [← s.ok.same.σ]; linarith [ex.s1,ex.θpos,ex.θγ]
  · exact ⟨le_rfl,s.cube.s1.le.trans_eq s.cube.s2.symm,s.cube.s1.le.trans_eq s.cube.s3.symm⟩
  · rw [FH.KQ.n3_smul s.ap.le,mul_comm]

end FH.J40
#print axioms FH.J40.cert
