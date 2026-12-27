import FH.J40_Cube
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


def Bare (P₀ : Params) (cμ cP C : ℝ) :=
  ∀ P, F4.POk P P₀.τ cμ cP → ∀ Φ, FHGR.U.PotOkM P.ε₀ Φ →
    DT.Transfer.Bare P (fun Y h => Φ Y h []) C

lemma ready [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hμ : 0 ≤ c.cμ)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (sn : ∀ᶠ n in atTop, (∃ Φ, FH.KQ.Sup (R.S n) Φ) ∧ F4.PTie (R.S n).P cP)
    (sm : ∀ᶠ n in atTop, DT.Mirror.Chron (R.S n).Φ ∧
      (R.S n).P.ε₀ ≤ DT.Inspect.tiny P₀.τ c.cμ cP C)
    (hC : 0 < C) (hf : Bare P₀ c.cμ cP C)
    (lim : Density R g Y) (cp' : (cp:ℝ) = c.cP) (z : V3_D) :
    J38.Icy R cp z k := by
  have rep := sn.mono fun _ a => a.1
  obtain ⟨Cp,hp,press⟩ := J13.pressure h0 hμ p4 rep lim
  let M := |Y z|+3
  let X := density P₀.τ C Cp (n3 z) P₀.σ M
  have x : 0 < X := DT.Free.density_pos (DT.Inspect.gross_pos P₀) hp.le (by unfold M; positivity)
  filter_upwards [J14.samples h0 h16 rep lim z] with j sample
  refine ⟨total X k cp,J39.pos x k cp,?_⟩
  filter_upwards [sample,press,J12.room R k j cp',J8.side_est R j ((2:ℝ) • z) 0 one_pos,
    sn,sm] with n s p v w e t
  intro S D Q a lam wall
  have l := s lam wall
  have le := ((FH.R8.Q.exact_origin w.1).2.1).le.trans w.2.1
  have y := w.2.2.2
  rw [smul_comm,FH.KQ.n3_smul (by norm_num : (0:ℝ) ≤ 2)] at y
  have tilt : n3 (a • z) ≤ 1/2 := by unfold a S D; linarith
  obtain ⟨Φ,sup⟩ := e.1
  have ok : F4.POk S.P P₀.τ c.cμ cP :=
    ⟨l.ok.same.τ,l.ok.eps,l.ok.mu,l.ok.nu,e.2⟩
  have b : DT.Transfer.Bare S.P S.Φ C := sup.1.symm ▸ hf S.P ok Φ sup.2
  have q := cert l p (origin D j) le tilt t.1 ok hC.le hp.le b t.2
  exact ice l v q (origin D j) l.cube.s1.symm

end FH.J40
#print axioms FH.J40.ready
