/-
  A uniform volume allowance commutes with refinement. All other cell expenses follow the face profile.
-/
import FH.SH_JLow
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}
variable {α ε A J L : ℝ}

open FH.F8
variable {F : Tilt Graph.empty} {rk : RankRule} {w : ℝ} {ι : Type}

def Raised (rk : RankRule) (S : State) (Φ : MPot) (D Cp : ℝ) (F : Tilt Graph.empty)
    (Q : Box) (x : ℝ) : Prop :=
  Budget rk (trial S Φ D) F Q (x + Cp * aR S.P D^2 * Q.vol)

theorem Raised.mono (h : Raised rk S Φ D Cp F Q A) (e : A ≤ J) : Raised rk S Φ D Cp F Q J :=
  Budget.mono h (add_le_add_right e _)

theorem Env.cut (h : Env P₀ c S Φ D Cp rk) (ht : Test F) (f : Profile S.P F S.P.σ)
    (hc : 0 ≤ C) (hq : Large Q (mesh n))
    (hz : ∀ U, Block U (mesh n) → Raised rk S Φ D Cp F U (f.expense Cp Cp C n U)) :
    Raised rk S Φ D Cp F Q (toll S.P * (Q.vol/(mesh n:ℝ)) + f.expense Cp Cp C n Q) := by
  obtain ⟨p⟩ := panel (mesh_one n) hq
  refine (h.split ht p (x:=fun i => f.expense Cp Cp C n (p.B i) +
    Cp * aR S.P D^2 * (p.B i).vol) (fun i hi => hz _ (p.block i hi))).mono ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,p.dv.vol,← add_assoc]
  exact add_le_add_right (add_le_add_left (f.expense_sub h.nn hc n p) _) _

theorem Env.smooth (h : Env P₀ c S Φ D Cp rk) (f : Profile S.P F S.P.σ)
    (hc : 0 ≤ C) (hw : (mesh n:ℝ) ≤ D) (hu : Block Q (mesh n))
    (he : ∃ b, n3 b ≤ 1 ∧ Flat S.P F Q b ∧ n3 b^2 * Q.vol ≤ f.e Q) :
    Raised rk S Φ D Cp F Q (f.expense Cp Cp C n Q) := by
  obtain ⟨b,hb,hh,hb'⟩ := he
  refine (h.flat hh (mesh_one n) hw hu.lg hb).mono ?_
  rw [wt (zero_lt_one.trans_le (mesh_one n))]
  have hg := f.fixed (n:=n) (B:=Cp) h.nn hc hb'
  unfold dens main at hg
  rw [show FHG.n3 b = n3 b by rfl] at hg
  linarith only [hg]

def cuts (P₀ : Params) (c : DConst) (Cp : ℝ) :=
  256 * bottom P₀ c + 2 * (toll P₀ + Cp)

theorem cuts_nn (P₀ : Params) (c : DConst) (hp : 0 ≤ Cp) : 0 ≤ cuts P₀ c Cp := by
  have := bottom_nn P₀ c
  have := toll_nn P₀
  unfold cuts; positivity

theorem Env.blocks (h : Env P₀ c S Φ D Cp rk) (ht : Test F) (f : Profile S.P F S.P.σ) :
    ∀ n, (mesh n:ℝ) ≤ D → ∀ U, Block U (mesh n) → Raised rk S Φ D Cp F U
      (f.expense Cp Cp (cuts P₀ c Cp) n U) := by
  have hs := h.ok.exp.σpos.le
  have hp := h.nn
  have hc := cuts_nn P₀ c hp
  intro n
  induction n with
  | zero =>
    intro hw U hU
    rcases f.test 0 U hU with h'|h'
    · exact h.smooth f hc hw hU h'
    · refine (h.minimum ht ((mesh_one 0).trans hU.lg.2.2)).mono ?_
      have hl : 256*bottom P₀ c ≤ cuts P₀ c Cp :=
        le_add_of_nonneg_right (mul_nonneg zero_le_two (add_nonneg (toll_nn _) hp))
      refine (f.stop hp hp (bottom_nn P₀ c) hl hs h').trans (le_add_of_nonneg_right ?_)
      exact mul_nonneg (by positivity) (volume_nn _)
  | succ n ih =>
    intro hw U hU
    rcases f.test (n+1) U hU with h'|h'
    · exact h.smooth f hc hw hU h'
    have hle : (mesh n:ℝ) ≤ mesh (n+1) := by exact_mod_cast mesh_mono (Nat.le_succ n)
    have lg : Large U (mesh n) :=
      ⟨hle.trans hU.lg.1,hle.trans hU.lg.2.1,hle.trans hU.lg.2.2⟩
    refine (h.cut ht f hc lg (ih (hle.trans hw))).mono (f.advance hs hp ?_ h')
    rw [h.charge]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (bottom_nn _ _))

#print axioms Env.blocks
end FH.QG.SH.Avg
