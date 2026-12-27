/-
D.17″. The entire shell inequality for each admissible core family. Uses the common palette, slot count and measurability of the potential.
-/
import FH.C8_Prices
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {Pal : Palette} {P₀ : Params} {A : PriorPreds} {ok : State → ℝ → Prop} {R : Run A P₀ c}
  {j : ℕ} {hk : 5 ≤ k} {v : V3_D} {M c₁ ε ω a C₅ Cξ κ B r s D : ℝ}


theorem bounds_of (hm : 0 < M) (hω : 0 < ω) (hω1 : ω ≤ 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (hv : Real.sqrt (V3_D.sq v) ≤ M) (ha : 0 < a)
    (b : Enough P c Pal k M ω ε a Q.s)
    {f : Face → ℝ} {lam : Record} (g : Frame Pal P c Q V k lam f)
    (hf : ∀ i, |f i - a * i.dot v| ≤ ε * a) :
    Bounds P c Q V k f a ω v ε M (factor M k ω ε * a) := by
  have heq : size V k = Q.s / 2 ^ k := by rw [size,g.same]
  have hr := err_bound (by linarith [g.k0] : 0 ≤ c.k₀) (Nat.cast_nonneg P.B) b.h1 b.h5 (b.h8 _ g.dep_limit)
  refine ⟨ha,hω.le,hω1,he,hf,b.h6,hv,?_,b.h7,by rw [heq];exact hr.1,
    by rw [heq];exact hr.2,mul_le_mul_of_nonneg_right (factor_pay hm.le k ω he.le he1) ha.le⟩
  intro i
  refine (mul_le_mul_of_nonneg_left (slew ha hv he1 hf i) (by norm_num : (0:ℝ) ≤ 32)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (factor_ge M k ω he.le) ha.le

theorem goals (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette) : MeshGoals A P₀ c Pal := by
  intro M hm
  refine ⟨price₅ M,le_trans (by positivity) (price₅_full M),fun k hk => ⟨priceξ k,priceξ_nn k,?_⟩⟩
  intro ω hω hω1 ε he he1 R v hv j
  refine ⟨keep P₀ c,6,Wall.budget k,le_trans (by norm_num) (keep8 P₀ c),?_⟩
  filter_upwards [enough R j k Pal M ω he] with n b
  dsimp only
  intro Q V lam f g hq hf
  rw [← hq] at b
  have h := bounds_of hm hω hω1 he he1 hv (tempo_pos R n) b g hf
  have eq : V.s = sideR R j n := g.same.symm.trans hq
  have hc : keep (R.S n).P c ≤ keep P₀ c := by simp [keep,(R.ok n).same.B]
  rw [g.same] at b
  rw [← eq]
  exact Wall.built g h hc b.h2 (R.ok n).exp b.h4 b.h3 (price₅_ge hm.le)

theorem shell17 (fit : Pal.Fits P₀.B) (slots : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N)
    (hM : ∀ S D, ok S D → DR.MeasOk S.Φ) :
    X.Core_shell17 A P₀ c Pal ok :=
  reduce fit slots hM (goals A P₀ c Pal)
end FH.C8
#print axioms FH.C8.goals
#print axioms FH.C8.shell17
#check FH.C8.shell17
