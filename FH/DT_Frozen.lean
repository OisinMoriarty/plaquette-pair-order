/-
Only the trace and temporal checkerboards are needed. Both use genuine two-sided spatial lattice translates.
-/
import FH.DT_Checker
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Squares
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j : ℕ} {r t x : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {Φ : ℕ → History → ℝ} {w : V3_D} {o : Site}
  {A' C C' : ℝ}

theorem jm_frozen : JM (cutX m hm (frozenL r j)) := by
  intro p w n ev
  unfold cutX frozenL
  refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun T hT => ?_)
  exact Measurable.ite (((tsites_dm (cut_QM m hm p) (P:=T) (Finset.mem_filter.1 hT).2).pair
    (cut_RM m p w ev).hi).pre {q | frozen q.1 q.2}) measurable_const measurable_const

def base (P : Params) (d A' : ℝ) (j : ℕ) :=
  d^(3*P.δ)*(rj d j/d)*A' + d^2*(rj d j)^P.σ

theorem le_base (a : Rows.Shape P m) (hA : 0 ≤ A') (j : ℕ) :
    Rows.share P m A' j ≤ base P m A' j := by
  have d0 := a.pos
  have r0 := Rows.r_pos a j
  have s := a.σ
  have t := Real.one_le_rpow a.one (show 0 ≤ 3*P.δ by unfold Params.δ; positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) t) hA) le_rfl

def mult (h C C' : ℝ) := (hfun h)⁻¹ * |C| + |C'|

theorem bt_bound (a : Rows.Shape P m) (ms : MeasT Φ m) (hA : 0 ≤ A')
    (t : mix P Φ m w o (cutX m hm (trL P (rj m j) j)) ≤ er (C*Rows.share P m A' j) * Zper P Φ m w)
    (f : mix P Φ m w o (cutX m hm (frozenL (rj m j) j)) ≤ er (C'*base P m A' j) * Zper P Φ m w) :
    mix P Φ m w o (cutX m hm (btL P (rj m j) j)) ≤
      er (mult P.h₀ C C'*base P m A' j) * Zper P Φ m w := by
  have z := Rows.share_nn a hA j
  have q := le_base a hA j
  have v := z.trans q
  have u := hp a.h
  refine (bt_mix (Rows.r_pos a j) a.h ms).trans ?_
  rw [mult,add_mul]
  refine er_pair (by positivity) (er_smul (by positivity) t ?_) (by positivity) (f.trans ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _) q z (abs_nonneg _)) (by positivity)
  · exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) v)) _
end Squares
structure TileTests (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m)
    (w : V3_D) (o : Site) (A' C : ℝ) : Prop where
  tile : ∀ j ≤ lastLevel P.B m, let r := rj m j
    let d : ℝ := m
    mix P Φ m w o (cutX m hm (trL P r j)) ≤
      er (C * (r/d * A' + d^2 * r^P.σ)) * Zper P Φ m w ∧
    mix P Φ m w o (cutX m hm (Squares.frozenL r j)) ≤
      er (C * (d^(3*P.δ) * (r/d) * A' + d^2 * r^P.σ)) * Zper P Φ m w

/-- The trace and checkerboard estimates of D.9, on the placement lattices in O. -/
def D9Tiles (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (O : Site → Prop) (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C₁ : ℝ, ∀ C₂ : ℝ, ∃ C d₀ : ℝ, ∀ (S : State) (D : ℝ), SOk P₀ c S →
    SPrior_D A c S D → Tori G14 c S D → ∀ (m : ℕ) (hm : 0 < m), b₀ ∣ m → d₀ ≤ m →
    (m : ℝ) ≤ (1 - c.cgap) * D → ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ 1 / 2 →
    ∀ A' : ℝ, C₁ * V3_D.sq w * (m : ℝ) ^ 3 + (m : ℝ) ^ (2 + S.P.σ) ≤ A' → A' ≤ C₂ * (m : ℝ) ^ 3 →
    lower (S.P.p * (m : ℝ) ^ 3 - A') (Zper S.P (Ψ S) m w) →
    ∀ o : Site, O o → TileTests S.P (Ψ S) m hm w o A' C

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}

variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}


variable {rk : RankRule} {X : Fixd} {Cp : ℝ}


set_option maxHeartbeats 750000 in
theorem d9_two_of_tiles
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (d9 : D9Tiles A G14 P₀ c O (tor Φp)) : D9Two A G14 P₀ c O (tor Φp) := by
  obtain ⟨C₁,d9⟩ := d9
  obtain ⟨R,hR⟩ := Rows.shape_uniform P₀ c
  obtain ⟨Cpx,m₀,p⟩ := pf
  refine ⟨max 0 C₁,fun C₂ => ?_⟩
  obtain ⟨C,d₀,h⟩ := d9 C₂
  refine ⟨max C (Squares.mult P₀.h₀ C C),max d₀ (max R m₀:ℕ),?_⟩
  intro S D hs pr t m hm hd hb hl w hw A' a1 a2 low o ok
  obtain ⟨hb,hb'⟩ := max_le_iff.1 hb
  have k : max R m₀ ≤ m := by exact_mod_cast hb'
  obtain ⟨hR',h₀⟩ := max_le_iff.1 k
  have v : 0 ≤ V3_D.sq w := by unfold V3_D.sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a : 0 ≤ A' := le_trans (le_add_of_nonneg_of_le (by positivity) (by positivity)) a1
  have v' : C₁ ≤ max 0 C₁ := le_max_right _ _
  have q := h S D hs pr t m hm hd hb hl w hw A' (le_trans (by gcongr) a1) a2 low o ok
  have ms : MeasT (tor Φp S) m := tor_meas (p S D hs.toStateOk (ho S D hs t) m h₀ hd hl).1.toPotOkM
  have sr := hR m hR' S hs.toStateOk
  refine ⟨fun j hj => ?_⟩
  obtain ⟨t,b⟩ := q.tile j hj
  have f := Squares.bt_bound (C:=C) (C':=C) sr ms a t b
  rw [hs.same.h₀] at f
  have u := Rows.share_nn sr a j
  have b0 := u.trans (Squares.le_base sr a j)
  exact ⟨t.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) u)) _),
    f.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right _ _) b0)) _)⟩

theorem d9_tiles (hk : 0 < P₀.K)
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (d9 : D9Tiles A G14 P₀ c O (tor Φp)) : D9 A G14 P₀ c O (tor Φp) :=
  d9_two hk pf ho hμ hA hsup pu (d9_two_of_tiles pf ho d9)

end FH.DT
#print axioms FH.DT.Squares.jm_frozen
#print axioms FH.DT.d9_tiles

