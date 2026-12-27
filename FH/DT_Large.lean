/-
Large sides. Apply the standing P assertion to the marked representative at exactly side m.
-/
import FH.DT_Zw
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

def Prefix (S : State) (m : ℕ) (C : ℝ) (Φ : MPot) : Prop :=
  FHGR.U.PotOkM S.P.ε₀ Φ ∧
  ∃ B : ℝ, (m:ℝ)^3 * B ≤ C ∧ ∃ δ : Finset Cell → ℝ,
    (∀ X h, |Φ X h [] - S.Φ X h| ≤ δ X) ∧ Inc δ B

def Kins (P : Params) (m : ℕ) (Φ : MPot) (lam : Record) (ts : Fin n → ℝ)
    (ev : Fin n → FreeEvent) (Λ : ℝ) : ℝ≥0∞ :=
  kernel P 0 0 (FHG.PhiOnM Φ (FHG.tbox m m) .open_ []) (FHG.tbox m m) lam.wlo lam.whi
    (presG (FHG.tbox m m) lam (inserted ts ev Λ))

theorem tb_vol (hm : 0 < m) : (FHG.tbox m m).vol = (m:ℝ)^3 := by
  simp [FHG.tbox,Box.vol,hm]; ring

theorem tb_cube (hm : 0 < m) (hb : b₀ ∣ m) : (FHG.tbox m m).IsCube := by
  refine ⟨⟨dvd_zero _,dvd_zero _,hb,hb⟩,rfl,?_,?_⟩
  · simp [FHG.tbox]; positivity
  · simp [FHG.tbox,hm]

theorem n3z : n3 0 = 0 := by simp [n3]

theorem large (h : StateOk P₀ c S) (hΛ : 0 ≤ S.Lam) (hm : 0 < m) (hb : b₀ ∣ m)
    (pf : Prefix S m C Φ) (ha : MarkedP rk X Cp S m)
    (hl : Unrestr (FHG.tbox m m) lam) (ht : StrictMono ts)
    (he : ∀ i, Interior (FHG.tbox m m) (ts i) (ev i)) :
    Kins S.P m Φ lam ts ev S.Lam ≤ er (Real.exp
      (S.P.p * (m:ℝ)^3 + (|C|+|X.C₂|+|Cp|+1)*(m:ℝ)^(2+S.P.σ) + (3*S.Lam+20)*n)) := by
  obtain ⟨Ψ,p,r,hp,pg,k⟩ := ha
  obtain ⟨pf,B,b,δ,d,i⟩ := pf
  rw [r] at d
  refine (charge_graph S.P rk p lam hm hΛ pf pg d i b he).trans ?_
  have z : (0:ℝ) < m := by exact_mod_cast hm
  have y : (1:ℝ) ≤ m := by exact_mod_cast hm
  have b10 : B10 {S.P with p := p} m ⊤ 0 := by
    rw [B10,n3z]
    exact le_min (by positivity) (mul_nonneg (by positivity) (le_max_of_le_left (by positivity)))
  have q := k (FHG.tbox m m) ⊤ ⊤ 0 lam .open_ (inserted ts ev S.Lam) [] (tb_cube hm hb)
    rfl le_top ⟨le_top,le_rfl⟩ b10 hl trivial (graph_ok he ht)
    (by intro e; rw [price_edge]; exact sub_le_self _ (by positivity)) ⟨by simp,by simp,by simp,by simp,by simp⟩
  rw [show gOf ⊤ = 0 by simp [gOf],n3z,tb_vol hm] at q
  refine (mul_le_mul_of_nonneg_left (up_iff.1 q) (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have s := h.exp.σpos
  have w : (m:ℝ)^2 ≤ (m:ℝ)^(2+S.P.σ) := by
    rw [← Real.rpow_natCast (m:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le y (by push_cast; linarith)
  have o : (1:ℝ) ≤ (m:ℝ)^(2+S.P.σ) := Real.one_le_rpow y (by linarith)
  have a : p * (m:ℝ)^3 ≤ S.P.p * (m:ℝ)^3 + |Cp| * (m:ℝ)^(2+S.P.σ) := by
    have t : (p-S.P.p) * (m:ℝ)^3 ≤ |Cp| / m * (m:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hp).1]) (by positivity)
    rw [show |Cp| / m * (m:ℝ)^3 = |Cp| * (m:ℝ)^2 by field_simp] at t
    linarith [mul_le_mul_of_nonneg_left w (abs_nonneg Cp)]
  have o' : 0 ≤ (m:ℝ)^(2+S.P.σ) := by positivity
  have c1 := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) o)
  have c2 := mul_le_mul_of_nonneg_right (le_abs_self X.C₂) o'
  dsimp only [FH.U.τc]
  linarith
end Charge
end FH.DT
#print axioms FH.DT.Charge.large
