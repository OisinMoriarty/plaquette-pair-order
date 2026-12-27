/-
A deterministic probe inequality on regular histories is sufficient. This version counts boundary cubes by their side to the power 2+σ and charges the local fields quadratically.
-/
import FH.DT_Supply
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

variable {C cμ : ℝ} {Ψ : FHG.MPot}

open FH.DR FH.T.U
variable {P₀ : Params} {c : DConst} {Az : PriorPreds} {G : State → ℕ → Prop}
variable {Ok : State → ℝ → Prop} {D C₁ C₂ Cb q e : ℝ}

def Probe (P : Params) (m : ℕ) (S : Set ℝ) (I : Finset ι) (B : ι → Box)
    (bs : ι → Fin 3 → ℝ) (β δ : ℝ) (F : THist → ℝ) : Prop :=
  ∀ h, RegT m (0,0) h → (∀ y ∈ h.2, y.1 ∉ S) →
    F h ≤ δ + (β * (h.2.filter fun y => Cr I B y.1 y.2).length +
      ∑ i ∈ I, test P m h (bs i) (B i))

def extWord (m : ℕ) (w : Word) : Prop := ∀ x ∉ bxS m (0,0), w x = .e

def trimmed (m : ℕ) (δ : ℝ) (F : THist → ℝ) (h : THist) : ℝ≥0∞ :=
  if extWord m h.1 then er (Real.exp (F h - δ)) else 0

variable {δ : ℝ} {F : THist → ℝ}
def Read (F : THist → ℝ) : Prop :=
  ∀ (w : Word) n (ev : Fin n → FreeEvent), Measurable (fun ts => F (tH w ts ev))

theorem trim_hm (r : Read F) (m : ℕ) (δ : ℝ) : HM (trimmed m δ F) := by
  intro w n ev
  unfold trimmed
  simp only [show ∀ ts, (tH w ts ev).1 = w by exact fun _ => rfl]
  by_cases h : extWord m w
  · simp only [if_pos h]
    exact ((r w n ev).sub measurable_const).exp.ennreal_ofReal
  · simp only [if_neg h]
    exact measurable_const

theorem trim_price (u : Probe P m S I B bs β δ F) :
    Priced P m S I B bs β (trimmed m δ F) := by
  intro w n ts ev ht htS mv cl
  rw [trimmed]
  split
  next h =>
    have reg : RegT m (0,0) (tH w ts ev) :=
      ⟨srt_ofFn ev ht.1,lst_forall.2 ht.2,lst_forall.2 fun i => (ht.2 i).1.ne',
        lst_forall.2 mv,by rw [timed_bT ht.1 mv]; exact cl,h⟩
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (sub_le_iff_le_add'.2 (u _ reg (lst_forall.2 htS))))
  next => exact zero_le _

theorem trim_zf (hd : b₀ ∣ m) (hm : 0 < m) {Ψ : ℕ → History → ℝ} (δ : ℝ) (F : THist → ℝ) :
    ZperF P Ψ m 0 (fun h => er (Real.exp (F h))) ≤
      er (Real.exp δ) * ZperF P Ψ m 0 (trimmed m δ F) := by
  rw [← zf_smul _ ENNReal.ofReal_ne_top]
  refine zf_reg hd hm fun h reg => ?_
  rw [trimmed,if_pos (show extWord m h.1 from reg.out),er_exp,add_sub_cancel]

theorem domain_surface (a : PieceDomain m Q) (hσ : 0 < P.σ) :
    surface Q ≤ 7 * Q.s ^ (2+P.σ) := by
  rcases a with h|⟨w,hw,h,_⟩
  · have u := h.1
    rw [Box.vol,h.2.2,mul_one] at u
    have v : Q.L1 * Q.L2 = 1 := by exact_mod_cast u
    have v₁ : Q.L1 = 1 := by
      have t : Q.L1 ≤ 1 := Nat.le_of_dvd zero_lt_one ⟨_,v.symm⟩
      have u : Q.L1 ≠ 0 := fun e => by simp [e] at v
      omega
    have v₂ : Q.L2 = 1 := by simpa only [v₁,one_mul] using v
    norm_num [surface,FH.B.bArea,h.2.1,h.2.2,v₁,v₂]
  · have a : 1 ≤ Q.s := by
      rw [h.2.1]
      exact one_le_mul_of_one_le_of_one_le (by norm_num [b₀]) (by exact_mod_cast hw)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (FH.R8.rpow_side a hσ) (by norm_num : (0:ℝ) ≤ 7))
    unfold surface FH.B.bArea
    rw [← h.1.2.1,h.1.2.2.2,h.2.2.1,← h.2.1]
    nlinarith

def weightCost (B : ι → Box) (I : Finset ι) (σ : ℝ) := ∑ i ∈ I, (B i).s ^ (2+σ)
def energy (B : ι → Box) (I : Finset ι) (bs : ι → V3_D) := ∑ i ∈ I, n3 (bs i) ^ 2 * (B i).vol

theorem cost_control (P : Params) (β C q e : ℝ)
    (a : ∀ i ∈ I, PieceDomain m (B i)) (hσ : 0 < P.σ) :
    (∑ i ∈ I, (tariff P.τ β C * surface (B i) +
      (q * n3 (bs i) ^ 2 * (B i).vol + e * (B i).s ^ (2+P.σ)))) ≤
    (7 * tariff P.τ β C + e) * weightCost B I P.σ + q * energy B I bs := by
  unfold weightCost energy
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_left (domain_surface (a i hi) hσ) (tariff_nn P β C)]

theorem probe_pressure (hd : b₀ ∣ m) (hm : 2 ≤ m) (h0 : 0 ≤ str)
    (d : Dv I B (FHG.tbox m m) S) (h : Supply z m (Φp z m) str C q e)
    (hσ : 0 < z.P.σ) (a : ∀ i ∈ I, PieceDomain m (B i)) (hb : ∀ i ∈ I, n3 (bs i) ≤ 1)
    (u : Probe z.P m S I B bs β δ F) (r : Read F) :
    ZperF z.P (tor Φp z) m 0 (fun h => er (Real.exp (F h))) ≤
    er (Real.exp (δ + (z.P.p * (m:ℝ)^3 + 104*(m:ℝ)^2 +
      ((7 * tariff z.P.τ β C + e) * weightCost B I z.P.σ + q * energy B I bs)))) := by
  obtain ⟨Ψ,hu⟩ := h.ref
  refine (trim_zf hd (by omega) δ F).trans ?_
  have w := pressure_total hd hm h0 d hu h.pf h.eps (fun i hi => domain_len (a i hi))
    (trim_price u) (trim_hm r m δ)
    (f:=fun i => q * n3 (bs i) ^ 2 * (B i).vol + e * (B i).s ^ (2+z.P.σ))
    (fun i hi => h.cubic (a i hi) (hb i hi))
  refine le_trans (mul_le_mul_left' w _) ?_
  rw [er_exp]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (add_le_add le_rfl (add_le_add le_rfl (cost_control z.P β C q e a hσ))))

end Partition
end FH.DT
#print axioms FH.DT.Partition.probe_pressure

