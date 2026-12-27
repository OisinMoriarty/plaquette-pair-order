/-
Combining the seam estimates with D.9 tile moments and D.10.2, preserving the order of all constants.
-/
import FH.DT_Seam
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

open Classical
variable {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} {hm : 0 < m}
    {w u : V3_D} {o : Site} {cp C' M a C R T η : ℝ}

theorem both_small {x y : ℝ≥0∞} (h : x+y < 1) : x < 1 ∧ y < 1 :=
  ⟨lt_of_le_of_lt (le_add_of_nonneg_right (zero_le y)) h,lt_of_le_of_lt (le_add_of_nonneg_left (zero_le x)) h⟩
theorem of_miss {E : Site × ℝ → THist → Prop} {y : Site × ℝ} {h : THist} (he : miss E y h < 1) :
    E y h := by
  by_contra hn
  simp [miss,FH.ind,hn] at he

def charges (P : Params) (m : ℕ) (hm : 0 < m) (cp C' M a CH : ℝ) (u : V3_D) : Test :=
  fun y h => FH.ind (fun x => ¬ Ev10 P cp C' M a m u x) h +
    (tx P m hm CH (a^2*(m : ℝ)^3) y h + (bx P m hm (a^2*(m : ℝ)^3) y h +
    (miss (CountOK P m) y h + (miss (PlaneOK P m hm) y h +
    (miss (GapSum P a m) y h + miss (SevenOK P m hm a) y h)))))

theorem charge_event {CH : ℝ} (ha : 0 < a) (hC : 0 < CH)
    (s : SeamEst P Φ m hm w o a η) (y : Site × ℝ) (h : THist) (reg : RegT m (0,0) h) :
    miss (GoodT P cp C' M CH a m hm u) y h ≤ charges P m hm cp C' M a CH u y h := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  by_contra! e
  have bad : ¬ GoodT P cp C' M CH a m hm u y h := by
    intro g
    simp [miss,FH.ind,g] at e
  unfold miss FH.ind charges at e
  rw [if_pos bad] at e
  obtain ⟨ev,z⟩ := both_small e
  obtain ⟨tx0,z⟩ := both_small z
  obtain ⟨bx0,z⟩ := both_small z
  obtain ⟨cnt,z⟩ := both_small z
  obtain ⟨pl,z⟩ := both_small z
  obtain ⟨gp,sv⟩ := both_small z
  obtain ⟨bc,bv⟩ := bx_small (by positivity) bx0
  have gs := of_miss gp
  exact bad ⟨by by_contra hn; simp [FH.ind,hn] at ev, ⟨tx_small (by positivity) tx0,bc,bv,
    of_miss sv,of_miss cnt,of_miss pl,s.faces y h reg gs⟩,gs⟩

set_option maxHeartbeats 750000 in
theorem union_bound (hd : b₀ ∣ m) (hT : 0 < T) (ha : 0 < a) (hη : 0 < η) (hR : 0 ≤ R)
    (eqT : T = a^2*(m : ℝ)^3)
    (g : Trial P Φ m hm cp C' M a u o R C η)
    (s : SeamEst P Φ m hm ((a*M) • u) o a η)
    (n : (lastLevel P.B m + 1 : ℝ) * dx P.σ m ≤ 1)
    (hσ : 0 ≤ P.σ)
    (tr : ∀ j, rj m j / m * (R*T) + (m : ℝ)^2 * (rj m j)^P.σ ≤ (R+1) * trRate j P.σ m * T)
    (bd : ∀ r > 0, bdCost C P.σ m T R r ≤ η * dx P.σ m * quota P.σ m T r) :
    mix P Φ m ((a*M) • u) o (miss (GoodT P cp C' M (chooseCH C R η) a m hm u)) ≤
      er (9*η) * Zper P Φ m ((a*M) • u) := by
  subst T
  have ht := tx_cost hT hR hη g.ms g.moments n tr
  have hb := bx_cost hT hR hη hσ g.ms g.moments n bd
  have evm : HM (FH.ind fun x => ¬ Ev10 P cp C' M a m u x) := fun w _ ev =>
    Measurable.ite (ev10_ms m w ev P cp C' M a u).compl measurable_const measurable_const
  refine le_trans (mix_reg hd hm (charge_event ha (ch_pos hR hη) s)) ?_
  unfold charges
  rw [mix_add g.ms (JM.hist evm),mix_hist hd hm,mix_add g.ms jm_tx,mix_add g.ms jm_bx,
    mix_add g.ms jm_count,mix_add g.ms jm_plane,mix_add g.ms jm_gap]
  rw [show 9*η = η+(3*η+(η+(η+(η+(η+η))))) by ring]
  exact er_pair hη.le g.tail (by positivity) (er_pair (by positivity) ht (by positivity)
    (er_pair hη.le hb (by positivity) (er_pair hη.le s.count (by positivity)
      (er_pair hη.le s.plane (by positivity) (er_pair hη.le s.gap hη.le s.seven)))))


variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}
variable {O : Site → Prop}

theorem amp_upper {S : State} {D κ : ℝ} (hκ : 0 < κ) (H : Set10 A G14 P₀ c S D κ m a) :
    a^2 * (m : ℝ)^3 ≤ κ⁻¹ ^ 2 * (m : ℝ)^(2+20*P₀.σ) := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast H.pos
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (size_amp hκ H).1.le H.amp.2 2)
    (show 0 ≤ (m : ℝ)^3 by positivity)
  rw [mul_pow,mul_assoc,γp,H.ok.same.σ,amp_sq d0] at b
  exact b

/-- Shape and velocity estimates, with the remaining four seam estimates separated. -/
theorem d103_cond (hc : 0 < cp) (tail : TailLaw A G14 P₀ c Ψ cp C')
    (ms : Meas10 A G14 P₀ c Ψ) (d9 : D9 A G14 P₀ c O Ψ)
    (se : SeamGoal P₀ c) (hM : 0 < M)
    {N : ℕ} {v : Fin N → V3_D} (hv : ∀ k, V3_D.sq (v k) = 1) :
    D_10_3O A G14 P₀ c O Ψ cp C' M N v := by
  obtain ⟨R,hR,C,h⟩ := trials hc tail ms d9 hM
  intro ε hε
  let η := ε / 9
  have hη : 0 < η := by unfold η; positivity
  refine ⟨chooseCH C R η,fun κ hκ => ?_⟩
  obtain ⟨d₁,h₁⟩ := h N v hv η hη κ hκ
  obtain ⟨d₂,h₂⟩ := se R hR C η hη κ hκ
  by_cases hh : ∃ S D m a, Set10 A G14 P₀ c S D κ m a
  · obtain ⟨S,D,m,a,H⟩ := hh
    obtain ⟨h0,h1⟩ := sig10 H
    obtain ⟨d₃,h₃⟩ := eventually_atTop.1 ((ev_levels h0).and
      ((tr_limit h0 hκ hR.le).and (bd_limit h0 h1 hκ hη hR.le C)))
    refine ⟨max d₁ (max d₂ d₃),fun S D m a H hd k o ho => ?_⟩
    simp only [max_le_iff] at hd
    obtain ⟨m1,m2,m3⟩ := hd
    have g := h₁ _ _ _ _ H m1 k o ho
    obtain ⟨ha,lo,_⟩ := size_amp hκ H
    have hi := amp_upper hκ H
    have ss := h₂ S.P H.ok.same H.ok.exp H.ok.d1 m H.pos H.dvd m2 a ha (by rw [H.ok.same.σ]; exact lo)
      _ _ o g.ms g.moments
    obtain ⟨n,t,b⟩ := h₃ _ m3
    have d0 : (0 : ℝ) < m := by exact_mod_cast H.pos
    have ht : 0 < a^2*(m : ℝ)^3 := by positivity
    have ee : ε = 9*η := by unfold η; ring
    rw [ee]
    refine union_bound H.dvd ht ha hη hR.le rfl g ss ?_ H.ok.exp.σpos.le ?_ ?_
    · rw [H.ok.same.σ]; exact n _
    · rw [H.ok.same.σ]; exact t _ lo
    · rw [H.ok.same.σ]; exact b _ lo hi
  · exact ⟨0,fun S D m a H => False.elim (hh ⟨S,D,m,a,H⟩)⟩

end FH.DT
#print axioms FH.DT.d103_cond
#print axioms FH.DT.union_bound

