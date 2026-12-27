/- D.17' follows from a positive-probability placement in the parent
   law. Neither a density estimate for the core law nor a concentration
   assumption on its volume current occurs in the placement premise. -/
import FH.J9_Geom
import FH.J9_Lower
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.DR FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {Ok : State → ℝ → Prop}
    {R : Run A P₀ c} {cper Cq : ℝ} {j k : ℕ} {z v : V3_D} {D δ : ℝ}


variable [FHGR.U.Item3] {C₁ C₂ : ℝ}

theorem tilt_of_place (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (pos : 0 ≤ c.cμ)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (sup : ∀ R : Run A P₀ c, (∀ n, Ok (R.S n) (R.D n)) →
      ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (p : Place A P₀ c Ok) : J8.Tilt A P₀ c Ok := by
  intro R ok g q lim cp cp' dv z v hg k hk ω hw δ hd
  obtain ⟨c₁,hc₁,j₁,hj⟩ := p R ok g q lim cp cp' dv z v hg k hk ω hw
  obtain ⟨j₀,lim0⟩ := lim.1
  have hh : 0 < δ/100 := by positivity
  obtain ⟨j₂,large⟩ := eventually_atTop.1
    ((lim.2 z).eventually (le_mem_nhds (show q z - δ/100 < q z by linarith)))
  refine ⟨c₁,hc₁,max j₀ (max j₁ j₂),fun j hj' => ?_⟩
  obtain ⟨h₀,h'⟩ := max_le_iff.1 hj'
  obtain ⟨h₁,h₂⟩ := max_le_iff.1 h'
  have r := rect16 h0 pos p4 (sup R ok) lim
  have fe := fee_pos j hd
  filter_upwards [hj j h₁, lim0 j h₀ z _ hh, side_est R j z 0 one_pos, sup R ok,
    geometry R j k hk, at_core R k hk j, expenses R fe, J9.quote r j k z fe]
      with n law low size pot geom core fee' charge
  obtain ⟨Φ,hΦ⟩ := pot
  have hb := size.2.2.2
  have real := open_real (fixed (R.ok n) h0 hΦ) hb (dIdx (R.D n) j)
  obtain ⟨lam,hl⟩ := best_ex real
  intro o
  obtain ⟨Θ,m,s,l,H⟩ := law lam hl o
  refine ⟨Θ,m,s,l,fun θ hθ => ?_⟩
  obtain ⟨V,hV,e,x,y,b,ig,hit⟩ := H θ hθ
  obtain ⟨⟨vp,vm⟩,vol,layout,u⟩ := geom V hV e ig
  refine ⟨V,hV,e,x,y,b,hit.lower_bound hΦ h16 hb hl real low.1 hd (large j h₂) layout
      vol (charge _ u) ?_ fee'.1 (fee'.2 _ vp vm)⟩
  have h := vol_low (core V hV e) (ratio_pos j) (zero_lt_one.trans_le (R.one n))
  unfold J9.fee TR
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ aR (R.S n).P (R.D n)^2 * δ by positivity)]

theorem d17_of_place (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (pos : 0 ≤ c.cμ)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (sup : ∀ R : Run A P₀ c, (∀ n, Ok (R.S n) (R.D n)) →
      ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (hc : 0 < cper) (j16 : K.J16 A P₀ c Ok cper Cq)
    (p : Place A P₀ c Ok) : X.D_17'c A P₀ c Ok :=
  d17_of_tilt h0 pos p4 sup hc j16 (tilt_of_place h0 h16 pos p4 sup p)

end FH.J9
#print axioms FH.J9.d17_of_place
