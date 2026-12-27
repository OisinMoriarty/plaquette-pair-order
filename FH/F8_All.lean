/-
The two unmarked F.4 inputs to the main proof. F4b uses the lattice
only to infer that the parent scale is at least one. The slope constant
of F4uC is C_bare + |C₁| + 1 and precedes the exponent choices.
-/
import FH.F8_Box
import FH.Y_GCite
import FH.U_Dens
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FHGR.U (Item3)
open FHGR.U.W (PartBC)
open FH.P
variable [Item3] {rk : FHG.RankRule} {M : FHG.Model}

theorem f4b_of (setup : Setup rk M) : FHGR.U.Y.F4b rk M := by
  obtain ⟨Cb,hb,U⟩ := uniform_of_setup setup
  refine ⟨Cb+1,by linarith,fun F hF hτ s₀ => ?_⟩
  obtain ⟨t,C,hC,d,A⟩ := U F hF hτ s₀
  refine ⟨t,C,hC,fun q _ μ m D w Q lam e H Ha b hi hs pri pot _ hw lat lg up hh p9 p10 wl => ?_⟩
  have q1 : 1 ≤ (Q.L1:ℝ) := hw.trans lg.1
  have dl : b₀ ≤ Q.L1 := Nat.le_of_dvd (by exact_mod_cast (lt_of_lt_of_le one_pos q1)) lat.2.2.1
  have dl' : (256:ℝ) ≤ Q.L1 := by unfold b₀ at dl;exact_mod_cast dl
  have hD : 1 ≤ D := by linarith [up.1]
  have a := hF.x.pos.2.2.2.1
  have c := hF.x.pos.2.2.2.2.1
  exact A q D μ m pri hD hi hs (Or.inr pot) w H Ha b Q lam e hw (lg.1.trans up.1) lg wl.1 wl.2
    ⟨hh,p9⟩ (tilt_unit hF.ok hw p10) ((Cb+1)*(1+F.X.C₁)) (C*(1+F.X.C₂))
    (by nlinarith) (by nlinarith)

theorem f4u_of (setup : Setup rk M) : FHGR.U.F4uC rk M := by
  obtain ⟨Cb,hb,U⟩ := uniform_of_setup setup
  intro C1
  refine ⟨Cb+|C1|+1,by positivity,fun F hF hτ h1 s₀ => ?_⟩
  obtain ⟨t,C,hC,d,A⟩ := U F hF hτ s₀
  refine ⟨t,C,hC,d,fun q μ m R w z b Q lam hd pri hi hs tilt hz hpin hw l1 l2 l3 u1 _ _ wall => ?_⟩
  have wr := l1.trans u1
  have r1 := hw.trans wr
  obtain ⟨H,price,eq⟩ := price_pins hF.ok hz hpin r1
  rw [←eq]
  exact A q R μ m pri r1 hi hs (Or.inl hd) w H H b Q lam .open_ hw (by linarith) ⟨l1,l2,l3⟩
    wall trivial (price.down hF.ok (by linarith) wr) tilt (Cb+|C1|+1) C (by linarith [le_abs_self C1]) le_rfl

variable {D : FH.HI.Local} {pref : FHG.Fix3 → FHG.Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → FHG.MPot}
  {rk₀ : FH.B.RankRule}
theorem f4b (hD : D.Good) (bc : PartBC rk₀ (modelP D pref)) :
    FHGR.U.Y.F4b (FH.T.pull (FH.W.rkF rk₀)) (modelP D pref) :=
  f4b_of (setup_model hD bc)
theorem f4u (hD : D.Good) (bc : PartBC rk₀ (modelP D pref)) :
    FHGR.U.F4uC (FH.T.pull (FH.W.rkF rk₀)) (modelP D pref) :=
  f4u_of (setup_model hD bc)

end FH.F8
#print axioms FH.F8.f4b
#print axioms FH.F8.f4u
