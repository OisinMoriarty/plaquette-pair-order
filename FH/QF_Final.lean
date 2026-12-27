/-
Theorem D.14, construction. The phase exclusion depends on the parent
record only. All constants are uniform over the admissible states.
-/
import FH.QF_Pack
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin

def Cm0 (B : ℕ) (k cP : ℝ) (J : ℕ) : ℝ :=
  max 0 (max (Cx0 B (κG k cP J) (Ku B k cP (κG k cP J) (2 ^ J)) + 12)
    (Ccnt (256 + κG k cP J + k) (Ku B k cP (κG k cP J) (2 ^ J))))

theorem κ_small {B : ℕ} {cP k : ℝ} {J : ℕ} (c0 : 0 < cP)
    (hk : 2 * cP * ((2:ℝ) ^ J + 1) + 4 * B + 4 * cP ≤ k) : κG k cP J ≤ k := by
  unfold κG
  linarith [Nat.cast_nonneg (α := ℝ) B, show 0 ≤ cP * (2:ℝ)^J by positivity]

theorem InhSharp.ports {P : Params} {C a : ℝ} {Q : Box} {lam : Record} (h : InhSharp P C a Q lam) :
    InhPorts P C a Q lam :=
  ⟨h.wf,h.half,h.net,h.par,h.fl,h.cnt,h.mob,h.plane,h.site⟩

set_option maxHeartbeats 2400000 in
theorem fill14 (P₀ : Params) (c : DConst) (Pal : Palette) (fit : Pal.Fits P₀.B) (slots : 10 ≤ Pal.N)
    : X.Core_fill14 P₀ c Pal := by
  refine ⟨40, by norm_num, ?_⟩
  intro gb Hb jmax J hJ k hk
  let C := Cm0 P₀.B k c.cP J
  let E := Eg P₀.τ (Csurf (2^J)) (Ctime (2^J))
  refine ⟨C, E, le_max_left _ _, ?_, ?_⟩
  · unfold E Eg Csurf Ctime; positivity
  intro ω hw
  obtain ⟨s₀,rs⟩ := ready Pal P₀.B (γp P₀) c.cP k gb Hb ω J hw
  refine ⟨s₀, ?_⟩
  intro S hS Q lam v ext hQ hs he hreg a hg qP hp m hm hms
  have hσ := hS.exp.σpos
  have γ : γp S.P = γp P₀ := by unfold γp; rw [hS.same.σ]
  have g : 0 < γp S.P ∧ γp S.P ≤ 1 / 2 := by
    unfold γp
    constructor <;> linarith [hS.exp.s1,hS.exp.θpos,hS.exp.θγ]
  have r : Ready Pal S.P.B (γp S.P) c.cP k gb Hb ω J Q.s := by
    rw [← hS.same.B, ← γ] at rs
    exact rs _ hs g.1 g.2
  have a0 : 0 < a := by
    have : 0 < Q.s := by linarith [r.s0]
    unfold a; positivity
  have H : Gn Pal S.P Q lam v k c.cP a qP m J :=
    ⟨QG.B8 hS.d1,hQ.1,hQ.2.1.trans (min_le_left _ _),hQ.2.2.1.trans (min_le_left _ _),
      hQ.2.2.2.trans (min_le_left _ _),hreg,hS.same.B.symm ▸ fit,hS.d1.nu,hp.1,hp.2,
      hm,hms,by omega,a0,r.s0,r.s1,r.s2,r.s3,r.s4,r.s5,r.l1⟩
  have hl := H.acts hg r.gb1 r.log16
  refine ⟨_,H.bad_volume hl r.phase,?_⟩
  intro θ hθ n w U pure exc κ hn hF hj
  obtain ⟨hI,hin⟩ := family_of hF (show jmax ≤ J by omega) hj
  obtain ⟨A,hA⟩ := mesh_field (M := 2^J) hF (by positivity)
  have hw' : ∀ i d, |w i d| ≤ Hb := fun i d => (comp_le _ _).trans (hn i)
  have Bdy : b₀ ∣ S.P.B := by obtain ⟨b,hb⟩ := hS.d1.Bdy; exact ⟨2^b,hb⟩
  obtain ⟨F,Fp,f⟩ := fill1 (Cm := C) H hθ.1 hθ.2 r.gap r.a1 r.a2 hw (Hb0 hF) r.Hb1 r.l2 Bdy
    (by unfold C Cm0; rw [hS.same.B]; exact le_trans (le_max_left _ _) (le_max_right _ _))
    (by unfold C Cm0; rw [hS.same.B]; exact le_trans (le_max_right _ _) (le_max_right _ _))
    hI hin hw' hA
  obtain ⟨N,Sl,V,rV,ne,vol,side,pu,ex,lo⟩ :=
    pack (c := c) H hS.pot hS.meas hS.supp he slots (κ_small H.basic.2.1 hk) hl r.tm hθ.1 hI hin f
  rw [hS.same.τ] at lo
  exact ⟨N,Sl,V,rV,ne,vol,side,pu,fun q hq =>
    ⟨(ex q hq).1,fun t ht => ((ex q hq).2 t ht).ports⟩,lo⟩

end FH.QF
#print axioms FH.QF.fill14
