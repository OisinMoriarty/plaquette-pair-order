/-
Every local energy increment agrees pointwise, including on exceptional
histories and records. The auxiliary draw is integrated inside Nint.
-/
import FH.IX_Slices
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Audit
open Classical
variable {M : PM} {g : ℝ} {L K : Label M g} {U : Pot M} {F H : Fam M g}
variable {R : ℝ} {j W : ℕ} {c₀ δ : ℝ}


theorem SameLab.num (h : SameLab L K) (U : Pot M) (y : Fld)
    {n : ℕ} (q : Tr M n) (i : Fin n) (e : M.Ext) :
    Nint U L y q i e = Nint U K y q i e := by
  obtain ⟨hl,m,hm,hp,rfl⟩ := h
  unfold Nint
  apply integral_congr_ae
  filter_upwards [extend (L:=L) hm] with θ he
  dsimp only [edit]
  rw [he]

theorem SameLab.part (h : SameLab L K) (U : Pot M) :
    ∀ (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M),
      GAi U L y q i ω G = GAi U K y q i ω G := by
  intro y n q i ω G
  simp only [GAi,h.num]

theorem SameLab.term (h : SameLab L K) (U : Pot M) (R : ℝ) :
    GA U L R = GA U K R := by
  obtain ⟨hl,m,hm,hp,rfl⟩ := h
  have he := @SameLab.part M g L (edit L m) ⟨hl,m,hm,hp,rfl⟩ U
  funext y ω G
  unfold GA
  simp_rw [he]
  rfl

theorem step (h : SameFam F H) (U : Pot M) (R : ℝ) (W j : ℕ) :
    Vpot U F R W j = Vpot U H R W j := by
  obtain ⟨m,hl,hm,hp,rfl⟩ := h
  unfold Vpot
  congr 1
  funext a ω G y
  have ha : SameLab (F.lab a.1) ((patch F m).lab a.1) :=
    ⟨hl _,_,hm _,hp _,rfl⟩
  exact congrFun (congrFun (congrFun (ha.term U R) y) ω) G

theorem residual (h : SameFam F H) (U : Pot M) (R : ℝ) (W j : ℕ) :
    resF U F R W j = resF U H R W j := by
  unfold resF
  rw [step h]
end FH.RiskH.Audit
#print axioms FH.RiskH.Audit.step
#print axioms FH.RiskH.Audit.residual
