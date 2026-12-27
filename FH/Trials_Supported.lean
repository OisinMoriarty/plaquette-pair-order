/-
A local graph has its nodes within eight units of its markers. This is a
condition on the graph construction, independent of the trial family.
Together with MSep it rules out every cap on a trial wall.
-/
import FH.Trials_Short
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}

def Supported (G : Finset (MkB d J)) (Γ : FHG.Graph) :=
  ∀ v, ∃ z ∈ G, dP d J (FHG.pt (Γ.node v)) (pos z.cell) ≤ 8

theorem supported_in (h : Supported G Γ) (hs : Separated G a r)
    (hr : 3000 ≤ r) (hc : dP d J b a ≤ 0) (ht : Tb b r Q) {i : Fin Γ.N}
    (hi : (Γ.node i).In Q) :
    dP d J (FHG.pt (Γ.node i)) b ≤ r/20 + 10 := by
  let p := FHG.pt (Γ.node i)
  obtain ⟨x,y,t⟩ := outer_node hr ht hi
  have hm : dP d J p b ≤ 2*r := max_le ((cdf_le dpos _).trans x)
    (max_le ((cdf_le dpos _).trans y) ((cdf_le dpos _).trans t))
  obtain ⟨z,hz,h₁⟩ := h i
  have h₂ := dP_tri (d:=d) (J:=J) p b a
  have h₃ := dP_tri (d:=d) (J:=J) (pos z.cell) p a
  rw [dP_symm (pos z.cell) p] at h₃
  change dP d J p _ ≤ _ at h₁
  have h₄ := hs z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩)
  have h₅ := (Finset.mem_filter.mp h₄).2
  have h₆ := dP_tri (d:=d) (J:=J) p (pos z.cell) a
  have h₇ := dP_tri (d:=d) (J:=J) p a b
  rw [dP_symm a b] at h₇
  change dP d J p _ ≤ _
  linarith

theorem supported_step (h : Supported G Γ) (hs : Separated G a r)
    (hr : 3000 ≤ r) (hc : dP d J b a ≤ 0) (ht : Tb b r Q)
    (hp : 200*r ≤ min (d:ℝ) J) {i i' : Fin Γ.N}
    (he : FHG.pt (Γ.node i) ∈ FHG.Q3 (FHG.pt (Γ.node i')) 4)
    (hi : (Γ.node i).In Q) : (Γ.node i').In Q := by
  obtain ⟨hd,hJ⟩ := le_min_iff.mp hp
  obtain ⟨hx,hy,ht'⟩ := outer_node hr ht hi
  obtain ⟨u,v,w⟩ := he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (supported_in h hs hr hc ht hi)
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  exact inner_node hr ht ⟨step_axis hr hd hx u h₁,
    step_axis hr hd hy v h₃,step_axis hr hJ ht' w h₄⟩

theorem no_cross {B : Box} (h : Supported G Γ) (hg : FHGR.U.GraphW B Γ)
    (hs : Separated G a r) (hr : 3000 ≤ r) (hc : dP d J b a ≤ 0) (ht : Tb b r Q)
    (hp : 200*r ≤ min (d:ℝ) J) (i : Fin Γ.E) : ¬ FHG.Crossing Q Γ i := by
  have he := short hg i
  exact fun hx => hx ⟨supported_step h hs hr hc ht hp he,
    supported_step h hs hr hc ht hp (swap4 he)⟩
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.no_cross

