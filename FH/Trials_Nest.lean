/-
A full one-neighbour margin is required here because we must distinguish
a half-edge crossing an inner wall from a half-edge crossing its parent.
-/
import FH.Trials_Offset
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

structure Nest (B Q : Box) : Prop where
  ends : B.t0 < Q.t0 ∧ Q.t0 < Q.t1 ∧ Q.t1 < B.t1
  nbr : ∀ x ∈ Q.sites, ∀ y : Site, |y.1 - x.1| ≤ 1 → |y.2 - x.2| ≤ 1 → y ∈ B.sites

theorem Nest.axis {q x y b : ℤ} {m n : ℕ} {s t r : ℝ}
    (hxy : |y-x| ≤ 1) (hx : q ≤ x ∧ x < q + (m:ℤ))
    (ht : |(q:ℝ) + ((m:ℝ) - 1)/2 - t| ≤ s/8 + 257)
    (hs : |(m:ℝ)-s| ≤ 128) (hr : 3000 ≤ r) (hsr : s ≤ 2*r)
    (h₁ : (b:ℝ) - 1/2 ≤ t-16*r) (h₂ : t+16*r ≤ (b:ℝ) + n - 1/2) :
    b ≤ y ∧ y < b + (n:ℤ) := by
  have hl : (q:ℝ) ≤ x := by exact_mod_cast hx.1
  have hu : (x:ℝ) < q + (m:ℝ) := by exact_mod_cast hx.2
  have ly : (x:ℝ) - 1 ≤ y := by exact_mod_cast (show x-1≤y by rw [abs_le] at hxy;omega)
  have uy : (y:ℝ) ≤ x + 1 := by exact_mod_cast (show y≤x+1 by rw [abs_le] at hxy;omega)
  have h₃ := abs_le.mp ht
  have h₄ := abs_le.mp hs
  have A : (b:ℝ) ≤ y := by linarith
  have B : (y:ℝ) < b + (n:ℝ) := by linarith
  exact ⟨by exact_mod_cast A,by exact_mod_cast B⟩

theorem nested {B : Box} (hc : FHG.Q3 a (16 * r) ⊆ B.gset)
    (hr : 3000 ≤ r) (ht : Tb a r Q) : Nest B Q := by
  obtain ⟨h₁,_,h₂,_,h₃,_⟩ := hc (show (a.1-16*r,a.2.1-16*r,a.2.2-16*r) ∈
    FHG.Q3 a (16*r) by simp only [FHG.Q3,Set.mem_setOf_eq,abs_le];constructor <;>
      [constructor <;> linarith;constructor <;> constructor <;> linarith])
  obtain ⟨_,h₁',_,h₂',_,h₃'⟩ := hc (show (a.1+16*r,a.2.1+16*r,a.2.2+16*r) ∈
    FHG.Q3 a (16*r) by simp only [FHG.Q3,Set.mem_setOf_eq,abs_le];constructor <;>
      [constructor <;> linarith;constructor <;> constructor <;> linarith])
  constructor
  · change B.t0 < Q.t0 ∧ Q.t0 < Q.t0 + Q.len ∧ Q.t0 + Q.len < B.t1
    have hd := abs_le.mp ht.t
    constructor <;> [linarith [ht.s1,ht.len]; constructor <;> linarith [ht.s1,ht.len]]
  · intro x hx y hx₁ hx₂
    simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at hx ⊢
    exact ⟨Nest.axis hx₁ hx.1 ht.x1 ht.L.2 hr ht.s1.2 h₁ h₁',
      Nest.axis hx₂ hx.2 ht.x2 (by rw [← ht.L.1];exact ht.L.2) hr ht.s1.2 h₂ h₂'⟩

theorem Nest.sub {B : Box} (hn : Nest B Q) : Q.sites ⊆ B.sites :=
  fun u hu => hn.nbr u hu u (by simp) (by simp)

omit [NeZero J] in
theorem Nest.spatial (hn : Nest V.1 Q) (hp : Periodic d J z j) {u : Site}
    (hu : u ∈ V.1.sites) : inS (shift z j Q) (tp d u) ↔ u ∈ Q.sites := by
  rw [inS_iff,Translate.sites]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    rw [hp.spatial] at he
    rwa [← tp_injOn V.1 (width V).1.le (width V).2.1.le (hn.sub hx) hu he]
  · intro h
    exact ⟨u+z, Finset.mem_image.mpr ⟨u,h,rfl⟩,hp.spatial _⟩
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.nested
#print axioms FH.RiskH.Tests.Nest.spatial

