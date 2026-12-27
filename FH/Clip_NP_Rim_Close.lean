/-
A sufficient boundary test for the exact C12On inequality. When low = false
there is a single selected time, the high face of the temporal arc. One may
also select both faces without further hypotheses or changes to the price.
-/
import FH.Clip_NP_Rim_Rate
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Rim
open FH.RiskH.Rim
open Lens FH.RiskH.Lens FH.RiskH.General
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret s.g d J} {b : ℕ → Ret s.g d J} {Y : ℕ → Set ℝ}
  {a' : Ret s.g d J} {Q : Box} {D X : Finset (RC d J)} {G : Finset (MkB d J)}

variable {V : CbB d J} {e : ExB d J} {n : ℕ} {x : Fin n → FHG.V3} {ρ : Fin n → ℝ}
variable {W : HB d J → ℝ≥0∞}

variable {G₁ : Finset (MkB d J)} {r : ℝ}
open Marked (countE)
open Tests (Input Scales total)

def slices (low : Bool) (J : ℕ) (Q : Box) : Finset ℝ :=
  if low then {md J Q.t0,md J Q.t1} else {md J Q.t1}

theorem slice_count (low : Bool) (J : ℕ) (Q : Box) : (slices low J Q).card ≤ 2 := by
  unfold slices
  split
  · refine (Finset.card_insert_le _ _).trans ?_
    simp
  · simp

theorem away (low : Bool) (hl : Q.len < J) (hc : Clear J Q Set.univ) :
    ∀ t ∈ slices low J Q, ¬ inT Q J t := by
  have l := md_pos (J:=J) Q.t0
  have r := md_pos (J:=J) Q.t1
  have en := mdR_eq hc.2.1.ne'
  have a : ¬ inT Q J (md J Q.t0) := by
    rw [inT_iff Q hl hc.1.1 l.2]
    rcases arc (J:=J) Q hl with ⟨_,h⟩|⟨h,h'⟩
    · simp [h]
    · rw [if_pos h']
      exact not_or_intro (lt_irrefl _) (by linarith)
  have b : ¬ inT Q J (md J Q.t1) := by
    rw [inT_iff Q hl hc.2.1 r.2,← en]
    rcases arc (J:=J) Q hl with ⟨_,h⟩|⟨h,h'⟩
    · simp [h]
    · rw [if_pos h']
      exact not_or_intro (by linarith) (lt_irrefl _)
  intro t ht
  have h : t = md J Q.t0 ∨ t = md J Q.t1 := by
    unfold slices at ht
    split at ht
    · simpa using ht
    · exact .inr (Finset.mem_singleton.mp ht)
  exact h.elim (fun e => e.symm ▸ a) fun e => e.symm ▸ b

def sliced (low : Bool) (s : Data) (k d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) : Prop :=
  ∀ (V : CbB d J) (a : Ret s.g d J) (G₁ G : Finset (MkB d J))
    (n : ℕ) (x : Fin n → FHG.V3) (ρ : Fin n → ℝ),
    Input s k hor V (extC V.1 a.1.1 G₁) G x ρ →
    Quiet (slices low J V.1) a.1 → G ≠ ∅ ∨ 0 < n →
      rate (1/10) s k hor V (extC V.1 a.1.1 G₁) G x ρ

theorem sufficient (low : Bool) (hv : s.Valid) (hp : s.Period k d J) (hc : Scales s)
    (prev : ∀ i < k, General.Good s i)
    (hs : sliced low s k d J hor) :
    Part.C12On (s.M d J hor) (good s.g) (Spn (s.initial d J hor)) s.g (s.R k)
      (s.S d J hor k).1 s.c.r₀ s.c.K s.c.Ccl s.c.ccl := by
  apply direct.mpr
  intro V a G₁ G n x ρ h
  by_cases non : G ≠ ∅ ∨ 0 < n
  · let A := slices low J V.1
    let a' : Ret s.g d J := ⟨rep A a.1,fine_trim a.2 A⟩
    have H : FH.RiskH.Rim.Face V.1 (mask A a.1) a.1 a'.1 := face a.2.1 (away low (cb_len V) (faces h))
    have sz : (mask A a.1).card ≤ 4 :=
      (mask_le A a.1).trans (Nat.mul_le_mul_right _ (slice_count low J V.1))
    exact return_cost (a':=a') hv hp hc prev h H (reserve hc h non sz)
      (hs V a' G₁ G n x ρ (shifted (a':=a') h H) (quiet _ _) non)
  · push Not at non
    obtain ⟨rfl,hn⟩ := non
    have eq : n = 0 := by omega
    subst n
    exact Window.empty x ρ

end FH.RiskH.NP.Rim
#print axioms FH.RiskH.NP.Rim.sufficient
