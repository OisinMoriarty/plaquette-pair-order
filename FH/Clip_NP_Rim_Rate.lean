/-
The allowance r is subtracted from the price per head and added to
the decay per flag. At r = 0 this gives the original target literally.
-/
import FH.Clip_NP_Rim_Fill
import FH.Window_Stages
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

def exponent (s : Data) (r E L : ℝ) := (s.c.Ccl - r) * E - (s.c.ccl + r) * L

def rate (r : ℝ) (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (e : ExB d J)
    (G : Finset (MkB d J)) (x : Fin n → FHG.V3) (ρ : Fin n → ℝ) : Prop :=
  fill s k hor V G (miss (s.M d J hor) s.g G x ρ) e ≤
    (∫⁻ ω, Marked.dens s k hor V ∅ ω ∂kerC s.P s.g V.1 ∅ e) *
      ef (exponent s r (countE G) (total ρ))

theorem zero : rate 0 s k hor V e G x ρ ↔ target s k hor V e G x ρ := by
  simp [rate,target,exponent,Marked.unitPrice,ef]

theorem transfer (B B' A A' : ℝ≥0∞) {p q c : ℝ}
    (h : 2 * c + q ≤ p) (a : A ≤ ef c * A') (b : B' ≤ ef c * B)
    (z : A' ≤ B' * ef q) : A ≤ B * ef p := by
  calc
    _ ≤ ef c * ((ef c * B) * ef q) :=
      a.trans (mul_le_mul_left' (z.trans (mul_le_mul_right' b _)) _)
    _ = B * ef (2 * c + q) := by rw [two_mul,ef_add,ef_add]; ac_rfl
    _ ≤ _ := mul_le_mul_left' (ef_le h) B

theorem return_cost (hv : s.Valid) (hp : s.Period k d J) (hc : Scales s)
    (prev : ∀ i < k, General.Good s i)
    (h : Input s k hor V (extC V.1 a.1.1 G₁) G x ρ)
    (H : FH.RiskH.Rim.Face V.1 D a.1 a'.1)
    (room : (D.card : ℝ) / 40 ≤ r * (countE G + total ρ))
    (p : rate r s k hor V (extC V.1 a'.1.1 G₁) G x ρ) :
    target s k hor V (extC V.1 a.1.1 G₁) G x ρ := by
  have inc := fill_le (a:=a) (a':=a') hv hp hor prev (watch hv hp hc h)
    (faces h) h.interior H G₁
  have dec := fill_le (a:=a') (a':=a) hv hp hor prev (empty_watch V)
    (faces h) (G:=∅) (fun z hz => (Finset.notMem_empty _ hz).elim) H.symm G₁
  simp only [fill,mul_one] at dec
  refine transfer _ _ _ _ (p:=s.c.Ccl * countE G - s.c.ccl * total ρ)
    (q:=exponent s r (countE G) (total ρ)) ?_ inc dec p
  unfold exponent
  linarith only [room]

theorem reserve (hc : Scales s) (h : Input s k hor V e G x ρ)
    (non : G ≠ ∅ ∨ 0 < n) (size : D.card ≤ 4) :
    (D.card : ℝ) / 40 ≤ (1/10) * (countE G + total ρ) := by
  have small : (D.card : ℝ) ≤ 4 := by exact_mod_cast size
  rcases non with hg|hn
  · have hn : countE G ≠ 0 := mt (Prim.spn_no_edges
      (b:=s.b) (ε:=s.q.ε) (P:=s.P) (hor:=hor) (κ:=s.c.κ) (g:=s.g) h.mark).mp hg
    have hG : 1 ≤ (countE G : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith only [small,hG,h.total_nn hc]
  · linarith only [small,Window.total_ge h hc hn,Nat.cast_nonneg (α:=ℝ) (countE G)]

theorem shifted (h : Input s k hor V (extC V.1 a.1.1 G₁) G x ρ)
    (H : FH.RiskH.Rim.Face V.1 D a.1 a'.1) :
    Input s k hor V (extC V.1 a'.1.1 G₁) G x ρ := by
  exact ⟨h.lo,h.hi, (admission s.P s.g (faces h) H G₁) ▸ h.adm,⟨a'.1,G₁,rfl⟩,
    h.mark,h.depth,h.scale,h.bound,h.disj,h.sep⟩

end FH.RiskH.NP.Rim
#print axioms FH.RiskH.NP.Rim.return_cost
#print axioms FH.RiskH.NP.Rim.reserve
#print axioms FH.RiskH.NP.Rim.shifted
