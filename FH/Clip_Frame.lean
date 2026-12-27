/-
Center an arbitrary cube in a period window by whole integer multiples
of the spatial and time periods. No input origin bound is used.
-/
import FH.Clip_Valid
import FH.CY_GReadWord
open FH.R4 FH.HX.Cu FH.HX.Sh
noncomputable section
namespace FH.RiskH.Clip
open Classical
variable {Q : Box} {lam : Record} {h : History} {l : List Timed}
  {x : Site} {t : ℝ} {a : Timed}

open FH.PA FH.PB FH.R6 FH.CY.GT
variable {d J : ℕ} [NeZero d] [NeZero J] {V : CbB d J} {w : HB d J}
  {G : Finset (MkB d J)}

def space (d : ℕ) (Q : Box) : Site :=
  ((d:ℤ)*(Q.x1 / d),(d:ℤ)*(Q.x2 / d))

def time (J : ℕ) (Q : Box) : ℤ := (J:ℤ) * ⌊Q.t0 / J⌋

def center (d : ℕ) (Q : Box) (x : Site) : Site :=
  (x.1 - (space d Q).1,x.2 - (space d Q).2)

omit [NeZero J] in
theorem proj (d : ℕ) [NeZero d] (Q : Box) (x : Site) :
    tp d (center d Q x) = tp d x := by
  refine tp_eq.mpr ⟨⟨-(Q.x1/d),?_⟩,⟨-(Q.x2/d),?_⟩⟩ <;>
    simp [center,space,sub_eq_add_neg]

omit [NeZero d] in
theorem offset (J : ℕ) [NeZero J] (Q : Box) : Q.t0 - time J Q = md J Q.t0 := by
  have hn : (J:ℝ) ≠ 0 := dpos.ne'
  unfold time md Int.fract
  push_cast
  field_simp

omit [NeZero d] in
theorem period (J : ℕ) [NeZero J] (Q : Box) (t : ℝ) : md J (t - time J Q) = md J t := by
  have hn : (J:ℝ) ≠ 0 := dpos.ne'
  unfold time md
  push_cast
  rw [sub_div,mul_div_cancel_left₀ _ hn,Int.fract_sub_intCast]

omit [NeZero J] in
theorem chart (hx : x ∈ V.1.sites) : FHG.winS d (center d V.1 x) := by
  have hL := V.2.2.2.2.2
  have hQ := V.2.1.2.1
  have h0 : 0 < (d:ℤ) := by exact_mod_cast NeZero.pos d
  have b1 := Int.emod_nonneg V.1.x1 h0.ne'
  have a1 := Int.emod_lt_of_pos V.1.x1 h0
  have b2 := Int.emod_nonneg V.1.x2 h0.ne'
  have a2 := Int.emod_lt_of_pos V.1.x2 h0
  rw [Int.emod_def] at a1 b1 a2 b2
  rw [Box.sites,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ico] at hx
  unfold FHG.winS
  simp only [center,space]
  omega

theorem axis (V : CbB d J) (t : ℝ) (ht : V.1.t0 ≤ t ∧ t ≤ V.1.t1) :
    -(J:ℝ) ≤ t - time J V.1 ∧ t - time J V.1 ≤ 2 * J := by
  have z := offset J V.1
  have r := md_pos (J:=J) V.1.t0
  have k := cb_len V
  unfold Box.t1 at ht
  constructor <;> linarith

end FH.RiskH.Clip
#print axioms FH.RiskH.Clip.chart
#print axioms FH.RiskH.Clip.axis
