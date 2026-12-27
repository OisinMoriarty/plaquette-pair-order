/-
H.8(b) for the physical prefix with the integrability taken from the jets.
At each pair s ≤ t of one cell the identity is proved with the held
primitives; every potential is a deterministic function of the history, so
no exceptional set is left. The only exceptional set is that of the bare
closed word. It does not depend on times, rows, cells or stages.
-/
import FH.C86P_Freeze
import FH.C86F_Input
import FH.C86P_Model
import FH.C86Z_Finite

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P.Physical
open Classical Cube FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F
open FH.C86F.Physical (times ordSlope verSlope pick Aux input_fits start_fits)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {κ : ℝ} {E : Type} [Fintype E]
  {c : Cst} {R₀ : ℝ} {m : ℕ}

local notation "𝔽" => C86Z.Physical.init b ε P hor d J κ
local notation "ℍ" => micro d J P hor

def two (s t : ℝ) (r : Bool) : ℝ := if r then t else s

theorem two_mem {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (r : Bool) :
    0 ≤ two s t r ∧ two s t r ≤ 1 := by
  cases r
  · exact ⟨hs, hst.trans ht⟩
  · exact ⟨hs.trans hst, ht⟩

def side? (u : ℝ) : Bool := decide (¬ u < 1)

theorem two_side (s t u : ℝ) : two s t (side? u) = hold s t u := by
  by_cases h : u < 1 <;> simp [two, side?, hold, h]

variable (b ε P hor d J κ c R₀ m) in
/-- The first-order input at two times of cell k. This is the property
`FH.W13.Interface.Moments` for the readout at s and t and the actual slopes. -/
def PairMoments (h₂ : 2 ≤ d) (k : ℕ) (hk : k < J) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  ∀ s t (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1),
    PrefixMoments (C86Z.Physical.inside P hor d J (times k hk (two s t) (two_mem hs hst ht))
        (ordSlope k (two s t) ρ) 0) c R₀
      (C86Z.Physical.primaryJ b ε P hor d J κ (times k hk (two s t) (two_mem hs hst ht))
        (verSlope b ε hor h₂ k (two s t) τ) 0) m

/-- Depth lists hold for almost every trial, at the stages used. -/
def Lists (c : Cst) (R₀ : ℝ) {M : PM} (F : Fam M 0) (m : ℕ) : Prop :=
  ∀ j < m, ∀ a, Elig (2^j) ((stage c R₀ F j).2.lab a) →
    ∀ᵐ q ∂M.trLaw ((stage c R₀ F j).2.lab a).anchor (c.Rj R₀ j) (M.nT 0 (c.Rj R₀ j)),
      FH.R5.TCl ((stage c R₀ F j).2.lab a).anchor (c.Rj R₀ j) q

theorem lists_of_scalar {M : PM} {F : Fam M 0} {y : Fld} (g : ScalarPrefix F c R₀ m y) :
    Lists c R₀ F m := fun j hj a ha => ((g j hj).trials a ha).mono fun _ h => h.1

variable {h₂ : 2 ≤ d} {k : ℕ} {hk : k < J} {ρ : ℝ → Ac d → E → ℂ}
  {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

section pair
variable {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)

/-- The held marks at stage zero. -/
def heldInit (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (κ : ℝ) (h₂ : 2 ≤ d) (k : ℕ) (s t : ℝ) :
    Cube.Marks (HI.Site d) (Link d) (C86Z.Physical.init b ε P hor d J κ) :=
  fun a ω G θ z => readAt (hold s t) (init b ε P hor d J κ h₂ k a ω G θ z)

include hs hst ht in
theorem held_through (hD : D.Good) (hr : Cube.Regular c R₀ 𝔽 m) (hl : Lists c R₀ 𝔽 m)
    (hm : PrefixMoments (C86Z.Physical.inside P hor d J (times k hk (two s t) (two_mem hs hst ht))
        (ordSlope k (two s t) ρ) 0) c R₀
      (C86Z.Physical.primaryJ b ε P hor d J κ (times k hk (two s t) (two_mem hs hst ht))
        (verSlope b ε hor h₂ k (two s t) τ) 0) m) :
    Through c R₀ (held d J P hor k s t) (heldInit b ε P hor d J κ h₂ k s t) Link.fst Link.snd m := by
  intro j hj
  obtain ⟨hjF,hjU⟩ := stage_finite (finiteStart b ε P hor d J κ) c R₀ j
  have h0 : (Cube.run c R₀ (held d J P hor k s t) (heldInit b ε P hor d J κ h₂ k s t) 0).Marked
      Link.fst Link.snd (fun (z : MkB d J) (g : HI.Site d → ℝ) (u v : ℝ) =>
        markerRow (d := d) (J := J) k z g (hold s t u) (hold s t v)) := by
    intro a ω G θ z hn hi g u v _ huv _
    exact startMarked b ε P hor d J κ h₂ k hD c R₀ a ω G θ z hn hi g _ _
      (hold_mem hs hst ht u).1 (hold_mono hst huv) (hold_mem hs hst ht v).2
  have hmk := run_marked c R₀ (held d J P hor k s t) _ h0
    (J := j) (fun i hi => (hr i (hi.trans hj)).contained)
  haveI : Nonempty (HI.Site d ⊕ Link d) := ⟨.inl ((vP d).symm (0,0))⟩
  have hsm : Samples c R₀ (held d J P hor k s t) (heldInit b ε P hor d J κ h₂ k s t) m := by
    refine samples_of_moments (fun u x => pick (E := E) 0 (side? u) u x) ?_ ?_ ?_ ?_ hl hm
    · intro u x; cases x <;> rfl
    · intro u x; cases x <;> rfl
    · intro u x
      refine input_fits 0 k hk (two s t) _ ρ (side? u) u _ ?_ x
      intro Q e γ G
      rw [two_side]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · intro u x
      refine start_fits 0 k hk (two s t) _ τ h₂ hD (side? u) u _ ?_ x
      intro a γ G θ z
      rw [two_side]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  exact held_side hs hst ht hk j
    (run_agrees c R₀ _ _ (unit P hor d J) (realStart b ε P hor d J κ hD) j).1 hmk hjF (hr j hj) (hsm j hj)

end pair

variable (b ε P hor d J κ c R₀ m h₂ k) in
/-- The first response of the actual potential, no integrability required
for this definition or for its comparison to the jets. -/
def part (pk : (stage c R₀ 𝔽 m).1.ι → Prop) (γ : HB d J) (G : ML (pmC d J P hor)) :
    Kernels (HI.Site d) (Link d) :=
  (realFibre (Cube.run c R₀ (ℍ k) (init b ε P hor d J κ h₂ k) m).old pk γ G).dir

/-- Conservation of the correction for *every* history and marker read,
for any selection of supports, at all times of the cell. -/
theorem part_conserves (hD : D.Good) (hr : Cube.Regular c R₀ 𝔽 m) (hl : Lists c R₀ 𝔽 m)
    (hm : PairMoments b ε P hor d J κ c R₀ m h₂ k hk ρ τ)
    (pk : (stage c R₀ 𝔽 m).1.ι → Prop) (γ : HB d J) (G : ML (pmC d J P hor)) :
    Conserves Link.fst Link.snd (part b ε P hor d J κ c R₀ m h₂ k pk γ G) := by
  intro g s t hs hst ht
  haveI := (stage_finite (finiteStart b ε P hor d J κ) c R₀ m).2
  have hn := neutral_iff.mp (fibre_neutral (run_good c R₀ _ _ Link.fst Link.snd
    (held_through hs hst ht hD hr hl (hm s t hs hst ht))).1 pk γ G) g 0 1 le_rfl zero_le_one le_rfl
  let W := C86Z.Physical.inside P hor d J (times k hk (two s t) (two_mem hs hst ht)) (ordSlope k (two s t) ρ) 0
  let R := C86Z.Physical.primaryJ b ε P hor d J κ (times k hk (two s t) (two_mem hs hst ht))
    (verSlope b ε hor h₂ k (two s t) τ) 0
  have real : ∀ (r : Bool) x, Fits (pick (E := E) 0 r (two s t r) x)
      (C86Z.fibre (stageJ W c R₀ R m).pot pk γ G)
      (realFibre (Cube.run c R₀ (ℍ k) (init b ε P hor d J κ h₂ k) m).old pk γ G) := fun r x =>
    (stage_fits (input_fits 0 k hk (two s t) _ ρ r _ _ (fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x)
      (start_fits 0 k hk (two s t) _ τ h₂ hD r _ _ (fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x)
      c R₀ m).1.fibre pk γ G
  have fake : ∀ (r : Bool) (u : ℝ), hold s t u = two s t r → ∀ x, Fits (pick (E := E) 0 r u x)
      (C86Z.fibre (stageJ W c R₀ R m).pot pk γ G)
      (realFibre (Cube.run c R₀ (held d J P hor k s t) (heldInit b ε P hor d J κ h₂ k s t) m).old pk γ G) :=
    fun r u hu x =>
    (stage_fits (input_fits 0 k hk (two s t) _ ρ r _ _
        (fun _ _ _ _ => by rw [← hu]; exact ⟨fun _ => rfl, fun _ => rfl⟩) x)
      (start_fits 0 k hk (two s t) _ τ h₂ hD r _ _
        (fun _ _ _ _ _ => by rw [← hu]; exact ⟨fun _ => rfl, fun _ => rfl⟩) x)
      c R₀ m).1.fibre pk γ G
  have hv : ∀ (r : Bool) (u : ℝ), hold s t u = two s t r →
      (∀ x, (part b ε P hor d J κ c R₀ m h₂ k pk γ G).1 x (two s t r) =
        (realFibre (Cube.run c R₀ (held d J P hor k s t) (heldInit b ε P hor d J κ h₂ k s t) m).old pk γ G).dir.1 x u) ∧
      ∀ e, (part b ε P hor d J κ c R₀ m h₂ k pk γ G).2 e (two s t r) =
        (realFibre (Cube.run c R₀ (held d J P hor k s t) (heldInit b ε P hor d J κ h₂ k s t) m).old pk γ G).dir.2 e u := by
    intro r u hu
    constructor
    · intro x
      have h := (real r (.inl x)).leg.symm.trans (fake r u hu (.inl x)).leg
      exact Complex.ofReal_injective h
    · intro e
      have h := (real r (.inr e)).leg.symm.trans (fake r u hu (.inr e)).leg
      exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h)
  obtain ⟨hx0,he0⟩ := hv false 0 hold_zero
  obtain ⟨hx1,he1⟩ := hv true 1 hold_one
  unfold defect at hn ⊢
  simp only [← hx0, ← hx1, ← he0, ← he1] at hn
  exact hn

/-- The whole potential of H10. -/
theorem all_conserves (hD : D.Good) (hr : Cube.Regular c R₀ 𝔽 m) (hl : Lists c R₀ 𝔽 m)
    (hm : PairMoments b ε P hor d J κ c R₀ m h₂ k hk ρ τ) (γ : HB d J) (G : ML (pmC d J P hor)) :
    Conserves Link.fst Link.snd (correction (Cube.run c R₀ (ℍ k) (init b ε P hor d J κ h₂ k) m).old γ G) := by
  have h := part_conserves (hk := hk) (ρ := ρ) (τ := τ) hD hr hl hm (fun _ => True) γ G
  simpa only [part, realFibre, if_true] using h

theorem exact_interval (hD : D.Good) (hr : Cube.Regular c R₀ 𝔽 m) (hl : Lists c R₀ 𝔽 m)
    (hm : PairMoments b ε P hor d J κ c R₀ m h₂ k hk ρ τ) (γ : HB d J) (hγ : Live P J γ.1) :
    Conserves Link.fst Link.snd (total b ε P hor d J κ h₂ k c R₀ m γ) :=
  (frame_conserves h₂ γ.2 hγ k).add (all_conserves (hk := hk) (ρ := ρ) (τ := τ) hD hr hl hm γ ∅)

open FH.Q84M

theorem exact_simultaneous (hD : D.Good) (hr : Cube.Regular c R₀ 𝔽 m) (hl : Lists c R₀ 𝔽 m)
    (hm : PairMoments b ε P hor d J κ c R₀ m h₂ k hk ρ τ) {Q : HR.Path d} (read : Q.Ω → HB d J)
    (hν : Measure.QuasiMeasurePreserving read Q.ℙ (muB P J 0 ∅))
    (hc : ∀ᵐ ω ∂Q.ℙ, SameCell (total b ε P hor d J κ h₂ k c R₀ m (read ω)) (cell Q k ω)) :
    Simultaneous Q k := by
  apply simultaneous_of_conserves
  filter_upwards [hν.ae (live_mu P),hc] with ω hω he
  exact (exact_interval (hk := hk) (ρ := ρ) (τ := τ) hD hr hl hm (read ω) hω).congr he

#print axioms held_through
#print axioms part_conserves
#print axioms all_conserves
#print axioms exact_interval
#print axioms exact_simultaneous
end FH.C86P.Physical
