/-
Q9_Pin. `NoPin` (no slope on a pin letter: the hypothesis missing in `W14.Reduce.Data`, see W16_Meet, W14_Chan) HOLDS for
the family of W17_Family used by V84K_Use. The set of a pin is one site and no bond joins a site to itself, so the
selected flow of a pin letter is zero. `zvp = zve`: the z slopes without pins are the z slopes.
-/
import FH.W17_Family
import FH.W16_Meet
import FH.PB_A16d
set_option linter.unusedVariables false
noncomputable section
namespace FH.Q9
open Classical FH.PA FH.PB FH.HI FH.P FH.C86F FH.W14.Chan FH.W17
open private pick from FH.C86F_Flow

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {d : ℕ} [NeZero d]

theorem pick_one {s : FHG.Shape} (hs : ∀ e : Bd s, bfs e ≠ bsn e) (x : s.V) (c : s.V → ℤ) : pick {x} c = 0 := by
  by_cases h : ∃ k, FH.R6.FW {x} k c
  · have q : pick {x} c = (cert_iff.mp (Nat.find_spec h)).choose := by unfold pick; rw [dif_pos h]
    have k := (cert_iff.mp (Nat.find_spec h)).choose_spec
    rw [q]
    funext e
    by_contra hn
    obtain ⟨a,b⟩ := k.inside e hn
    rw [Finset.mem_singleton] at a b
    exact hs e (a.trans b.symm)
  · unfold pick; rw [dif_neg h]

theorem route_one {s : FHG.Shape} (hs : ∀ e : Bd s, bfs e ≠ bsn e) (x : s.V) (c : s.V → ℤ) : route {x} c = 0 := by
  unfold route
  split_ifs
  · rfl
  · exact pick_one hs x c
  · rw [pick_one hs]; rfl

theorem flow_pin (h₂ : 2 ≤ d) (hs : ∀ e : Bd (FHG.tor d), bfs e ≠ bsn e) (v : (Ysy b ε hor d).V) (h : Lt.src v.1 ≠ 0) (i : Link d) :
    FH.C86F.Physical.flowJ b ε hor h₂ v i = 0 := by
  obtain ⟨l, p⟩ := v
  rcases l with a | q | e | q | q | q | q | q
  all_goals first | exact absurd rfl h | skip
  unfold FH.C86F.Physical.flowJ
  split_ifs
  · rfl
  · change half (route {q.1} _) _ = 0
    rw [route_one hs]; simp [half]

theorem zvp_eq (h₂ : 2 ≤ d) (hs : ∀ e : Bd (FHG.tor d), bfs e ≠ bsn e) : zvp (b := b) (ε := ε) (hor := hor) h₂ = zve h₂ := by
  funext v i
  unfold zvp
  split_ifs with h
  · unfold zve; rw [flow_pin h₂ hs v h]; simp
  · rfl

/-- **the family a, z, l has no slope on a pin** -/
theorem noPin3 (h₂ : 2 ≤ d) (hs : ∀ e : Bd (FHG.tor d), bfs e ≠ bsn e) : FH.W16.NoPin b ε hor d (ve3 b ε hor d h₂) := by
  rintro s v ⟨c,i⟩ h
  fin_cases c
  · exact (ve_a h₂ s v i).trans (pin_a h₂ s v i h)
  · refine (ve_z h₂ s v i).trans ?_
    unfold zve; rw [flow_pin h₂ hs v h]; simp
  · exact ve_l h₂ s v i

/-- **unconditional on the torus**: d ≥ 4, as in all users -/
theorem noPin (h4 : 4 ≤ d) (h₂ : 2 ≤ d) : FH.W16.NoPin b ε hor d (ve3 b ε hor d h₂) := noPin3 h₂ fun e => tor_ne h4 e
end FH.Q9
#print axioms FH.Q9.noPin
#print axioms FH.Q9.zvp_eq
#print axioms FH.Q9.noPin3
