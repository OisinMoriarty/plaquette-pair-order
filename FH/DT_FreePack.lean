/-
Distinct draw anchors give a deterministic charge bounded by the frozen temporal sections of quiet leaves.
-/
import FH.DT_FreeDensity
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}
variable {a D Cp Cb M H r w0 σ : ℝ}
open Oct Mirror
variable {j : ℕ} {p : Pad} {cμ cp : ℝ}
variable {α : Type} [Fintype α] {site : α → Site} {stage : α → ℕ}
variable {group : α → Finset Site} {test : List Ev → α → Prop}

def active (test : List Ev → α → Prop) (ℓ : List Ev) :=
  Finset.univ.filter (test ℓ)

def tally (test : List Ev → α → Prop) (ℓ : List Ev) := ((active test ℓ).card : ℝ)

theorem cells (p : Pad) : (p.box.sites.card:ℝ) = p.box.s^2 := by
  have h : (p.box.sites.card:ℝ) = (p.box.L1:ℝ) * p.box.L2 := by simp [Box.sites]
  rw [h,pow_two]
  rfl

theorem assign (owner : α → Pad) (inj : Function.Injective (fun d => (site d,stage d)))
    (owns : ∀ d, owner d ∈ mesh m j ∧ site d ∈ (owner d).box.sites)
    (V : Finset α) :
    (V.card:ℝ) ≤ credit (mesh m j) Pad.box
      (fun p => (V.filter (fun d => owner d = p)).image stage) := by
  let K := fun p => (V.filter (fun d => owner d = p)).image stage
  let A := fun p : Pad => p.box.sites ×ˢ K p
  have c : V.card ≤ ((mesh m j).biUnion A).card := by
    refine Finset.card_le_card_of_injOn (fun d => (site d,stage d)) ?_ inj.injOn
    intro d hd
    exact Finset.mem_biUnion.mpr ⟨owner d,(owns d).1,Finset.mem_product.mpr
      ⟨(owns d).2, Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,rfl⟩,rfl⟩⟩⟩
  have h : V.card ≤ ∑ p ∈ mesh m j, (A p).card := c.trans Finset.card_biUnion_le
  have t := Nat.cast_le (α:=ℝ) |>.mpr h
  unfold credit
  rw [Nat.cast_sum] at t
  refine t.trans (Finset.sum_le_sum fun p _ => ?_)
  unfold A
  rw [Finset.card_product,Nat.cast_mul,cells]
theorem sub_frozen {R R' : Finset Site} (h : R ⊆ R') (f : Squares.frozen R' w) :
    Squares.frozen R w :=
  ⟨fun _ hx => f.1 _ (h hx),fun _ hx _ hy => f.2 _ (h hx) _ (h hy)⟩

def Interior (lam : Record) (site : Site) (group : Finset Site) (t : ℝ) (p : Pad) :=
  site ∈ p.box.sites ∧ p.box.sites ⊆ group ∧
  p.box.t0 ≤ t ∧ t ≤ p.box.t1 ∧ quiet lam p.box

theorem pack (inj : Function.Injective (fun d => (site d,stage d)))
    (lt : ∀ d, stage d < l)
    (owns : ∀ d, ∃ p ∈ mesh m j, Interior lam (site d) (group d) (u (stage d)) p)
    (obs : ∀ ℓ d, test ℓ d →
       Squares.frozen (group d) (wordAt lam.wlo (order lam.timed ℓ) (u (stage d)))) :
    Counted (mesh m j) Pad.box lam u l (tally test) := by
  choose G hG own using owns
  intro ℓ
  let V := active test ℓ
  let K := fun p => (V.filter (fun d => G d = p)).image stage
  refine ⟨K,assign G inj (fun d => ⟨hG d,(own d).1⟩) V,?_⟩
  intro p _
  have sel (n) (hn : n ∈ K p) : ∃ d, test ℓ d ∧ G d = p ∧ stage d = n := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hv,hp⟩ := Finset.mem_filter.mp hd
    exact ⟨d,(Finset.mem_filter.mp hv).2,hp,rfl⟩
  constructor
  · intro n hn
    obtain ⟨d,_,rfl,rfl⟩ := sel n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt d),(own d).2.2.1,(own d).2.2.2.1⟩
  constructor
  · rcases (K p).eq_empty_or_nonempty with a|⟨n,hn⟩
    · exact Or.inl a
    obtain ⟨d,_,rfl,_⟩ := sel n hn
    exact Or.inr (own d).2.2.2.2
  · intro n hn
    obtain ⟨d,h,rfl,rfl⟩ := sel n hn
    exact sub_frozen (own d).2.1 (obs ℓ d h)

end Free
end FH.DT
#print axioms FH.DT.Free.pack

