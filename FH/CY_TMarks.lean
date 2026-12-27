/-
Count each unit once, extending the finite mark calculation of R6_Bal to arbitrary real costs.
-/
import FH.CY_TQin
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

open FH.AR
variable {u : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}
  {j : Fin J} {k : Fin u.1.1} {χ : Bool}

def NoSrc (G : Finset (MkB d J)) := ∀ z ∈ G, z.src = 0

def gain (Q : Box) (v : Fin 3 → ℝ) : MkB d J → ℝ
  | .un x t a a' _ => (lifted Q v x - v 2 * spanT Q J t) * ((a'.n:ℝ) - a.n)
  | _ => 0

omit [NeZero J] in
theorem gain_unit {z : MkB d J} (p : gain Q v z ≠ 0) : aV z ≠ 0 := by
  cases z with
  | ps | ed => exact absurd rfl p
  | un x t a a' s =>
    have k : ((a'.n:ℝ) - a.n) ≠ 0 := right_ne_zero_of_mul p
    simp only [aV,MkB.act,Option.elim_some,dnA,uo,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero]
    exact_mod_cast k

set_option maxHeartbeats 1900000 in
theorem count_marks (b : SBas D₀) (ε : ℝ) (P : Params) (hor : Bool) (κ g : ℝ)
    (Z : (F0B b ε P hor d J κ g).ι) (θ : (Ysy b ε hor d).Ω × Bool)
    (f : cfg b ε hor d J Z.1 θ.1) (a : NoSrc (((F0B b ε P hor d J κ g).lab Z).marks θ))
    (Q : Box) (v : Fin 3 → ℝ) :
    quiet θ.1 ∧ ∑ z ∈ ((F0B b ε P hor d J κ g).lab Z).marks θ, gain Q v z =
      ∑ i, ∑ x ∈ object θ.1 i,
        (lifted Q v x - v 2 * spanT Q J (θ.1.2 i)) * unitStep θ.1 i x := by
  obtain ⟨_,hS,hF⟩ := f
  let I : Finset (Σ _ : Fin θ.1.1.1, Sl d) := Finset.univ.sigma fun k => (Ysy b ε hor d).X (θ.1.1.2.1 k).1
  have inj : Set.InjOn (unt b ε hor (J := J) θ.1 hS) (I : Set _) := fun p _ q _ e => by
    obtain ⟨k, x⟩ := p; obtain ⟨k', x'⟩ := q
    unfold unt at e; simp only [MkB.un.injEq, Subtype.mk.injEq] at e
    have : k = k' := hS.2.injective e.2.1
    subst this; rw [show x = x' from e.1]
  -- the members that count
  have mem : ∀ z, (aV z ≠ 0 ∨ z.src ≠ 0) → (z ∈ ((F0B b ε P hor d J κ g).lab Z).marks θ ↔ z ∈ I.image (unt b ε hor (J := J) θ.1 hS)) := fun z hz => by
    show z ∈ (mkB b ε hor d J (θ.1, (orient θ).2)).filter (fun z => z.cell ∈ SZr d J Z.1) ↔ _
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨h1, -⟩
      unfold mkB at h1; dsimp only at h1
      rcases Finset.mem_union.1 h1 with h1 | h1
      · obtain ⟨k, -, h1⟩ := Finset.mem_biUnion.1 h1
        rw [dif_pos (show 0 < θ.1.2 k ∧ θ.1.2 k < J from hS.1 k)] at h1
        obtain ⟨x, hx, h1⟩ := Finset.mem_biUnion.1 h1
        refine ⟨⟨k, x⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hx⟩, ?_⟩
        rcases Finset.mem_union.1 h1 with h1 | h1
        · rcases Finset.mem_union.1 h1 with h1 | h1
          · rcases Finset.mem_union.1 h1 with h1 | h1
            · rcases Finset.mem_insert.1 h1 with h1 | h1
              · exact h1.symm
              · rw [Finset.mem_singleton] at h1; subst h1; exact absurd hz (by simp [aV, MkB.act, MkB.src])
            · obtain ⟨l, -, h1⟩ := Finset.mem_biUnion.1 h1
              rcases Finset.mem_insert.1 h1 with h1 | h1
              · subst h1; exact absurd hz (by simp [aV, MkB.act, MkB.src])
              · rw [Finset.mem_singleton] at h1; subst h1; exact absurd hz (by simp [aV, MkB.act, MkB.src])
          · split_ifs at h1
            · obtain ⟨l, -, h1⟩ := Finset.mem_image.1 h1; subst h1; exact absurd hz (by simp [aV, MkB.act, MkB.src])
            · simp at h1
        · obtain ⟨l, -, h1⟩ := Finset.mem_image.1 h1; subst h1; exact absurd hz (by simp [aV, MkB.act, MkB.src])
      · obtain ⟨c, -, h1⟩ := Finset.mem_biUnion.1 h1
        exfalso
        split_ifs at h1
        all_goals first
          | simp at h1; done
          | (rcases Finset.mem_union.1 h1 with h1 | h1
             · rcases Finset.mem_insert.1 h1 with h1 | h1
               · subst h1; exact absurd hz (by simp [aV, MkB.act, MkB.src])
               · rw [Finset.mem_singleton] at h1; subst h1; exact absurd hz (by simp [aV, MkB.act, MkB.src])
             · obtain ⟨l, -, h1⟩ := Finset.mem_biUnion.1 h1
               simp only [Finset.mem_insert, Finset.mem_singleton] at h1
               rcases h1 with h1 | h1 | h1 <;> (subst h1; exact absurd hz (by simp [aV, MkB.act, MkB.src])))
    · rintro ⟨⟨k, x⟩, hp, rfl⟩
      have hx := (Finset.mem_sigma.1 hp).2
      refine ⟨?_, ?_⟩
      · unfold mkB; dsimp only
        refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, ?_⟩)
        rw [dif_pos (show 0 < θ.1.2 k ∧ θ.1.2 k < J from hS.1 k)]
        refine Finset.mem_biUnion.2 ⟨x, hx, ?_⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
      · refine cell_SZ (hS.1 k).1 (hS.1 k).2 fun j hj => hF ?_
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl ⟨k, hx, hj⟩⟩
  have sums : ∀ f : MkB d J → ℝ, (∀ z, f z ≠ 0 → aV z ≠ 0 ∨ z.src ≠ 0) → ∑ z ∈ ((F0B b ε P hor d J κ g).lab Z).marks θ, f z = ∑ k, ∑ x ∈ (Ysy b ε hor d).X (θ.1.1.2.1 k).1, f (unt b ε hor (J := J) θ.1 hS ⟨k, x⟩) := fun f hf => by
    have e : ∑ k, ∑ x ∈ (Ysy b ε hor d).X (θ.1.1.2.1 k).1, f (unt b ε hor (J := J) θ.1 hS ⟨k, x⟩) = ∑ z ∈ I.image (unt b ε hor (J := J) θ.1 hS), f z := by
      rw [Finset.sum_image inj, Finset.sum_sigma]
    rw [e, ← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := I.image _)]
    refine Finset.sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_left fun hz => mem z (hf z hz)
  refine ⟨?_,sums _ (fun z h => .inl (gain_unit h))⟩
  intro i
  by_contra p
  obtain ⟨x,hx⟩ := (FH.PC.X_facts (D:=D₀) (s:=tor d) (θ.1.1.2.1 i).1).1
  let z := unt b ε hor (J:=J) θ.1 hS ⟨i,x⟩
  exact p (a z ((mem z (.inr p)).mpr (Finset.mem_image.mpr
    ⟨⟨i,x⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩)))

#print axioms count_marks
end FH.CY
