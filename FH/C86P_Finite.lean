/-
Finite-volume labels form a countable family, but the labels with mass
below a fixed threshold form a finite set. Consequently *all* potential
sums in each finite stage of C.stage here are finite, including the sums
within Q. A cluster of mass < N has < N members, each of mass < N.
-/
import FH.C86P_Stages

open FH.C
noncomputable section
namespace FH.C86P
open Classical

theorem First.summableAt_finite {V E ι : Type*} [Finite ι] (U : ι → First V E) :
    First.SummableAt U := by
  letI := Fintype.ofFinite ι
  exact ⟨(hasSum_fintype _).summable, fun _ _ _ _ => (hasSum_fintype _).summable, fun _ _ _ _ => (hasSum_fintype _).summable⟩

namespace Cube
variable {M : PM} {g : ℝ} {F : C.Fam M g}

theorem finite_union {α β : Type} {p : α ⊕ β → Prop}
    (hl : Finite {a : α // p (.inl a)}) (hr : Finite {b : β // p (.inr b)}) :
    Finite {c // p c} := by
  let f : {a : α // p (.inl a)} ⊕ {b : β // p (.inr b)} → {c // p c} :=
    Sum.elim (fun a => ⟨.inl a.1,a.2⟩) (fun b => ⟨.inr b.1,b.2⟩)
  apply Finite.of_surjective f
  rintro ⟨a | b,h⟩
  · exact ⟨.inl ⟨a,h⟩,rfl⟩
  · exact ⟨.inr ⟨b,h⟩,rfl⟩

structure FiniteMass (F : C.Fam M g) : Prop where
  pos : ∀ a, 0 < (F.lab a).m
  small : ∀ N, Finite {a : F.ι // (F.lab a).m < N}

namespace FiniteMass
variable (h : FiniteMass F) (U : Pot M) (R : ℝ) (W j : ℕ) (c₀ ε : ℝ)
include h

theorem elig : Finite {a : F.ι // Elig W (F.lab a)} := h.small (2 * W)

theorem particles (N : ℕ) :
    Finite {p : Particle F W // (p.asLabel U F R W c₀).m < N} := by
  haveI := h.elig W
  apply finite_union
  · exact h.small N
  · infer_instance

theorem length (c : CIx F R W) : c.1.1 ≤ (cluster U F R W c₀ c).m := by
  have hu (p : Particle F W) : 1 ≤ (p.asLabel U F R W c₀).m := by
    cases p with
    | inl a => exact h.pos a
    | inr a => exact h.pos a.1
  calc
    c.1.1 = ∑ _ : Fin c.1.1, 1 := by simp
    _ ≤ ∑ i : Fin c.1.1, ((c.1.2 i).asLabel U F R W c₀).m :=
      Finset.sum_le_sum fun i _ => hu (c.1.2 i)
    _ = _ := rfl

theorem clusters (N : ℕ) :
    Finite {c : CIx F R W // (cluster U F R W c₀ c).m < N} := by
  let X := {p : Particle F W // (p.asLabel U F R W c₀).m < N}
  haveI : Finite X := h.particles U R W c₀ N
  let Y := Σ n : Fin N, Fin n.1 → X
  let Z := {c : CIx F R W // (cluster U F R W c₀ c).m < N}
  let f : Z → Y := fun c =>
    ⟨⟨c.1.1.1, (h.length U R W c₀ c.1).trans_lt c.2⟩,
      fun i => ⟨c.1.1.2 i,
        (Finset.single_le_sum
          (f := fun i => ((c.1.1.2 i).asLabel U F R W c₀).m)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt c.2⟩⟩
  let erase : Y → (Σ n : ℕ, Fin n → Particle F W) :=
    fun c => ⟨c.1.1,fun i => (c.2 i).1⟩
  exact Finite.of_injective f fun _ _ e => Subtype.ext (Subtype.ext (congrArg erase e))

theorem step : FiniteMass (newFam U F R W j c₀ ε) := by
  constructor
  · rintro (c | a | ⟨k,a⟩)
    · exact (show 0 < c.1.1 by exact lt_of_lt_of_le (by decide : 0 < 2) c.2.1).trans_le
        (h.length U R W c₀ c)
    · exact h.pos a.1
    · have hp : 0 < (F.lab a.1).m + W := Nat.add_pos_left (h.pos a.1) W
      fin_cases k <;> exact hp
  · intro N
    haveI := h.elig W
    apply finite_union
    · exact h.clusters U R W c₀ N
    apply finite_union
    · haveI := h.small N
      exact Finite.of_injective (fun a => (⟨a.1.1,a.2⟩ : {a : F.ι // (F.lab a).m < N}))
        fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun b : {a : F.ι // (F.lab a).m < N} => b.1) e))
    · infer_instance

end FiniteMass

theorem stage_finite (h : FiniteMass F) (c : Cst) (R₀ : ℝ) (j : ℕ) :
    FiniteMass (stage c R₀ F j).2 ∧ Finite (stage c R₀ F j).1.ι := by
  induction j with
  | zero => exact ⟨h,inferInstanceAs (Finite Empty)⟩
  | succ j ih =>
    haveI := ih.2
    haveI := ih.1.elig (2^j)
    rw [stage]
    refine ⟨ih.1.step _ _ _ _ _ _,?_⟩
    exact inferInstanceAs (Finite ((stage c R₀ F j).1.ι ⊕
      {a : (stage c R₀ F j).2.ι // Elig (2^j) ((stage c R₀ F j).2.lab a)}))

#print axioms First.summableAt_finite
#print axioms finite_union
#print axioms FiniteMass.elig
#print axioms FiniteMass.particles
#print axioms FiniteMass.length
#print axioms FiniteMass.clusters
#print axioms FiniteMass.step
#print axioms stage_finite
end Cube
end FH.C86P

