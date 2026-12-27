import FH.C_Defs
open FH.C MeasureTheory Classical
noncomputable section
namespace FH.B86A
variable {M : PM} {g : ℝ}
def strip (L : Label M g) : Label M g := { L with A := 0 }
def erase (F : Fam M g) : Fam M g := ⟨F.ι, fun i => strip (F.lab i)⟩

private def pack {α β : Type} [Countable α] [Countable β]
    (test : α → Prop) (f : α → Label M g) (u : β → Label M g) : Fam M g :=
  ⟨{a // test a} ⊕ β, Sum.elim (fun a => f a.1) u⟩

private def combine {n : ℕ} (S : Fin n → Finset M.Cell) (P : Fin n → Label M g) :
    Label M g :=
  { S := Finset.univ.biUnion S
    m := ∑ i, (P i).m
    Θ₀ := ∀ i, (P i).Θ₀
    π₀ := Measure.pi fun i => (P i).π₀
    marks := fun θ => Finset.univ.biUnion fun i => (P i).marks (θ i)
    nF := Σ i, (P i).nF
    x := fun a => (P a.1).x a.2
    r := fun a => (P a.1).r a.2
    f := fun ω G θ s y => ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f ω G (θ i) (fun k => s ⟨i, k⟩) y
    A := 0 }

variable (U : Pot M) (F : Fam M g) (R : ℝ) (W j : ℕ) (b e : ℝ)
private abbrev Raw := Σ n : ℕ, Fin n → Particle F W
private abbrev Rest := {a : F.ι // ¬ Elig W (F.lab a)} ⊕ (Fin 3 × {a : F.ι // Elig W (F.lab a)})
private def valid (c : Raw F W) : Prop :=
  2 ≤ c.1 ∧
  (∀ i j, Relation.ReflTransGen (fun a b => ¬ Disjoint (tS R W (c.2 a).lab) (tS R W (c.2 b).lab)) i j) ∧
  ∀ i j, i ≠ j → (c.2 i).tru = true → (c.2 j).tru = true → Disjoint (c.2 i).lab.S (c.2 j).lab.S

private def block (c : Raw F W) : Label M g :=
  combine (fun i => tS R W (c.2 i).lab)
    (fun i => strip ((c.2 i).asLabel U F R W b))

private def other (a : Rest F W) := strip ((newFam U F R W j b e).lab (.inr a))

private theorem splitFam : erase (newFam U F R W j b e) =
    pack (valid F R W) (block U F R W b) (other U F R W j b e) := by
  change Fam.mk (CIx F R W ⊕ Rest F W) _ = Fam.mk (CIx F R W ⊕ Rest F W) _
  congr 1
  funext x
  rcases x with x | x <;> rfl

set_option maxHeartbeats 1200000 in
theorem nextErase : erase (newFam U F R W j b e) =
    erase (newFam U (erase F) R W j b e) := by
  rw [splitFam, splitFam]
  have ht : (fun p : Particle F W => tS R W p.lab) =
      (fun p : Particle (erase F) W => tS R W p.lab) := by
    funext p; cases p <;> rfl
  have hs : (fun p : Particle F W => p.lab.S) =
      (fun p : Particle (erase F) W => p.lab.S) := by
    funext p; cases p <;> rfl
  have hv : valid F R W = valid (erase F) R W := by
    let test := fun (u : Particle F W → Bool) (T S : Particle F W → Finset M.Cell) (c : Raw F W) =>
      2 ≤ c.1 ∧
      (∀ i j, Relation.ReflTransGen (fun a b => ¬ Disjoint (T (c.2 a)) (T (c.2 b))) i j) ∧
      ∀ i j, i ≠ j → u (c.2 i) = true → u (c.2 j) = true → Disjoint (S (c.2 i)) (S (c.2 j))
    have hu : (fun p : Particle F W => p.tru) = (fun p : Particle (erase F) W => p.tru) := by
      funext p; cases p <;> rfl
    exact congr (congr (congrArg test hu) ht) hs
  have hb : block U F R W b = block U (erase F) R W b := by
    funext c
    apply congrArg₂ combine
    · exact funext fun i => congrFun ht (c.2 i)
    · have h : ∀ p : Particle F W, strip (p.asLabel U F R W b) =
          strip (Particle.asLabel U (erase F) R W b p) := by
        rintro (a | a) <;> rfl
      exact funext fun i => h (c.2 i)
  have ho : other U F R W j b e = other U (erase F) R W j b e := by
    funext x
    rcases x with x | ⟨k,a⟩
    · rfl
    · fin_cases k <;> rfl
  exact congrArg₂ (fun v f => pack v f (other U F R W j b e)) hv hb |>.trans
    (congrArg (pack (valid (erase F) R W) (block U (erase F) R W b)) ho)
#print axioms nextErase
theorem transport (c : Cst) (R₀ : ℝ) {F G : Fam M g} (he : erase F = erase G) (n : ℕ) :
    (stage c R₀ F n).1 = (stage c R₀ G n).1 ∧
    erase (stage c R₀ F n).2 = erase (stage c R₀ G n).2 := by
  induction n with
  | zero => exact ⟨rfl,he⟩
  | succ n ih =>
    let P := stage c R₀ F n
    let Q := stage c R₀ G n
    let R := c.Rj R₀ n
    let W := 2^n
    have hu : P.1 = Q.1 := ih.1
    have hf : erase P.2 = erase Q.2 := ih.2
    constructor
    · change P.1.add (Vpot P.1 (erase P.2) R W n) = Q.1.add (Vpot Q.1 (erase Q.2) R W n)
      rw [hu,hf]
    · change erase (newFam P.1 P.2 R W n c.c₀ (c.eps R₀ n)) =
        erase (newFam Q.1 Q.2 R W n c.c₀ (c.eps R₀ n))
      rw [nextErase P.1 P.2, nextErase Q.1 Q.2, hu, hf]
#print axioms transport
end FH.B86A
