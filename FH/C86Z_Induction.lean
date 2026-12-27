/-
H.8(a). Invariance up to every checked stage, then on each single
support fibre. The law includes the entire labelled jet and finite
shift. Hypotheses on absolute convergence are displayed separately.
-/
import FH.C86Z_Cluster
import FH.C86Z_Singletons
import FH.C86Z_ProbeMass

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.W13 FH.C FH.CY

variable {M : PM} {F₀ F : Fam M 0} {T X α : Type} {U : Pot M}
  {R : ℝ} {b j : ℕ} [Fintype α] [Fintype T] [Fintype X]
  {D : Profiles F₀ T} {v : T → X → α} {w : T → ℂ}
  {W W' : InnerJ α M} {P P' : PotJ α U} {H H' : FamJ α F}

theorem family_law (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hf : FamLaw D v w H H') (hi : StepReady W P H R b j) (c₀ ε : ℝ) :
    FamLaw D v w (newFamJ W P H R b j c₀ ε) (newFamJ W' P' H' R b j c₀ ε) := by
  rintro (c | a | ⟨k,a⟩)
  · exact cluster_law hd hw hu hf hi c₀ c
  · exact hf a.1
  · have hs : (F.lab a.1).S ⊆ M.B (F.lab a.1).anchor (32 * R) := by
      have e := hi.side.sub a.1
      rwa [tS, if_pos a.2] at e
    exact choose_law (k = 0) (failed_law (hf a.1) hs b)
      (choose_law (k = 1) (true_law hd hw hu hf hi (hf a.1) hs ε)
        (dummy_law hd hw hu hf hi a.1 a.2 c₀ ε))

theorem step_law (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hf : FamLaw D v w H H') (hi : StepReady W P H R b j) (c₀ ε : ℝ) :
    StateLaw D v w (stepJ W P H R b j c₀ ε) (stepJ W' P' H' R b j c₀ ε) := by
  refine ⟨?_, family_law hd hw hu hf hi c₀ ε⟩
  rintro (a | a) ω G
  · exact hu a ω G
  · exact fixed_newPot hd hw hu hf hi a ω G

/-- All stages strictly before k. No law of the output potentials is
included in this hypothesis. -/
def PrefixReady (W : InnerJ α M) (c : Cst) (R₀ : ℝ) (H : FamJ α F₀) (k : ℕ) : Prop :=
  ∀ i < k, StepReady W (stageJ W c R₀ H i).pot (stageJ W c R₀ H i).fam
    (c.Rj R₀ i) (2 ^ i) i

variable {H₀ H₀' : FamJ α F₀} {c : Cst} {R₀ : ℝ} {k : ℕ}

theorem stage_law (hd : Boundary D) (hw : InnerLaw D v w W W')
    (hf : FamLaw D v w H₀ H₀') (hi : PrefixReady W c R₀ H₀ k) :
    StateLaw D v w (stageJ W c R₀ H₀ k) (stageJ W' c R₀ H₀' k) := by
  induction k with
  | zero =>
    refine ⟨?_, hf⟩
    intro a
    exact Empty.elim a
  | succ k ih =>
    have h := ih fun i hi' => hi i (by omega)
    rw [stageJ, stageJ]
    exact step_law hd hw h.1 h.2 (hi k (by omega)) _ _

/-- A full support fibre is a sum over refined supports, at one history
and marker read. The predicate may select an arbitrary individual fibre. -/
def fibre (P : PotJ α U) (pick : U.ι → Prop) (ω : M.Hist) (G : ML M) : Jet α :=
  sumJ fun a => if pick a then P.val a ω G else 0

def FibreReady (P : PotJ α U) (pick : U.ι → Prop) (ω : M.Hist) (G : ML M) : Prop :=
  Summ fun a => if pick a then P.val a ω G else 0

theorem PotLaw.fibre (hu : PotLaw v w P P') {pick : U.ι → Prop} {ω : M.Hist} {G : ML M}
    (hs : FibreReady P pick ω G) :
    Fixed v w (fibre P pick ω G) (fibre P' pick ω G) := by
  apply Fixed.tsum hs
  intro a
  split
  · exact hu _ _ _
  · exact Ward.zero v w 0

/-- For this single full potential the finite shift fixes every coefficient
and each density leg has site sum zero. Labels of the other slots are fixed. -/
theorem H8a_fibre (hd : Boundary D) (hw : InnerLaw D v w W W')
    (hf : FamLaw D v w H₀ H₀') (hi : PrefixReady W c R₀ H₀ k)
    {pick : (stage c R₀ F₀ k).1.ι → Prop} {ω : M.Hist} {G : ML M}
    (hs : FibreReady (stageJ W c R₀ H₀ k).pot pick ω G) :
    let A := fibre (stageJ W c R₀ H₀ k).pot pick ω G
    fibre (stageJ W' c R₀ H₀' k).pot pick ω G = A ∧
      ∀ (t : T) (S : Finset (Fin 4)) (a : Fin 4 → α) (i : Fin 4), i ∈ S →
        ∑ x, A (fun j => if j ∈ S then some (if j = i then v t x else a j) else none) = 0 := by
  have h := (stage_law hd hw hf hi).1.fibre hs
  exact ⟨h.eq, fun t => (h.leg t).subset⟩

#print axioms family_law
#print axioms step_law
#print axioms stage_law
#print axioms PotLaw.fibre
#print axioms H8a_fibre
end FH.C86Z
