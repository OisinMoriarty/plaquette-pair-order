/-
FH.BR_Stmt: corrected statements of Part B. Differences from FH.B_Stmt, all forced by a counterexample or by the text:
* `PotOkR` (no term with empty support) for `PotOkB`: `not_B_8`, `not_B_16`;
* `RankLoc` (ranks read the crossing edges of the cube only, l. 527 and l. 773);
* conditional exteriors only in (F) and in the clearing (`IsCond`; l. 792 "every conditional exterior");
* `NoIso`: every node, station or not, has an edge (`Clear2`, Step "no node is left", l. 838; see `isolated_marks`).
Also: a cut keeps `NoIso`, and an isolated station is a marker of B.D3/B.D5. 
-/
import FH.BR_B16
import FH.BR_Rank
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.BR
open FH FH.B FH.Fin Classical

def IsCond : ExtB → Prop | .open_ => False | .cond _ _ => True
/-- every node has an edge; the text asks it only for physical nodes -/
def NoIso (G : Graph) : Prop := ∀ v ∈ G.V, ∃ e ∈ G.E, G.tl e = v ∨ G.hd e = v

theorem empty_noIso : NoIso Graph.empty := by intro v hv; simp [Graph.empty] at hv

/-- `NoIso` leaves no node when no edge is left: the sentence "so no node is left" (l. 838) -/
theorem noNode {G : Graph} (h : NoIso G) (hE : G.E = ∅) : G.V = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, he, _⟩ := h v hv
  rw [hE] at he; simp at he

/-- a cut keeps `NoIso` -/
theorem recut_noIso {rk : RankRule} {Q : Box} {G : Graph} (h : NoIso G) :
    NoIso (recut rk Q G) := by
  intro v hv
  unfold recut at hv ⊢
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hv ⊢
  have full_no : ∀ e ∈ G.crossing Q, ¬ G.Full Q e := by
    intro e he hf
    rcases (Finset.mem_filter.1 he).2 with h1 | h1
    · exact h1.2 (by simpa [Graph.end_] using hf.1)
    · exact h1.2 (by simpa [Graph.end_] using hf.2)
  rcases hv with ⟨hv, hout⟩ | ⟨e, he, rfl⟩
  · obtain ⟨e, he, hev⟩ := h v hv
    refine ⟨e, ⟨he, fun hf => ?_⟩, ?_⟩
    · rcases hev with rfl | rfl
      · exact hout hf.1
      · exact hout hf.2
    · rcases hev with rfl | rfl
      · left; rw [if_neg]; rintro ⟨h1, h2⟩
        have h3 : (G.node (G.tl e)).In Q := by
          rcases (Finset.mem_filter.1 h1).2 with h4 | h4
          · unfold Graph.innerB at h2; rw [if_pos h4] at h2; cases h2
          · simpa [Graph.end_] using h4.1
        exact hout h3
      · right; rw [if_neg]; rintro ⟨h1, h2⟩
        have h3 : (G.node (G.hd e)).In Q := by
          unfold Graph.innerB at h2
          by_cases h4 : G.Inner Q e true
          · simpa [Graph.end_] using h4.1
          · rw [if_neg h4] at h2; cases h2
        exact hout h3
  · refine ⟨e, ⟨(Finset.mem_filter.1 he).1, full_no e he⟩, ?_⟩
    cases hb : G.innerB Q e
    · left; rw [if_pos ⟨he, rfl⟩]
    · right; rw [if_pos ⟨he, rfl⟩]

/-- one station at `(x,j)`, no edge -/
def isoG (x : Site) (j : ℤ) : Graph := { Graph.empty with V := {.orig 0}, node := fun _ => .station x j }
/-- **The isolated station is a graph of B.D3, has no full edge and no loose edge, but has a marker**: after the clearing the final kernel
is that of `isoG`, not of `∅`, and a potential may read the marker (l. 561, "presence of nodes"). -/
theorem isolated_marks (R : Node → Prop) (Q : Box) (x : Site) (j : ℤ) (h : (Node.station x j).In Q) :
    GraphOk R (isoG x j) ∧ (isoG x j).E = ∅ ∧ ¬ NoIso (isoG x j) ∧
    (isoG x j).marks (fun v => v.In Q) = {(x, (j : ℝ))} ∧ Graph.empty.marks (fun v => v.In Q) = 0 := by
  refine ⟨?_, rfl, ?_, ?_, by simp [Graph.marks, Graph.empty]⟩
  · constructor <;> simp [isoG, Graph.empty, Node.isPhys, Graph.Local, Graph.inflow, Graph.parAt, Node.dn, Node.src, Node.dpar]
  · intro hn; obtain ⟨e, he, _⟩ := hn (.orig 0) (by simp [isoG]); simp [isoG, Graph.empty] at he
  · simp [Graph.marks, isoG, Graph.empty, h, Node.pos, Node.site, Node.time]

/-! ### corrected statements -/

def AssertFR (rk : RankRule) (d : ℝ) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtB) (G : Graph) (Fl : List Flag) (e : Flag),
    IsCond ext → NoIso G →
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Wall rk Q lam G ext → Admitted P H Q lam →
    (∀ i ∈ G.full Q, Λ - s ^ (-P.δ) ≤ G.charge i) → FlagsOk P r₀ s Q Fl → ∑' ph, e.law ph = 1 →
    Deep Q e.x (d * s) → P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(s ^ (-P.δ) * TT P H s))) * Zo P (gOf Hact) b Φ ext Q lam fun _ => 1
def AssertTR (rk : RankRule) (C' Df : ℝ) (P : Params) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtB) (G : Graph), IsCond ext → NoIso G →
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Wall rk Q lam G ext → Admitted P H Q lam →
    er (Real.exp (-(C' * Df ^ (3 + 7 * P.σ)))) ≤ gPow (gOf Hact) (netCount Q lam) * Zo P (gOf Hact) b Φ ext Q lam fun _ => 1

/-- item 1 with the invariants `NoIso` and `IsCond` -/
def Clear1R (rk : RankRule) (d : ℝ) (P : Params) (Λ r₀ : ℝ) (good : MPot → Prop) (D : ℝ) : Prop :=
  ∀ (Q : Box) (H : ℝ≥0∞) (G : Graph) (Fl : List Flag), NoIso G →
    ∃ (I : Type) (_ : MeasurableSpace I) (m : Measure I) (G' : I → Graph) (Fl' : I → List Flag), m Set.univ ≤ 1 ∧
      (∀ i, NoIso (G' i) ∧ SameCross Q G (G' i) ∧ (∀ e ∈ G.crossing Q, (G' i).outer Q e = G.outer Q e) ∧
        (∀ e ∈ (G' i).full Q, ¬ Deep Q ((G' i).loc e).pt (3 * d * D)) ∧
        (Fl' i).Sublist Fl ∧ ∀ F ∈ Fl' i, ¬ Deep Q F.x (d * D)) ∧
      ∀ (Φ : MPot) (Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtB), IsCond ext → good Φ →
        ClearHyp rk d P Λ r₀ Φ D Q H Hact b lam ext G Fl →
        Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun _ => 1) ≤
          ∫⁻ i, Zw rk P (gOf Hact) b Φ ext Q lam (G' i) H (Fl' i) (fun _ => 1) ∂m
def Clear2R (rk : RankRule) (d : ℝ) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (D : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtB) (G : Graph) (Fl : List Flag), IsCond ext → NoIso G →
    ClearHyp rk d P Λ r₀ Φ D Q H Hact b lam ext { G with charge := fun _ => Λ } (Fl.map fun F => { F with rho := 1 }) →
    G.crossing Q = ∅ → (∀ v ∈ G.V, (G.node v).In Q) → (∀ e ∈ G.E, Deep Q (G.loc e).pt (3 * d * D)) → (∀ F ∈ Fl, Deep Q F.x (d * D)) →
    ZG P (gOf Hact) b Φ ext Q lam G (fun fl => (Fl.map fun F => F.prob rk P H ⟨Q, lam, G, fl, false⟩).prod) ≤
      er (Real.exp (Λ * (G.full Q).card - (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum)) *
        ZG P (gOf Hact) b Φ ext Q lam Graph.empty fun _ => 1
/-- **Theorem B.10**, corrected -/
def B_10R (rk : RankRule) : Prop := ∀ (P₀ : Params) (d C' Cμ : ℝ), ClearPar P₀ d → RankOk P₀.B rk → RankLoc rk →
  ∃ Df₀ : ℝ, ∀ Df, Df₀ ≤ Df → ∀ Λ, Df ^ 4 ≤ Λ → ∃ r₁ : ℝ, ∀ r₀, r₁ ≤ r₀ → Df ≤ r₀ →
    ∀ P, SameFix P₀ P → Stand Cμ P → ∀ S, 3 / 2 * Df ≤ S →
      let good : MPot → Prop := fun Φ => PotOkR P.ε₀ Φ ∧
        (∀ s, 3 / 2 * Df ≤ s → s ≤ S → AssertFR rk d P Λ r₀ Φ s) ∧
        ∀ s, 3 / 2 * Df / P.K ≤ s → s ≤ 3 * Df → AssertTR rk C' Df P Φ s
      ∀ D, 3 / 2 * Df / P.K ≤ D → D ≤ S → Clear1R rk d P Λ r₀ good D ∧ ∀ Φ, good Φ → Clear2R rk d P Λ r₀ Φ D

/-- With `NoIso`, an empty edge set and no node outside `Q`, `ZG` is the kernel without graph: the last sentence of the proof of B.10. -/
theorem final_kernel (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtB) (Q : Box) (lam : Record) {G : Graph} (h : NoIso G)
    (hE : G.E = ∅) (f : FreeList → ℝ≥0∞) : ZG P g b Φ ext Q lam G f = ZG P g b Φ ext Q lam Graph.empty f := by
  have hV := noNode h hE
  have a : G.nodesIn Q = ∅ := by simp [Graph.nodesIn, hV]
  have a' : Graph.empty.nodesIn Q = ∅ := by simp [Graph.nodesIn, Graph.empty]
  have c : G.marks (fun v => v.In Q) = Graph.empty.marks (fun v => v.In Q) := by simp [Graph.marks, hV, hE, Graph.empty]
  unfold ZG
  rw [c]
  have e' : Graph.empty.E = ∅ := rfl
  simp [Graph.nSrc, Graph.edgeX, Graph.full, presG, a, a', hE, e']

#print axioms recut_noIso
#print axioms isolated_marks
#print axioms final_kernel
end FH.BR
