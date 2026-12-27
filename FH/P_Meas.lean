/-
FH.P_Meas: **measurability in the times**, for every potential that is measurable in the times of the actions (`PotOkM.meas`): the lists of actions built from the times by sorting, filtering
and shifting are, on each piece of a countable measurable partition, a fixed list whose times are measurable functions (`Tame`). Proved: `modelP_measG`-type statement `measG_all : MeasG M`
for EVERY model `M` (the field `core.meas`), and measurability of the torus weight `weightT` at the empty graph. No axioms, no `sorry`.
-/
import FH.G_Torus
import FH.GR_15
import FH.U_GStmt
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH
section tame
variable {X : Type} [MeasurableSpace X] {T T' : Type}
/-- a list with measurable times and fixed tags -/
def evL (I : List ((X → ℝ) × T)) (x : X) : List (ℝ × T) := I.map fun i => (i.1 x, i.2)
def Tame (L : X → List (ℝ × T)) : Prop := ∃ κ : X → ℕ, Measurable κ ∧ ∀ k, ∃ I : List ((X → ℝ) × T), (∀ i ∈ I, Measurable i.1) ∧ ∀ x, κ x = k → L x = evL I x
lemma meas_nat {κ : X → ℕ} (h : ∀ k, MeasurableSet {x | κ x = k}) : Measurable κ := measurable_to_countable' h
/-- gluing measurable functions -/
lemma glue {β : Type*} [MeasurableSpace β] {κ : X → ℕ} (hκ : Measurable κ) {f : X → β} (g : ℕ → X → β) (hg : ∀ k, Measurable (g k)) (h : ∀ x, f x = g (κ x) x) : Measurable f := by
  intro S hS
  have : f ⁻¹' S = ⋃ k, {x | κ x = k} ∩ (g k) ⁻¹' S := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hx; exact ⟨κ x, rfl, by rw [← h]; exact hx⟩
    · rintro ⟨k, rfl, hx⟩; rw [h]; exact hx
  rw [this]; exact MeasurableSet.iUnion fun k => (hκ (measurableSet_singleton k)).inter (hg k hS)
lemma Tame.glue {κ : X → ℕ} (hκ : Measurable κ) {L : X → List (ℝ × T)} (Lk : ℕ → X → List (ℝ × T)) (h : ∀ k, Tame (Lk k)) (e : ∀ x, L x = Lk (κ x) x) : Tame L := by
  choose κ' m' I' h' using h
  refine ⟨fun x => Nat.pair (κ x) (κ' (κ x) x), ?_, fun k => ⟨I' k.unpair.1 k.unpair.2, (h' _ _).1, fun x hx => ?_⟩⟩
  · exact FH.P.glue hκ (fun k x => Nat.pair k (κ' k x)) (fun k => (measurable_from_nat (f := fun j => Nat.pair k j)).comp (m' k)) fun x => rfl
  · rw [e, (h' (κ x) (κ' (κ x) x)).2 x rfl, ← hx, Nat.unpair_pair]
lemma Tame.of (I : List ((X → ℝ) × T)) (h : ∀ i ∈ I, Measurable i.1) : Tame (evL I) := ⟨fun _ => 0, measurable_const, fun _ => ⟨I, h, fun _ _ => rfl⟩⟩
/-- it is enough to treat one piece -/
lemma Tame.bind {L : X → List (ℝ × T)} (h : Tame L) {F : X → List (ℝ × T) → List (ℝ × T')} (hF : ∀ I : List ((X → ℝ) × T), (∀ i ∈ I, Measurable i.1) → Tame fun x => F x (evL I x)) : Tame fun x => F x (L x) := by
  obtain ⟨κ, m, h⟩ := h
  choose I hI e using h
  exact Tame.glue m (fun k x => F x (evL (I k) x)) (fun k => hF _ (hI k)) fun x => by rw [e (κ x) x rfl]
lemma Tame.fn {L : X → List (ℝ × T)} (h : Tame L) {β : Type*} [MeasurableSpace β] {F : X → List (ℝ × T) → β} (hF : ∀ I : List ((X → ℝ) × T), (∀ i ∈ I, Measurable i.1) → Measurable fun x => F x (evL I x)) : Measurable fun x => F x (L x) := by
  obtain ⟨κ, m, h⟩ := h
  choose I hI e using h
  exact FH.P.glue m (fun k x => F x (evL (I k) x)) (fun k => hF _ (hI k)) fun x => by rw [e (κ x) x rfl]
lemma Tame.append {L L' : X → List (ℝ × T)} (h : Tame L) (h' : Tame L') : Tame fun x => L x ++ L' x :=
  Tame.bind h (F := fun x l => l ++ L' x) fun I hI => Tame.bind h' (F := fun x l => evL I x ++ l) fun I' hI' => by
    have : (fun x => evL I x ++ evL I' x) = evL (I ++ I') := by funext x; unfold evL; rw [List.map_append]
    rw [this]; exact Tame.of _ fun i hi => (List.mem_append.mp hi).elim (hI i) (hI' i)
lemma Tame.nil : Tame fun _ : X => ([] : List (ℝ × T)) := Tame.of [] fun i hi => absurd hi List.not_mem_nil
lemma Tame.flat {C : Type} (l : List C) {L : C → X → List (ℝ × T)} (h : ∀ c ∈ l, Tame (L c)) : Tame fun x => l.flatMap fun c => L c x := by
  induction l with
  | nil => exact Tame.nil
  | cons c l ih => simp only [List.flatMap_cons]; exact (h c List.mem_cons_self).append (ih fun c' hc => h c' (List.mem_cons_of_mem _ hc))
/-- a finite table of comparisons -/
lemma table {N : ℕ} {r : X → Fin N → Bool} (h : ∀ i, MeasurableSet {x | r x i = true}) : Measurable fun x => Encodable.encode (r x) := by
  have : Measurable r := measurable_pi_lambda _ fun i => measurable_to_bool (h i)
  exact (measurable_of_countable _).comp this
/-- a rearrangement that depends on finitely many comparisons -/
lemma Tame.arr {N : ℕ} {r : X → Fin N → Bool} (hr : ∀ i, MeasurableSet {x | r x i = true}) {L : X → List (ℝ × T)} (J : (Fin N → Bool) → List ((X → ℝ) × T)) (hJ : ∀ b, ∀ i ∈ J b, Measurable i.1)
    (h : ∀ x, L x = evL (J (r x)) x) : Tame L := by
  refine Tame.glue (table hr) (fun k => evL (((Encodable.decode k : Option (Fin N → Bool)).map J).getD [])) (fun k => Tame.of _ ?_) fun x => by beta_reduce; rw [Encodable.encodek]; exact h x
  cases (Encodable.decode k : Option (Fin N → Bool)) with
  | none => intro i hi; exact absurd hi List.not_mem_nil
  | some b => exact hJ b
lemma Tame.filter {L : X → List (ℝ × T)} (h : Tame L) {t : X → ℝ} (ht : Measurable t) : Tame fun x => (L x).filter fun a => decide (a.1 ≤ t x) :=
  Tame.bind h (F := fun x l => l.filter fun a => decide (a.1 ≤ t x)) fun I hI => by
    let J : (Fin I.length → Bool) → List ((X → ℝ) × T) := fun b => ((List.finRange I.length).filter b).map I.get
    refine Tame.arr (r := fun x i => decide ((I.get i).1 x ≤ t x)) (fun i => ?_) J (fun b i hi => ?_) fun x => ?_
    · simp only [decide_eq_true_eq]; exact measurableSet_le (hI _ (List.get_mem I i)) ht
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; exact hI _ (List.get_mem I j)
    · have e : I = (List.finRange I.length).map I.get := (List.finRange_map_get I).symm
      show (evL I x).filter _ = evL (J _) x
      unfold evL; conv_lhs => rw [e]
      show _ = List.map _ (((List.finRange I.length).filter _).map I.get)
      rw [List.map_map, List.map_map, List.filter_map]; rfl
lemma Tame.sort {L : X → List (ℝ × T)} (h : Tame L) : Tame fun x => (L x).mergeSort fun a b => decide (a.1 ≤ b.1) :=
  Tame.bind h (F := fun x l => l.mergeSort fun a b => decide (a.1 ≤ b.1)) fun I hI => by
    let N := I.length
    let J : (Fin (N * N) → Bool) → List ((X → ℝ) × T) := fun b => ((List.finRange N).mergeSort fun i j => b (finProdFinEquiv (i, j))).map I.get
    refine Tame.arr (r := fun x k => decide ((I.get (finProdFinEquiv.symm k).1).1 x ≤ (I.get (finProdFinEquiv.symm k).2).1 x)) (fun i => ?_) J (fun b i hi => ?_) fun x => ?_
    · simp only [decide_eq_true_eq]; exact measurableSet_le (hI _ (List.get_mem I _)) (hI _ (List.get_mem I _))
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; exact hI _ (List.get_mem I j)
    · have e : I = (List.finRange I.length).map I.get := (List.finRange_map_get I).symm
      show List.mergeSort (evL I x) (fun a b => decide (a.1 ≤ b.1)) = evL (((List.finRange I.length).mergeSort fun i j =>
        decide ((I.get (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1).1 x ≤ (I.get (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2).1 x)).map I.get) x
      unfold evL; conv_lhs => rw [e]
      rw [List.map_map, List.map_map]
      refine (List.map_mergeSort (s := fun a b : ℝ × T => decide (a.1 ≤ b.1)) fun i _ j _ => ?_).symm
      simp only [Equiv.symm_apply_apply]; rfl
/-- shift of the times and change of the tags -/
lemma Tame.map {L : X → List (ℝ × T)} (h : Tame L) (c : ℝ) (φ : T → T') : Tame fun x => (L x).map fun a => (a.1 + c, φ a.2) :=
  Tame.bind h (F := fun x l => l.map fun a => (a.1 + c, φ a.2)) fun I hI => by
    have : (fun x => (evL I x).map fun a => (a.1 + c, φ a.2)) = evL (I.map fun i => (fun x => i.1 x + c, φ i.2)) := by funext x; unfold evL; rw [List.map_map, List.map_map]; rfl
    rw [this]; refine Tame.of _ fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi; exact (hI j hj).add_const c
lemma Tame.ite {L L' : X → List (ℝ × T)} {S : X → Prop} [DecidablePred S] (hS : MeasurableSet {x | S x}) (h : Tame L) (h' : Tame L') : Tame fun x => if S x then L x else L' x := by
  refine Tame.glue (κ := fun x => if S x then 1 else 0) (Measurable.ite hS measurable_const measurable_const) (fun k => if k = 1 then L else L') (fun k => by beta_reduce; split_ifs <;> assumption) fun x => ?_
  by_cases hx : S x <;> simp [hx]
lemma Tame.comp {Y : Type} [MeasurableSpace Y] {L : X → List (ℝ × T)} (h : Tame L) {f : Y → X} (hf : Measurable f) : Tame fun y => L (f y) := by
  obtain ⟨κ, m, h⟩ := h
  refine ⟨fun y => κ (f y), m.comp hf, fun k => ?_⟩
  obtain ⟨I, hI, e⟩ := h k
  refine ⟨I.map fun i => (fun y => i.1 (f y), i.2), fun i hi => ?_, fun y hy => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi; exact (hI j hj).comp hf
  · beta_reduce; rw [e _ hy]; unfold evL; rw [List.map_map]; rfl
end tame

/-! ## lists of actions -/
section act
variable {X : Type} [MeasurableSpace X]
abbrev Tg := List Unit1 × Bool
def tmd (p : ℝ × Tg) : Timed := ⟨p.1, p.2.1, p.2.2⟩
def TameA (L : X → List Timed) : Prop := ∃ L' : X → List (ℝ × Tg), Tame L' ∧ ∀ x, L x = (L' x).map tmd
lemma TameA.const (l : List Timed) : TameA fun _ : X => l :=
  ⟨fun _ => l.map fun a => (a.t, a.us, a.pin), Tame.of (l.map fun a => ((fun _ : X => a.t), (a.us, a.pin))) (fun i hi => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; exact measurable_const) |> fun h => by
    have : (fun _ : X => l.map fun a => (a.t, a.us, a.pin)) = evL (l.map fun a => ((fun _ : X => a.t), (a.us, a.pin))) := by funext x; unfold evL; rw [List.map_map]; rfl
    rw [this]; exact h, fun x => by rw [List.map_map]; exact (List.map_id _).symm⟩
lemma TameA.append {L L' : X → List Timed} (h : TameA L) (h' : TameA L') : TameA fun x => L x ++ L' x := by
  obtain ⟨a, ha, ea⟩ := h; obtain ⟨b, hb, eb⟩ := h'
  exact ⟨_, ha.append hb, fun x => by beta_reduce; rw [ea, eb, List.map_append]⟩
lemma TameA.chron {L : X → List Timed} (h : TameA L) : TameA fun x => FH.chron (L x) := by
  obtain ⟨a, ha, ea⟩ := h
  exact ⟨_, ha.sort, fun x => by beta_reduce; rw [ea]; unfold FH.chron; exact (List.map_mergeSort (f := tmd) (r := fun a b => decide (a.1 ≤ b.1)) (s := fun a b => decide (a.t ≤ b.t)) fun i _ j _ => rfl).symm⟩
lemma TameA.filter {L : X → List Timed} (h : TameA L) {t : X → ℝ} (ht : Measurable t) : TameA fun x => (L x).filter fun a => decide (a.t ≤ t x) := by
  obtain ⟨a, ha, ea⟩ := h
  exact ⟨_, ha.filter ht, fun x => by beta_reduce; rw [ea, List.filter_map]; rfl⟩
lemma TameA.comp {Y : Type} [MeasurableSpace Y] {L : X → List Timed} (h : TameA L) {f : Y → X} (hf : Measurable f) : TameA fun y => L (f y) := by
  obtain ⟨a, ha, ea⟩ := h; exact ⟨_, ha.comp hf, fun y => ea _⟩
lemma TameA.shift {L : X → List Timed} (h : TameA L) (c : ℝ) (φ : List Unit1 → List Unit1) : TameA fun x => (L x).map fun a => ⟨a.t + c, φ a.us, a.pin⟩ := by
  obtain ⟨a, ha, ea⟩ := h
  exact ⟨_, ha.map c fun p => (φ p.1, p.2), fun x => by beta_reduce; rw [ea, List.map_map, List.map_map]; rfl⟩
lemma TameA.flat {C : Type} (l : List C) {L : C → X → List Timed} (h : ∀ c ∈ l, TameA (L c)) : TameA fun x => l.flatMap fun c => L c x := by
  induction l with
  | nil => exact TameA.const []
  | cons c l ih => simp only [List.flatMap_cons]; exact (h c List.mem_cons_self).append (ih fun c' hc => h c' (List.mem_cons_of_mem _ hc))
lemma TameA.ofFn {n : ℕ} (us : Fin n → Tg) : TameA fun ts : Fin n → ℝ => List.ofFn fun i => (⟨ts i, (us i).1, (us i).2⟩ : Timed) := by
  refine ⟨evL (List.ofFn fun i => ((fun ts : Fin n → ℝ => ts i), us i)), Tame.of _ fun i hi => ?_, fun ts => ?_⟩
  · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hi; exact measurable_pi_apply j
  · unfold evL; rw [List.map_ofFn, List.map_ofFn]; rfl
lemma TameA.fn {L : X → List Timed} (h : TameA L) {β : Type*} [MeasurableSpace β] {F : List Timed → β}
    (hF : ∀ I : List ((X → ℝ) × Tg), (∀ i ∈ I, Measurable i.1) → Measurable fun x => F ((evL I x).map tmd)) : Measurable fun x => F (L x) := by
  obtain ⟨a, ha, ea⟩ := h
  simp only [ea]; exact ha.fn (F := fun _ l => F (l.map tmd)) hF
/-- the final word does not depend on the times as long as the order is fixed -/
lemma run_ev (I : List ((X → ℝ) × Tg)) (w : Word) (x y : X) : run ((evL I x).map tmd) w = run ((evL I y).map tmd) w := by
  induction I generalizing w with
  | nil => rfl
  | cons a I ih =>
    show (runUnits a.2.1 w).bind (run ((evL I x).map tmd)) = (runUnits a.2.1 w).bind (run ((evL I y).map tmd))
    congr 1; funext w'; exact ih w'
lemma TameA.run {L : X → List Timed} (h : TameA L) (w : Word) {β : Type*} [MeasurableSpace β] (ρ : Option Word → β) : Measurable fun x => ρ (FH.run (L x) w) :=
  h.fn (F := fun l => ρ (FH.run l w)) fun I _ => by
    rcases isEmpty_or_nonempty X with hX | ⟨⟨y⟩⟩
    · exact measurable_of_empty _
    · have : (fun x => ρ (FH.run ((evL I x).map tmd) w)) = fun _ => ρ (FH.run ((evL I y).map tmd) w) := funext fun x => by rw [run_ev I w x y]
      rw [this]; exact measurable_const
lemma TameA.word {L : X → List Timed} (h : TameA L) (w : Word) {t : X → ℝ} (ht : Measurable t) {β : Type*} [MeasurableSpace β] (ρ : Word → β) : Measurable fun x => ρ (wordAt w (L x) (t x)) :=
  (h.filter ht).chron.run w fun o => ρ (o.getD w)
/-- the occupation integral -/
lemma TameA.occ {L : X → List Timed} (h : TameA L) (w : Word) (ρ : Word → ℝ) (a b : ℝ) : Measurable fun x => ∫ t in a..b, ρ (wordAt w (L x) t) := by
  have j : Measurable fun p : X × ℝ => ρ (wordAt w (L p.1) p.2) := (h.comp measurable_fst).word w measurable_snd ρ
  unfold intervalIntegral
  exact ((j.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc a b))).measurable).sub ((j.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc b a))).measurable)
/-- a term of the potential -/
lemma TameA.phi {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHG.PotOkM ε₀ Φ) {L : X → List Timed} (h : TameA L) (Y : Finset Cell) (w : Word) (m : FHG.Marks) : Measurable fun x => Φ Y ⟨w, L x⟩ m :=
  h.fn (F := fun l => Φ Y ⟨w, l⟩ m) fun I hI => by
    have e : ∀ x, (evL I x).map tmd = List.ofFn fun i : Fin I.length => (⟨(I.get i).1 x, (I.get i).2.1, (I.get i).2.2⟩ : Timed) := fun x => by
      unfold evL; rw [List.map_map]; conv_lhs => rw [← List.ofFn_get I]
      rw [List.map_ofFn]; rfl
    simp only [e]
    exact (hΦ.meas Y w m I.length fun i => (I.get i).2).comp (measurable_pi_lambda _ fun i => hI _ (List.get_mem I i))
end act
end FH.P
#print axioms FH.P.TameA.phi
#print axioms FH.P.TameA.occ
