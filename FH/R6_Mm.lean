/-
FH.R6_Mm: **the marks of a primitive are a measurable function of the configuration** (`marks_m`: clause `mm` of Definition C.3 for `F_0`), for the σ-algebra `mGB`. No axioms, no `sorry`.
-/
import FH.R6_MG
import FH.PC_A10
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
section ms
variable {α : Type*} [MeasurableSpace α]
/-- the events "a mark lies in `A`" are measurable -/
def MS (φ : α → Finset (MkB d J)) : Prop := ∀ A : Set (MkB d J), MeasurableSet A → MeasurableSet {a | ∃ z ∈ φ a, z ∈ A}
open Classical in
lemma MS.union {φ ψ : α → Finset (MkB d J)} (h : MS φ) (h' : MS ψ) : MS fun a => φ a ∪ ψ a := fun A hA => by
  refine (congrArg MeasurableSet (Set.ext fun a => ?_)).mp ((h A hA).union (h' A hA))
  show ((∃ z ∈ φ a, z ∈ A) ∨ ∃ z ∈ ψ a, z ∈ A) ↔ ∃ z ∈ φ a ∪ ψ a, z ∈ A
  simp only [Finset.mem_union, or_and_right, exists_or]
open Classical in
lemma MS.bU {ι : Type*} (s : Finset ι) {φ : ι → α → Finset (MkB d J)} (h : ∀ i, MS (φ i)) : MS fun a => s.biUnion fun i => φ i a := fun A hA => by
  refine (congrArg MeasurableSet (Set.ext fun a => ?_)).mp (Finset.measurableSet_biUnion s fun i _ => h i A hA)
  show a ∈ ⋃ i ∈ s, {a | ∃ z ∈ φ i a, z ∈ A} ↔ ∃ z ∈ s.biUnion fun i => φ i a, z ∈ A
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, z, h1, h2⟩; exact ⟨z, ⟨i, hi, h1⟩, h2⟩
  · rintro ⟨z, ⟨i, hi, h1⟩, h2⟩; exact ⟨i, hi, z, h1, h2⟩
lemma MS.empty : MS (fun _ : α => (∅ : Finset (MkB d J))) := fun A hA => by simp
lemma MS.con (G : Finset (MkB d J)) : MS (fun _ : α => G) := fun A hA => MeasurableSet.const _
lemma MS.fac {β : Type*} [Countable β] (v : α → β) (hv : ∀ s, MeasurableSet {a | v a = s}) (G : β → Finset (MkB d J)) {φ : α → Finset (MkB d J)} (e : ∀ a, φ a = G (v a)) : MS φ := fun A hA => by
  have : {a | ∃ z ∈ φ a, z ∈ A} = ⋃ s : {s : β // ∃ z ∈ G s, z ∈ A}, {a | v a = s.1} := by
    ext a; simp only [Set.mem_iUnion, Set.mem_setOf_eq, e]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨s, h⟩ => h ▸ s.2⟩
  rw [this]; exact MeasurableSet.iUnion fun s => hv _
lemma MS.single {f : α → MkB d J} (h : Measurable f) : MS fun a => {f a} := fun A hA => by
  refine (congrArg MeasurableSet (Set.ext fun a => ?_)).mp (h hA)
  show f a ∈ A ↔ ∃ z ∈ ({f a} : Finset (MkB d J)), z ∈ A
  simp
open Classical in
lemma MS.pair {φ : α → Finset (MkB d J)} {f : α → MkB d J} (h : Measurable f) (h' : MS φ) : MS fun a => insert (f a) (φ a) := by
  have := (MS.single h).union h'
  have e : (fun a => ({f a} : Finset (MkB d J)) ∪ φ a) = fun a => insert (f a) (φ a) := funext fun a => (Finset.insert_eq _ _).symm
  rwa [e] at this
open Classical in
lemma MS.img {ι : Type*} (s : Finset ι) {f : ι → α → MkB d J} (h : ∀ i, Measurable (f i)) : MS fun a => s.image fun i => f i a := by
  have := MS.bU s fun i => MS.single (h i)
  have e : (fun a => s.biUnion fun i => ({f i a} : Finset (MkB d J))) = fun a => s.image fun i => f i a := funext fun a => Finset.biUnion_singleton
  rwa [e] at this
lemma MS.pat {β : Type*} [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] {v : α → β} (hv : Measurable v) {F : β → α → Finset (MkB d J)} (h : ∀ b, MS (F b)) : MS fun a => F (v a) a := fun A hA =>
  measurableSet_setOf.2 (FH.R6.pat hv (F := fun b a => ∃ z ∈ F b a, z ∈ A) fun b => measurableSet_setOf.1 (h b A hA))
lemma MS.dite {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) {ψ : ∀ a, p a → Finset (MkB d J)} (ψ' : α → Finset (MkB d J)) (e : ∀ a h, ψ a h = ψ' a) (h : MS ψ') : MS fun a => if h : p a then ψ a h else ∅ := fun A hA => by
  refine (congrArg MeasurableSet (Set.ext fun a => ?_)).mp (hp.inter (h A hA))
  show (p a ∧ ∃ z ∈ ψ' a, z ∈ A) ↔ ∃ z ∈ (if h : p a then ψ a h else ∅), z ∈ A
  by_cases k : p a
  · rw [dif_pos k, e a k]; exact and_iff_right k
  · rw [dif_neg k]; simp [k]
end ms
def clp (J : ℕ) [NeZero J] (t : ℝ) : {u : ℝ // 0 < u ∧ u < J} := if h : 0 < t ∧ t < J then ⟨t, h⟩ else ⟨J / 2, by have := dpos (d := J); constructor <;> linarith⟩
lemma clp_m : Measurable fun t : ℝ => (clp J t).1 := by
  have : (fun t : ℝ => (clp J t).1) = fun t : ℝ => if 0 < t ∧ t < (J:ℝ) then t else (J:ℝ) / 2 := funext fun t => by unfold clp; split_ifs <;> rfl
  rw [this]; exact Measurable.ite (measurableSet_Ioo (a := (0:ℝ)) (b := J)) measurable_id measurable_const
lemma lvl_m (χ : Bool) : Measurable (lvl χ) := by
  cases χ
  · exact flr_m
  · exact cel_m
section mm
variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool)
local notation "𝐘" => Ysy b ε hor d
set_option maxHeartbeats 1000000 in
open Classical in
theorem mkB_ms (χ : Bool) (c : (𝐘).Disc) : MS (α := Fin c.1 → ℝ) fun u => mkB b ε hor d J ((⟨c, u⟩ : (𝐘).Ω), χ) := by
  have tk : ∀ k : Fin c.1, Measurable fun u : Fin c.1 → ℝ => u k := fun k => measurable_pi_apply k
  have lk : ∀ k : Fin c.1, Measurable fun u : Fin c.1 → ℝ => lvl χ (u k) := fun k => (lvl_m χ).comp (tk k)
  have con : ∀ f : (Fin c.1 → ℝ) → Cd d J, Measurable f → ∀ g : (Fin c.1 → ℝ) → MkB d J, (∀ u, cd (g u) = f u) → (∀ u, tmk (g u) = 0) → Measurable g := fun f hf g h h' => to_mk (mcg hf fun u => (h u).symm) (mcg measurable_const fun u => (h' u).symm)
  have ofl : ∀ (k : Fin c.1) (g : ℤ → MkB d J), Measurable fun u : Fin c.1 → ℝ => g (lvl χ (u k)) := fun k g => by
    have h : Measurable g := measurable_of_countable g
    exact h.comp (lk k)
  have cel : ∀ (k : Fin c.1) (x : Pl d) (n : ℕ × Pl d × ℕ) (h : Bool), Measurable fun u : Fin c.1 → ℝ => MkB.ed (cellR (x, u k) : RC d J) n h := fun k x n h => by
    refine con (fun u => .inr (.inr (cellR (x, u k), n, h))) (fun T _ => ?_) _ (fun _ => rfl) (fun _ => rfl)
    exact (tk k) (cellR_m x {r | (.inr (.inr (r, n, h)) : Cd d J) ∈ T})
  unfold mkB
  dsimp only
  refine MS.union (α := Fin c.1 → ℝ) ?_ ?_
  · refine MS.bU (α := Fin c.1 → ℝ) _ fun k => ?_
    have pm : MeasurableSet {u : Fin c.1 → ℝ | 0 < u k ∧ u k < (J:ℝ)} := (tk k) (measurableSet_Ioo (a := (0:ℝ)) (b := J))
    refine MS.dite (α := Fin c.1 → ℝ) (p := fun u : Fin c.1 → ℝ => 0 < u k ∧ u k < (J:ℝ)) pm ?w ?e ?m
    case e =>
      intro u h
      rw [show (⟨u k, h⟩ : {u : ℝ // 0 < u ∧ u < J}) = clp J (u k) from by unfold clp; rw [dif_pos h]]
    refine MS.bU (α := Fin c.1 → ℝ) _ fun x => ?_
    refine MS.union (α := Fin c.1 → ℝ) (MS.union (α := Fin c.1 → ℝ) (MS.union (α := Fin c.1 → ℝ) ?_ ?_) ?_) ?_
    · refine MS.pair (α := Fin c.1 → ℝ) ?_ (MS.single (α := Fin c.1 → ℝ) (ofl k fun n => .ps x (tj J n)))
      exact to_mk (measurable_const (a := (.inl (x, b.prox ((c.2.1 k).2.1 x), b.prox ((c.2.1 k).2.2 x), (c.2.1 k).1.src) : Cd d J))) (clp_m.comp (tk k))
    · exact MS.bU (α := Fin c.1 → ℝ) _ fun l => MS.pair (α := Fin c.1 → ℝ) (cel k x _ _) (MS.single (α := Fin c.1 → ℝ) (ofl k fun n => .ed ((x, tj J (n - 1)), some 2) (3 * k, x, l) false))
    · split_ifs
      · exact MS.img (α := Fin c.1 → ℝ) _ fun l => ofl k fun n => .ed ((x, tj J (n - 1)), some 2) (3 * k + 1, x, l) true
      · exact MS.empty
    · refine MS.fac (α := Fin c.1 → ℝ) (fun u => lvl χ (u k)) (fun s => (lk k) (measurableSet_singleton s)) (fun n => ((Finset.univ : Finset (Fin 2 × Bool)).filter fun p => (nxt (d := d) (J := J) (x, tj J n) (Fin.castSucc p.1)).1 ∈ (𝐘).X (c.2.1 k).1).image fun p =>
        .ed ((x, tj J (n - if p.2 then 1 else 0)), some (Fin.castSucc p.1)) (3 * k + 1, x, 0) false) fun u => ?_
      congr!
  · refine MS.bU (α := Fin c.1 → ℝ) _ fun z => ?_
    set t0 : ℝ := if χ = true then ((z.2 : ℕ) : ℝ) else ((((z.2 : ℕ) + 1) % J : ℕ) : ℝ)
    have hv : Measurable fun u : Fin c.1 → ℝ => Nt u t0 := (Nt_meas2 c.1).comp (measurable_id.prodMk measurable_const)
    refine MS.fac (α := Fin c.1 → ℝ) (fun u => Nt u t0) (fun s => hv (measurableSet_singleton s)) (fun n => if stk c.2.1 c.2.2 n z.1 = none then ∅ else {.ps z.1 z.2, .ps z.1 (tj J ((z.2 : ℕ) + 1))} ∪
      (Finset.range (max 1 (Dfl b (stk c.2.1 c.2.2 n z.1)).natAbs)).biUnion fun l => {.ed (z, none) (2, z.1, l) true, .ed ((z.1, tj J (((z.2 : ℕ) : ℤ) - 1)), some 2) (2, z.1, l) false, .ed ((z.1, tj J (((z.2 : ℕ) + 1 : ℤ) - 1)), some 2) (2, z.1, l) false}) fun u => ?_
    show (if stk c.2.1 c.2.2 (Nt u t0) z.1 = none then ∅ else _) = _
    congr!
open Classical in
/-- **`mm`** for `F_0` -/
theorem marks_m (P : Params) (κ g : ℝ) (Z : (F0B b ε P hor d J κ g).ι) : @Measurable _ _ _ (mGB d J) ((F0B b ε P hor d J κ g).lab Z).marks := by
  let m : (𝐘).Ω × Bool → Finset (MkB d J) :=
    fun θ => (mkB b ε hor d J θ).filter fun z => z.cell ∈ SZr d J Z.1
  have hm : @Measurable _ _ _ (mGB d J) m := by
    refine mG_hits (α := (𝐘).Ω × Bool) fun A hA => ?_
    have hB : MeasurableSet (A ∩ {z : MkB d J | z.cell ∈ SZr d J Z.1}) := hA.inter (cell_m (SZr d J Z.1 : Set (RC d J)))
    have key : ∀ χ : Bool, MeasurableSet {ω : (𝐘).Ω | ∃ z ∈ mkB b ε hor d J (ω, χ), z ∈ A ∩ {z : MkB d J | z.cell ∈ SZr d J Z.1}} := fun χ => MeasurableSpace.measurableSet_iInf.2 fun c => mkB_ms b ε hor χ c _ hB
    have e : {θ : (𝐘).Ω × Bool | ∃ z ∈ m θ, z ∈ A} = ⋃ χ : Bool, (Prod.fst ⁻¹' {ω : (𝐘).Ω | ∃ z ∈ mkB b ε hor d J (ω, χ), z ∈ A ∩ {z : MkB d J | z.cell ∈ SZr d J Z.1}}) ∩ (Prod.snd ⁻¹' {χ}) := by
      ext ⟨ω, χ⟩
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨z, h1, h2⟩
        have h1 := Finset.mem_filter.1 h1
        exact ⟨χ, ⟨z, h1.1, h2, h1.2⟩, rfl⟩
      · rintro ⟨χ', ⟨z, h1, h2, h3⟩, rfl⟩; exact ⟨z, Finset.mem_filter.2 ⟨h1, h3⟩, h2⟩
    refine (congrArg MeasurableSet e).mpr ?_
    exact MeasurableSet.iUnion fun χ => (measurable_fst (key χ)).inter (measurable_snd (measurableSet_singleton χ))
  exact hm.comp (orient_meas (𝐘))
end mm
end FH.R6
#print axioms FH.R6.marks_m
