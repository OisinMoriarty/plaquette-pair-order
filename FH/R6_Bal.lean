/-
FH.R6_Bal: **the mark lists of the primitives are balanced** (`spn_bal`; B.D3: the edges carry the charge from unit to unit, so the units change the charge by the sum of the sources). The letters conserve the doubled up count up to the source (`let_up`), and the failed labels close up in time. No axioms, no `sorry`.
-/
import FH.R6_Let
import FH.R6_C2w
import FH.PB_Pref
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
section tel
variable {D : Local} (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
local notation "𝐘" => Ysy b ε hor d
include hD
lemma nu_prox (l : b.Λ) : b.nu' l = (b.prox l).n + Dfl b (mask (Y := 𝐘) l) := by
  by_cases h : b.succ l = true
  · have m : mask (Y := 𝐘) l = none := (if_pos h : (if b.succ l = true then none else some l) = none)
    rw [m]; have e : ∃ a, b.lab a = l := of_decide_eq_true h
    have k : b.lab (b.prox l) = l := by unfold SBas.prox; rw [dif_pos e]; exact e.choose_spec
    show _ = (b.prox l).n + 0
    rw [add_zero, ← nu_lab hD b, k]
  · have m : mask (Y := 𝐘) l = some l := (if_neg h : (if b.succ l = true then none else some l) = some l)
    have k : b.prox l = .e := by unfold SBas.prox; exact dif_neg fun k => h (decide_eq_true k)
    rw [m, k]; show _ = 0 + b.nu' l; rw [zero_add]
/-- **the units of a configuration with nonzero weight** -/
theorem units_bal {ω : (𝐘).Ω} (hV : Valid true ω) (hn : ∀ k, sit b (FHG.tor d) ((ω.1.2.1 k).1.mat D ε hor) (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1 ≠ 0) :
    ∑ k, ∑ x ∈ (𝐘).X (ω.1.2.1 k).1, ((b.prox ((ω.1.2.1 k).2.2 x)).n - (b.prox ((ω.1.2.1 k).2.1 x)).n) = ∑ k, ∑ x ∈ (𝐘).X (ω.1.2.1 k).1, (ω.1.2.1 k).1.src := by
  classical
  obtain ⟨⟨n, v, η⟩, u⟩ := ω
  have sm := hV.seam; rw [if_pos rfl] at sm
  let S : ℕ → Sl d → ℤ := fun k x => Dfl b (stk v η k x)
  have st : ∀ (k : Fin n) (x : Sl d), S (k + 1) x - S k x = if x ∈ (𝐘).X (v k).1 then Dfl b (mask (Y := 𝐘) ((v k).2.2 x)) - Dfl b (mask (Y := 𝐘) ((v k).2.1 x)) else 0 := fun k x => by
    show Dfl b ((if h : (k:ℕ) < n then (if x ∈ (𝐘).X (v ⟨k, h⟩).1 then mask ((v ⟨k, h⟩).2.2 x) else stk v η k x) else stk v η k x)) - Dfl b (stk v η k x) = _
    rw [dif_pos k.2]
    split_ifs with h
    · rw [hV.inp k x h]
    · exact sub_self _
  have per : ∀ k : Fin n, ∑ x ∈ (𝐘).X (v k).1, ((b.prox ((v k).2.2 x)).n - (b.prox ((v k).2.1 x)).n) = (v k).1.src - ∑ x, (S (k + 1) x - S k x) := fun k => by
    have a : ∑ x : Sl d, b.nu' ((v k).2.2 x) = ∑ x : Sl d, b.nu' ((v k).2.1 x) + (v k).1.src := let_up hD b ε hor (v k).1 (hn k)
    have e : ∑ x, (b.nu' ((v k).2.2 x) - b.nu' ((v k).2.1 x)) = ∑ x ∈ (𝐘).X (v k).1, (b.nu' ((v k).2.2 x) - b.nu' ((v k).2.1 x)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
      have := hV.off k x hx
      rw [show (v k).2.2 x = _ from this.2, show (v k).2.1 x = _ from this.1, sub_self]
    rw [Finset.sum_sub_distrib] at e
    rw [Finset.sum_congr rfl fun x _ => st k x, Finset.sum_ite_mem, Finset.univ_inter]
    rw [show (v k).1.src = ∑ x ∈ (𝐘).X (v k).1, (b.nu' ((v k).2.2 x) - b.nu' ((v k).2.1 x)) by rw [← e]; linarith, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [nu_prox hD b ε hor (d := d) ((v k).2.2 x), nu_prox hD b ε hor (d := d) ((v k).2.1 x)]; ring
  have src : ∀ k : Fin n, ∑ x ∈ (𝐘).X (v k).1, (v k).1.src = (v k).1.src := fun k => by
    generalize (v k).1 = l
    rw [Finset.sum_const]
    by_cases h : Lt.src l = 0
    · rw [h, smul_zero]
    · have : ((𝐘).X l).card = 1 := by
        rcases l with a | p | e | p | p | p | p | p
        all_goals first | exact absurd rfl h | exact Finset.card_singleton _
      rw [this, one_smul]
  show ∑ k : Fin n, _ = ∑ k : Fin n, _
  rw [Finset.sum_congr rfl fun k _ => per k, Finset.sum_congr rfl fun k _ => src k, Finset.sum_sub_distrib, sub_eq_self, Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => S (k + 1) x - S k x) n, Finset.sum_range_sub (fun k => S k x) n]
  show Dfl b (stk v η n x) - Dfl b (η x) = 0
  rw [show stk v η n = η from sm, sub_self]
end tel
section marks
variable {D : Local} (hD : D.Good) (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
local notation "𝐘" => Ysy b ε hor d
def aV (z : MkB d J) : ℤ := z.act.elim 0 fun a => dnA a.2
/-- the cell of a unit of a vertex lies in the support -/
lemma cell_SZ {Z : Finset (Sl d × Fin J)} {x : Sl d} {t : ℝ} (h0 : 0 < t) (h1 : t < J) (h : ∀ j : Fin J, t ∈ slabS 1 j → (x, j) ∈ Z) : cellR (x, t) ∈ SZr d J Z := by
  have f0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 h0.le
  have f1 : ⌊t⌋ < J := by have := (Int.floor_le t).trans_lt h1; exact_mod_cast this
  have J0 : 0 < J := NeZero.pos J
  have m : (x, tj J ⌊t⌋) ∈ Z := h _ (by
    have : (((tj J ⌊t⌋ : Fin J) : ℕ) : ℝ) = ⌊t⌋ := FH.R5.tj_real f0 f1
    unfold slabS; rw [this, mul_one, mul_one]; exact ⟨Int.floor_le t, Int.lt_floor_add_one t⟩)
  unfold cellR; split_ifs with q
  · refine (@Finset.mem_filter _ _ (fun a => Classical.propDecidable _) _ _).2 ⟨Finset.mem_univ _, .inr ?_⟩
    have g0 : 0 < ⌊t⌋ := by
      have : t = ⌊t⌋ := by have := Int.self_sub_floor t; simp only at q; rw [q] at this; linarith
      rw [this] at h0; exact_mod_cast h0
    have : (nxt (d := d) (J := J) (x, tj J (⌊t⌋ - 1)) 2) = (x, tj J ⌊t⌋) := by
      unfold nxt; rw [if_neg (by decide), if_neg (by decide)]
      have e : (((tj J (⌊t⌋ - 1) : Fin J) : ℕ) : ℤ) = ⌊t⌋ - 1 := by
        show ((((⌊t⌋ - 1) % J).toNat : ℕ) : ℤ) = _
        rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega)]
      simp only [e]; rw [sub_add_cancel]
    show nxt _ 2 ∈ Z
    rw [this]; exact m
  · exact (@Finset.mem_filter _ _ (fun a => Classical.propDecidable _) _ _).2 ⟨Finset.mem_univ _, m⟩
open Classical in
/-- the unit of vertex `k` at `x` -/
def unt (θ : (𝐘).Ω) (ht : θ.2 ∈ Simp θ.1.1 J) (p : Σ _ : Fin θ.1.1, Sl d) : MkB d J :=
  .un p.2 ⟨θ.2 p.1, by have := ht.1 p.1; exact this⟩ (b.prox ((θ.1.2.1 p.1).2.1 p.2)) (b.prox ((θ.1.2.1 p.1).2.2 p.2)) (θ.1.2.1 p.1).1.src
include hD in
theorem mark_bal (κ g : ℝ) (Z : (F0B b ε P hor d J κ g).ι) (θ) (h : ∃ ω G s y, ((F0B b ε P hor d J κ g).lab Z).f ω G θ s y ≠ 0) : BalB (((F0B b ε P hor d J κ g).lab Z).marks θ) := by
  classical
  obtain ⟨ω, G, s, y, h⟩ := h
  have h : (if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 y else 0) ≠ 0 := h
  have hc : cfg b ε hor d J Z.1 θ.1 := by by_contra k; exact h (if_neg k)
  rw [if_pos hc] at h
  obtain ⟨hV, hS, hF⟩ := hc
  have hn : ∀ k, sit b (FHG.tor d) ((θ.1.1.2.1 k).1.mat D ε hor) (θ.1.1.2.1 k).2.2 (θ.1.1.2.1 k).2.1 ≠ 0 := fun k e => h (by
    unfold f0 swF
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e, mul_zero, mul_zero])]; simp)
  let I : Finset (Σ _ : Fin θ.1.1.1, Sl d) := Finset.univ.sigma fun k => (𝐘).X (θ.1.1.2.1 k).1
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
  have sums : ∀ f : MkB d J → ℤ, (∀ z, f z ≠ 0 → aV z ≠ 0 ∨ z.src ≠ 0) → ∑ z ∈ ((F0B b ε P hor d J κ g).lab Z).marks θ, f z = ∑ k, ∑ x ∈ (𝐘).X (θ.1.1.2.1 k).1, f (unt b ε hor (J := J) θ.1 hS ⟨k, x⟩) := fun f hf => by
    have e : ∑ k, ∑ x ∈ (𝐘).X (θ.1.1.2.1 k).1, f (unt b ε hor (J := J) θ.1 hS ⟨k, x⟩) = ∑ z ∈ I.image (unt b ε hor (J := J) θ.1 hS), f z := by
      rw [Finset.sum_image inj, Finset.sum_sigma]
    rw [e, ← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := I.image _)]
    refine Finset.sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_left fun hz => mem z (hf z hz)
  refine ⟨fun z hz => ?_, ?_⟩
  · by_cases h0 : z.src = 0
    · rw [h0]; norm_num
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ((mem z (.inr h0)).1 hz)
      show |Lt.src _| ≤ 1
      generalize (θ.1.1.2.1 p.1).1 = l
      rcases l with a | q | e | q | q | q | q | q
      all_goals first
        | (show |(0:ℤ)| ≤ 1; norm_num; done)
        | (show |(if q.2 then (1:ℤ) else -1)| ≤ 1; split_ifs <;> norm_num)
  · show ∑ z ∈ _, aV z = _
    refine (sums aV fun z h => .inl h).trans (Eq.trans ?_ (sums MkB.src fun z h => .inr h).symm)
    refine Eq.trans ?_ (units_bal hD b ε hor hV hn)
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
    show (([(x, b.prox ((θ.1.1.2.1 k).2.1 x), b.prox ((θ.1.1.2.1 k).2.2 x))] : List (Pl d × Letter × Letter)).map fun u => u.2.2.n - u.2.1.n).sum = _
    simp
include hD in
/-- **every mark list of the class `Spn F₀` is balanced** -/
theorem spn_bal (κ g : ℝ) (X : Finset (RC d J)) (G : Finset (MkB d J)) (h : Spn (F0B b ε P hor d J κ g) X G) : BalB G := by
  classical
  obtain ⟨I, h1, h2, rfl⟩ := h
  have b1 := fun p (hp : p ∈ I) => mark_bal hD b ε P hor κ g p.1 p.2 (h1 p hp).2
  have dj : (I : Set (Σ a : (F0B b ε P hor d J κ g).ι, ((F0B b ε P hor d J κ g).lab a).Θ₀)).PairwiseDisjoint fun p => ((F0B b ε P hor d J κ g).lab p.1).marks p.2 := fun p hp q hq hpq => by
    refine Finset.disjoint_left.2 fun z a c => ?_
    exact Finset.disjoint_left.1 (h2 p hp q hq hpq) (F0B_inside b ε P hor d J κ g p.1 p.2 z a) (F0B_inside b ε P hor d J κ g q.1 q.2 z c)
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.1 hz; exact (b1 p hp).src z hz
  · have e : ∀ f : MkB d J → ℤ, ∑ z ∈ I.biUnion (fun p => ((F0B b ε P hor d J κ g).lab p.1).marks p.2), f z = ∑ p ∈ I, ∑ z ∈ ((F0B b ε P hor d J κ g).lab p.1).marks p.2, f z := fun f => Finset.sum_biUnion dj
    refine (Finset.sum_congr (by congr) fun _ _ => rfl).trans ((e _).trans ((Finset.sum_congr rfl fun p hp => (b1 p hp).bal).trans ((e _).symm.trans (Finset.sum_congr (by congr) fun _ _ => rfl))))
end marks
end FH.R6
#print axioms FH.R6.spn_bal
