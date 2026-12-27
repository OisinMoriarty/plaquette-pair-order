/-
FH.Fin_Flow: Lemma D.6 of the working text.md (line 3169), items (1), (2), (3), proved outright. 
Graphs are finite oriented multigraphs (loops and parallel edges allowed). `div` = outflow minus inflow.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Finset
namespace FH.Fin

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- divergence of `f` at `v` over the edge set `T` -/
def dv {A : Type*} [AddCommGroup A] (T : Finset E) (src tgt : E → V) (f : E → A) (v : V) : A :=
  ∑ e ∈ T with src e = v, f e - ∑ e ∈ T with tgt e = v, f e

section basics
variable {A : Type*} [AddCommGroup A] {T : Finset E} {src tgt : E → V}

theorem dv_add (f g : E → A) (v : V) :
    dv T src tgt (fun e => f e + g e) v = dv T src tgt f v + dv T src tgt g v := by
  simp only [dv, sum_add_distrib]; abel
theorem dv_neg (f : E → A) (v : V) : dv T src tgt (fun e => - f e) v = - dv T src tgt f v := by
  simp only [dv, sum_neg_distrib]; abel
theorem dv_congr {f g : E → A} (h : ∀ e ∈ T, f e = g e) (v : V) : dv T src tgt f v = dv T src tgt g v := by
  unfold dv
  rw [sum_congr rfl fun e he => h e (mem_filter.1 he).1, sum_congr rfl fun e he => h e (mem_filter.1 he).1]
theorem dv_map {B : Type*} [AddCommGroup B] (φ : A →+ B) (f : E → A) (v : V) :
    dv T src tgt (fun e => φ (f e)) v = φ (dv T src tgt f v) := by simp [dv]
theorem dv_cast (f : E → ℤ) (v : V) :
    dv T src tgt (fun e => (f e : ℝ)) v = ((dv T src tgt f v : ℤ) : ℝ) := by simp [dv]
theorem dv_mul (c : ℝ) (f : E → ℝ) (v : V) :
    dv T src tgt (fun e => c * f e) v = c * dv T src tgt f v := by simp [dv, mul_sum, mul_sub]
theorem dv_sub {F : Finset E} (hF : F ⊆ T) {f : E → A} (h : ∀ e ∈ T, e ∉ F → f e = 0) (v : V) :
    dv T src tgt f v = dv F src tgt f v := by
  unfold dv
  congr 1 <;> symm <;> refine sum_subset (filter_subset_filter _ hF) fun e he hn => ?_ <;>
    · simp only [mem_filter] at he hn
      exact h e he.1 fun h' => hn ⟨h', he.2⟩

/-- conservation: the divergences add up to zero over any vertex set containing all ends. -/
theorem sum_dv {S : Finset V} (hs : ∀ e ∈ T, src e ∈ S) (ht : ∀ e ∈ T, tgt e ∈ S) (f : E → A) :
    ∑ v ∈ S, dv T src tgt f v = 0 := by
  simp only [dv, sum_sub_distrib]
  rw [sum_fiberwise_of_maps_to hs, sum_fiberwise_of_maps_to ht, sub_self]
end basics

/-- A nonempty edge set in which no touched vertex has degree one (loops count twice) carries a
nonzero real circulation. -/
theorem exists_circulation {F : Finset E} {src tgt : E → V} (hne : F.Nonempty)
    (hdeg : ∀ v ∈ F.image src ∪ F.image tgt, 2 ≤ #{e ∈ F | src e = v} + #{e ∈ F | tgt e = v}) :
    ∃ g : E → ℝ, (∀ e ∉ F, g e = 0) ∧ (∃ e ∈ F, g e ≠ 0) ∧ ∀ v, dv F src tgt g v = 0 := by
  classical
  set W := F.image src ∪ F.image tgt with hW
  have hs : ∀ e ∈ F, src e ∈ W := fun e he => mem_union_left _ (mem_image_of_mem _ he)
  have ht : ∀ e ∈ F, tgt e ∈ W := fun e he => mem_union_right _ (mem_image_of_mem _ he)
  obtain ⟨e0, he0⟩ := hne
  have hcard : 2 * #W ≤ 2 * #F := by
    have h1 := card_eq_sum_card_fiberwise hs
    have h2 := card_eq_sum_card_fiberwise ht
    have h3 := sum_le_sum hdeg
    rw [sum_add_distrib, ← h1, ← h2] at h3
    simp only [sum_const, smul_eq_mul] at h3
    omega
  let v0 := src e0
  have hv0 : v0 ∈ W := hs e0 he0
  let ext : (F → ℝ) → E → ℝ := fun x e => if h : e ∈ F then x ⟨e, h⟩ else 0
  let L : (F → ℝ) →ₗ[ℝ] (W.erase v0 → ℝ) :=
    { toFun := fun x v => dv F src tgt (ext x) v
      map_add' := by
        intro x y; funext v
        rw [Pi.add_apply, ← dv_add]
        exact dv_congr (fun e he => by simp [ext, he]) _
      map_smul' := by
        intro c x; funext v
        rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← dv_mul]
        exact dv_congr (fun e he => by simp [ext, he]) _ }
  have hlt : Module.finrank ℝ (W.erase v0 → ℝ) < Module.finrank ℝ (F → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, card_erase_of_mem hv0]
    have := card_pos.2 ⟨v0, hv0⟩
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt)
  have hL : ∀ v ∈ W.erase v0, dv F src tgt (ext x) v = 0 := fun v hv =>
    congrFun (LinearMap.mem_ker.1 hx) ⟨v, hv⟩
  refine ⟨ext x, fun e he => by simp [ext, he], ?_, fun v => ?_⟩
  · by_contra hcon
    push_neg at hcon
    apply hx0
    funext e
    have := hcon e.1 e.2
    simpa [ext, e.2] using this
  · by_cases hv : v ∈ W
    · by_cases hvv : v = v0
      · have h := sum_dv hs ht (ext x)
        rw [← add_sum_erase _ _ hv0, sum_eq_zero hL, add_zero] at h
        rw [hvv]; exact h
      · exact hL v (mem_erase.2 ⟨hvv, hv⟩)
    · have h1 : ({e ∈ F | src e = v} : Finset E) = ∅ := filter_eq_empty_iff.2 fun e he h => hv (h ▸ hs e he)
      have h2 : ({e ∈ F | tgt e = v} : Finset E) = ∅ := filter_eq_empty_iff.2 fun e he h => hv (h ▸ ht e he)
      simp [dv, h1, h2]

def IsInt (x : ℝ) : Prop := ∃ n : ℤ, (n : ℝ) = x

theorem isInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, IsInt (f i)) : IsInt (∑ i ∈ s, f i) := by
  classical
  choose! n hn using h
  exact ⟨∑ i ∈ s, n i, by push_cast; exact sum_congr rfl hn⟩

theorem IsInt.sub {x y : ℝ} (hx : IsInt x) (hy : IsInt y) : IsInt (x - y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a - b, by push_cast; ring⟩
theorem IsInt.add {x y : ℝ} (hx : IsInt x) (hy : IsInt y) : IsInt (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩
theorem IsInt.neg {x : ℝ} (hx : IsInt x) : IsInt (-x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨-a, by push_cast; ring⟩

open Classical in
/-- the edges with fractional value have no vertex of degree one -/
theorem fractional_degree (T : Finset E) (src tgt : E → V) (f : E → ℝ)
    (hd : ∀ v, IsInt (dv T src tgt f v)) :
    ∀ v ∈ ({e ∈ T | ¬ IsInt (f e)}).image src ∪ ({e ∈ T | ¬ IsInt (f e)}).image tgt,
      2 ≤ #{e ∈ {e ∈ T | ¬ IsInt (f e)} | src e = v} + #{e ∈ {e ∈ T | ¬ IsInt (f e)} | tgt e = v} := by
  intro v hv
  set F := {e ∈ T | ¬ IsInt (f e)} with hF
  have split : ∀ (p : E → Prop) [DecidablePred p], IsInt (∑ e ∈ T with p e, f e - ∑ e ∈ F with p e, f e) := by
    intro p _
    have hsub : {e ∈ F | p e} ⊆ {e ∈ T | p e} := filter_subset_filter _ (filter_subset _ _)
    rw [← sum_sdiff hsub, add_sub_cancel_right]
    refine isInt_sum _ _ fun e he => ?_
    simp only [hF, mem_sdiff, mem_filter, not_and] at he
    by_contra hc
    exact he.2 ⟨he.1.1, hc⟩ he.1.2
  have hF' : IsInt (∑ e ∈ F with src e = v, f e - ∑ e ∈ F with tgt e = v, f e) := by
    have := ((hd v).sub (split fun e => src e = v)).add (split fun e => tgt e = v)
    unfold dv at this
    have e1 : ∀ a b c d : ℝ, a - b - (a - c) + (b - d) = c - d := fun a b c d => by ring
    rwa [e1] at this
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < #{e ∈ F | src e = v} + #{e ∈ F | tgt e = v} := by
    rcases mem_union.1 hv with h | h <;> obtain ⟨e, he, hev⟩ := mem_image.1 h
    · have : 0 < #{e ∈ F | src e = v} := card_pos.2 ⟨e, mem_filter.2 ⟨he, hev⟩⟩
      omega
    · have : 0 < #{e ∈ F | tgt e = v} := card_pos.2 ⟨e, mem_filter.2 ⟨he, hev⟩⟩
      omega
  have key : ∀ e, e ∈ F → ¬ IsInt (f e) := fun e he => (mem_filter.1 he).2
  rcases (by omega : (#{e ∈ F | src e = v} = 1 ∧ #{e ∈ F | tgt e = v} = 0) ∨
    (#{e ∈ F | src e = v} = 0 ∧ #{e ∈ F | tgt e = v} = 1)) with ⟨h1, h0⟩ | ⟨h0, h1⟩ <;>
  · obtain ⟨e, he⟩ := card_eq_one.1 h1
    rw [card_eq_zero.1 h0, he] at hF'
    have hm : e ∈ F := (mem_filter.1 (he ▸ mem_singleton_self e)).1
    first
    | exact key e hm (by simpa using hF')
    | exact key e hm (by simpa using hF'.neg)

open Classical in
/-- D.6(1), with arbitrary integer bounds. -/
theorem integer_flow_bounds (T : Finset E) (src tgt : E → V) (lo hi : E → ℤ) :
    ∀ (n : ℕ) (f : E → ℝ), #{e ∈ T | ¬ IsInt (f e)} = n → (∀ v, IsInt (dv T src tgt f v)) →
      (∀ e ∈ T, (lo e : ℝ) ≤ f e ∧ f e ≤ hi e) →
      ∃ g : E → ℤ, (∀ e ∈ T, lo e ≤ g e ∧ g e ≤ hi e) ∧
        ∀ v, ((dv T src tgt g v : ℤ) : ℝ) = dv T src tgt f v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn hd hb
  set F := {e ∈ T | ¬ IsInt (f e)} with hF
  by_cases hne : F.Nonempty
  · obtain ⟨g, hg0, ⟨e1, he1, hg1⟩, hgd⟩ := exists_circulation hne (fractional_degree T src tgt f hd)
    have hFT : F ⊆ T := filter_subset _ _
    -- exit time of each edge
    let ex : E → ℝ := fun e => if 0 < g e then (⌈f e⌉ - f e) / g e else (⌊f e⌋ - f e) / g e
    let G := {e ∈ F | g e ≠ 0}
    obtain ⟨e2, he2, hmin⟩ := exists_min_image G ex ⟨e1, mem_filter.2 ⟨he1, hg1⟩⟩
    have hfrac : ∀ e ∈ F, (⌊f e⌋ : ℝ) < f e ∧ f e < ⌈f e⌉ := by
      intro e he
      have h := (mem_filter.1 he).2
      exact ⟨lt_of_le_of_ne (Int.floor_le _) fun h' => h ⟨_, h'⟩,
        lt_of_le_of_ne (Int.le_ceil _) fun h' => h ⟨_, h'.symm⟩⟩
    have hexpos : ∀ e ∈ G, 0 < ex e := by
      intro e he
      obtain ⟨heF, hge⟩ := mem_filter.1 he
      have := hfrac e heF
      by_cases hp : 0 < g e
      · simp only [ex, hp, if_true]; exact div_pos (by linarith) hp
      · simp only [ex, hp, if_false]
        exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.1 hp) hge)
    set t := ex e2 with ht
    have ht0 : 0 < t := hexpos e2 he2
    let f' : E → ℝ := fun e => f e + t * g e
    have hin : ∀ e ∈ F, (⌊f e⌋ : ℝ) ≤ f' e ∧ f' e ≤ ⌈f e⌉ := by
      intro e he
      have h1 := hfrac e he
      by_cases hge : g e = 0
      · simp only [f', hge, mul_zero, add_zero]; exact ⟨h1.1.le, h1.2.le⟩
      · have h2 := hmin e (mem_filter.2 ⟨he, hge⟩)
        by_cases hp : 0 < g e
        · simp only [ex, hp, if_true] at h2
          have := (le_div_iff₀ hp).1 h2
          have := mul_pos ht0 hp
          constructor <;> simp only [f'] <;> linarith
        · have hn' : g e < 0 := lt_of_le_of_ne (not_lt.1 hp) hge
          simp only [ex, hp, if_false] at h2
          have := (le_div_iff_of_neg hn').1 h2
          have := mul_neg_of_pos_of_neg ht0 hn'
          constructor <;> simp only [f'] <;> linarith
    have hf2 : IsInt (f' e2) := by
      have hge := (mem_filter.1 he2).2
      by_cases hp : 0 < g e2
      · refine ⟨⌈f e2⌉, ?_⟩
        simp only [f', ht, ex, hp, if_true]; field_simp; ring
      · refine ⟨⌊f e2⌋, ?_⟩
        simp only [f', ht, ex, hp, if_false]; field_simp; ring
    have hsame : ∀ e ∉ F, f' e = f e := fun e he => by simp [f', hg0 e he]
    have hdiv : ∀ v, dv T src tgt f' v = dv T src tgt f v := by
      intro v
      have h1 : dv T src tgt f' v = dv T src tgt f v + dv T src tgt (fun e => t * g e) v := dv_add _ _ v
      rw [h1, dv_mul, dv_sub hFT (fun e _ he => hg0 e he), hgd]; simp
    have hlt : #{e ∈ T | ¬ IsInt (f' e)} < n := by
      rw [← hn]
      apply card_lt_card
      refine (ssubset_iff_of_subset ?_).2 ⟨e2, (mem_filter.1 he2).1, by simp [hf2]⟩
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      by_contra h3
      rw [hsame e h3] at h2
      exact h3 (mem_filter.2 ⟨h1, h2⟩)
    obtain ⟨k, hk1, hk2⟩ := ih _ hlt f' rfl (fun v => hdiv v ▸ hd v) (by
      intro e he
      by_cases heF : e ∈ F
      · have h1 := hin e heF
        have h2 := hb e he
        have h3 : (lo e : ℝ) ≤ ⌊f e⌋ := by exact_mod_cast Int.le_floor.2 h2.1
        have h4 : (⌈f e⌉ : ℝ) ≤ hi e := by exact_mod_cast Int.ceil_le.2 h2.2
        exact ⟨h3.trans h1.1, h1.2.trans h4⟩
      · rw [hsame e heF]; exact hb e he)
    exact ⟨k, hk1, fun v => (hk2 v).trans (hdiv v)⟩
  · have hint : ∀ e ∈ T, IsInt (f e) := fun e he => by
      by_contra h; exact hne ⟨e, mem_filter.2 ⟨he, h⟩⟩
    choose! k hk using hint
    refine ⟨k, fun e he => ?_, fun v => ?_⟩
    · have := hb e he
      rw [← hk e he] at this
      exact_mod_cast this
    · rw [← dv_cast]; exact dv_congr hk v

/-- **Lemma D.6(1)** (line 3170). A real flow on a finite graph with integer divergences can be rounded to
an integer flow with the same divergences, each value the floor or the ceiling. (Any orientation; loops and
multiple edges allowed. On an edge outside `T` nothing is claimed.) -/
theorem D_6_1 (T : Finset E) (src tgt : E → V) (f : E → ℝ) (hd : ∀ v, IsInt (dv T src tgt f v)) :
    ∃ g : E → ℤ, (∀ e ∈ T, g e = ⌊f e⌋ ∨ g e = ⌈f e⌉) ∧
      ∀ v, ((dv T src tgt g v : ℤ) : ℝ) = dv T src tgt f v := by
  obtain ⟨g, h1, h2⟩ := integer_flow_bounds T src tgt (fun e => ⌊f e⌋) (fun e => ⌈f e⌉) _ f rfl hd
    fun e _ => ⟨Int.floor_le _, Int.le_ceil _⟩
  refine ⟨g, fun e he => ?_, h2⟩
  have := h1 e he
  have := Int.ceil_le_floor_add_one (f e)
  simp only at *; omega

theorem abs_sub_le_one_of_floor_or_ceil {x : ℝ} {n : ℤ} (h : n = ⌊x⌋ ∨ n = ⌈x⌉) : |(n : ℝ) - x| ≤ 1 := by
  rw [abs_le]
  rcases h with rfl | rfl
  · constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  · constructor <;> linarith [Int.le_ceil x, Int.ceil_lt_add_one x]

/-! ## D.6(2): spanning trees -/

/-- one step along an edge of `T`, in either direction -/
def Step (T : Finset E) (src tgt : E → V) (u v : V) : Prop :=
  ∃ e ∈ T, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)

/-- `(S,T)` is a connected graph: nonempty, edges have their ends in `S`, any two vertices are joined. -/
structure Conn (S : Finset V) (T : Finset E) (src tgt : E → V) : Prop where
  ne : S.Nonempty
  hs : ∀ e ∈ T, src e ∈ S
  ht : ∀ e ∈ T, tgt e ∈ S
  path : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (Step T src tgt) u v

theorem exists_cut_edge {S W : Finset V} {T : Finset E} {src tgt : E → V} (h : Conn S T src tgt)
    (hW : W ⊆ S) (hne : W.Nonempty) (hW' : W ≠ S) :
    ∃ e ∈ T, (src e ∈ W ∧ tgt e ∉ W) ∨ (src e ∉ W ∧ tgt e ∈ W) := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv, hvW⟩ := exists_of_ssubset (hW.ssubset_of_ne hW')
  have hp := h.path u (hW hu) v hv
  by_contra hcon
  push_neg at hcon
  have : ∀ x, Relation.ReflTransGen (Step T src tgt) u x → x ∈ W := by
    intro x hx
    induction hx with
    | refl => exact hu
    | tail _ hs ih =>
      obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hs
      · by_contra hc; exact hc (h2 ▸ (hcon e he).1 (h1 ▸ ih))
      · by_contra hc
        exact (hcon e he).2 (h1 ▸ hc) (h2 ▸ ih)
  exact hvW (this v hp)

/-- The tree solution: `T'` is a tree on `W` (`|T'|+1=|W|`), and for every abelian group the demands `d`
with zero sum are met by the flow equal, on the edge `e`, to `±` the sum of the demands of the branch `B e`. -/
def TreeFlow (W : Finset V) (T' : Finset E) (src tgt : E → V) (B : E → Finset V) (sg : E → Bool) : Prop :=
  #T' + 1 = #W ∧ (∀ e ∈ T', src e ∈ W ∧ tgt e ∈ W ∧ B e ⊆ W) ∧
  ∀ (A : Type) [AddCommGroup A] (d : V → A), ∑ v ∈ W, d v = 0 →
    ∀ v ∈ W, dv T' src tgt (fun e => if sg e then ∑ u ∈ B e, d u else - ∑ u ∈ B e, d u) v = d v

theorem grow {S : Finset V} {T : Finset E} {src tgt : E → V} (h : Conn S T src tgt) :
    ∀ n, 1 ≤ n → n ≤ #S → ∃ W ⊆ S, #W = n ∧ ∃ T' ⊆ T, ∃ B sg, TreeFlow W T' src tgt B sg := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨r, hr⟩ := h.ne
    refine ⟨{r}, by simpa using hr, by simp, ∅, by simp, fun _ => ∅, fun _ => true, by simp, by simp, ?_⟩
    intro A _ d hd v hv
    simp only [mem_singleton] at hv
    simp only [sum_singleton] at hd
    simp [dv, hv, hd]
  | succ n hn ih =>
    intro hle
    obtain ⟨W, hWS, hcard, T', hT', B, sg, h1, h2, h3⟩ := ih (by omega)
    have hWne : W.Nonempty := card_pos.1 (by omega)
    obtain ⟨e, he, hcut⟩ := exists_cut_edge h hWS hWne (by rintro rfl; omega)
    -- `x` the new vertex, `y` the old end
    obtain ⟨x, y, hx, hy, hxS, b, hb⟩ : ∃ x y, x ∉ W ∧ y ∈ W ∧ x ∈ S ∧ ∃ b : Bool,
        if b then src e = x ∧ tgt e = y else src e = y ∧ tgt e = x := by
      rcases hcut with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨tgt e, src e, b, a, h.ht e he, false, by simp⟩
      · exact ⟨src e, tgt e, a, b, h.hs e he, true, by simp⟩
    have heT' : e ∉ T' := by
      intro hc
      have := h2 e hc
      cases b <;> simp at hb
      · exact hx (hb.2 ▸ this.2.1)
      · exact hx (hb.1 ▸ this.1)
    have hxy : x ≠ y := by rintro rfl; exact hx hy
    refine ⟨insert x W, insert_subset hxS hWS, by rw [card_insert_of_notMem hx, hcard], insert e T',
      insert_subset he hT', fun e' => if e' = e then {x} else if y ∈ B e' then insert x (B e') else B e',
      fun e' => if e' = e then b else sg e', ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hx, card_insert_of_notMem heT']; omega
    · intro e' he'
      rcases mem_insert.1 he' with rfl | he''
      · cases b <;> simp at hb <;> simp [hb.1, hb.2, hy]
      · have := h2 e' he''
        have hne : e' ≠ e := by rintro rfl; exact heT' he''
        refine ⟨mem_insert_of_mem this.1, mem_insert_of_mem this.2.1, ?_⟩
        simp only [hne, if_false]
        split
        · exact insert_subset_insert _ this.2.2
        · exact this.2.2.trans (subset_insert _ _)
    · intro A _ d hd v hv
      rw [sum_insert hx] at hd
      -- shifted demand
      let d' : V → A := fun u => if u = y then d y + d x else d u
      have hd' : ∑ u ∈ W, d' u = 0 := by
        rw [← add_sum_erase _ _ hy]
        have : ∑ u ∈ W.erase y, d' u = ∑ u ∈ W.erase y, d u :=
          sum_congr rfl fun u hu => by simp [d', (mem_erase.1 hu).1]
        rw [this]
        rw [← add_sum_erase _ _ hy] at hd
        simp only [d', if_true]
        rw [← hd]; abel
      have hB : ∀ e' ∈ T', ∑ u ∈ (if y ∈ B e' then insert x (B e') else B e'), d u = ∑ u ∈ B e', d' u := by
        intro e' he'
        have hxB : x ∉ B e' := fun hc => hx ((h2 e' he').2.2 hc)
        split
        · next hyB =>
          rw [sum_insert hxB, ← add_sum_erase _ _ hyB, ← add_sum_erase _ _ hyB]
          have : ∑ u ∈ (B e').erase y, d' u = ∑ u ∈ (B e').erase y, d u :=
            sum_congr rfl fun u hu => by simp [d', (mem_erase.1 hu).1]
          rw [this]; simp only [d', if_true]; abel
        · next hyB =>
          refine sum_congr rfl fun u hu => ?_
          have : u ≠ y := by rintro rfl; exact hyB hu
          simp [d', this]
      have h4 := h3 A d' hd'
      -- divergence over `insert e T'`
      have hdv : ∀ (f : E → A) (w : V), dv (insert e T') src tgt f w =
          (if src e = w then f e else 0) - (if tgt e = w then f e else 0) + dv T' src tgt f w := by
        intro f w
        simp only [dv, filter_insert]
        split <;> split <;> simp [heT', sum_insert] <;> abel
      rw [hdv]
      have hcongr : dv T' src tgt (fun e' => if (if e' = e then b else sg e') = true then
            ∑ u ∈ (if e' = e then {x} else if y ∈ B e' then insert x (B e') else B e'), d u
          else - ∑ u ∈ (if e' = e then {x} else if y ∈ B e' then insert x (B e') else B e'), d u) v =
          dv T' src tgt (fun e => if sg e then ∑ u ∈ B e, d' u else - ∑ u ∈ B e, d' u) v := by
        refine dv_congr (fun e' he' => ?_) v
        have hne : e' ≠ e := by rintro rfl; exact heT' he'
        simp only [hne, if_false]
        rw [hB e' he']
      rw [hcongr]
      simp only [if_true, sum_singleton]
      rcases mem_insert.1 hv with rfl | hvW
      · have h0 : dv T' src tgt (fun e => if sg e then ∑ u ∈ B e, d' u else - ∑ u ∈ B e, d' u) v = 0 := by
          have q1 : ({e ∈ T' | src e = v} : Finset E) = ∅ :=
            filter_eq_empty_iff.2 fun e' he' hc => hx (hc ▸ (h2 e' he').1)
          have q2 : ({e ∈ T' | tgt e = v} : Finset E) = ∅ :=
            filter_eq_empty_iff.2 fun e' he' hc => hx (hc ▸ (h2 e' he').2.1)
          simp [dv, q1, q2]
        rw [h0]
        cases b <;> simp at hb <;> simp [hb.1, hb.2, hxy, hxy.symm]
      · rw [h4 v hvW]
        have hvx : x ≠ v := by rintro rfl; exact hx hvW
        by_cases hvy : v = y
        · subst hvy
          cases b <;> simp at hb <;> simp [hb.1, hb.2, hvx, d']
        · cases b <;> simp at hb <;> simp [hb.1, hb.2, hvx, Ne.symm hvy, d', hvy]

/-- **Spanning tree with branch sums** (the content of the proof of D.6(2)). -/
theorem spanning_tree {S : Finset V} {T : Finset E} {src tgt : E → V} (h : Conn S T src tgt) :
    ∃ T' ⊆ T, ∃ B sg, TreeFlow S T' src tgt B sg := by
  obtain ⟨W, hW, hc, T', hT', B, sg, ht⟩ := grow h #S (card_pos.2 h.ne) le_rfl
  obtain rfl := eq_of_subset_of_card_le hW hc.ge
  exact ⟨T', hT', B, sg, ht⟩

/-- **Lemma D.6(2)** (line 3171). On a connected graph parity demands with even sum are met by bits on the
edges of a spanning tree `T'` (chosen before the demands): `|T'| + 1 = |S|`, and at each vertex the bits of
the tree edges ending there add up to the demand. -/
theorem D_6_2 {S : Finset V} {T : Finset E} {src tgt : E → V} (h : Conn S T src tgt) :
    ∃ T' ⊆ T, #T' + 1 = #S ∧ ∀ d : V → ZMod 2, ∑ v ∈ S, d v = 0 → ∃ b : E → ZMod 2,
      (∀ e ∉ T', b e = 0) ∧
      ∀ v ∈ S, ∑ e ∈ T with src e = v, b e + ∑ e ∈ T with tgt e = v, b e = d v := by
  obtain ⟨T', hT', B, sg, h1, _, h3⟩ := spanning_tree h
  refine ⟨T', hT', h1, fun d hd => ?_⟩
  let b : E → ZMod 2 := fun e => if e ∈ T' then (if sg e then ∑ u ∈ B e, d u else - ∑ u ∈ B e, d u) else 0
  have hb : ∀ e ∉ T', b e = 0 := fun e he => by simp [b, he]
  refine ⟨b, hb, fun v hv => ?_⟩
  have h4 : dv T src tgt b v = d v := by
    rw [dv_sub hT' (fun e _ he => hb e he), ← h3 (ZMod 2) d hd v hv]
    exact dv_congr (fun e he => by simp [b, he]) v
  have h5 : ∀ a b : ZMod 2, a + b = a - b := by decide
  rw [← h4, dv, h5]

/-- Real demands on a connected graph: a correcting flow on a spanning tree, each value bounded by the sum of
the absolute demands. This is the quantitative form used at lines 3429 and 3448. -/
theorem tree_correction {S : Finset V} {T : Finset E} {src tgt : E → V} (h : Conn S T src tgt)
    (d : V → ℝ) (hd : ∑ v ∈ S, d v = 0) :
    ∃ t : E → ℝ, (∀ v ∈ S, dv T src tgt t v = d v) ∧ ∀ e, |t e| ≤ ∑ v ∈ S, |d v| := by
  obtain ⟨T', hT', B, sg, h1, h2, h3⟩ := spanning_tree h
  let t : E → ℝ := fun e => if e ∈ T' then (if sg e then ∑ u ∈ B e, d u else - ∑ u ∈ B e, d u) else 0
  have ht : ∀ e ∉ T', t e = 0 := fun e he => by simp [t, he]
  refine ⟨t, fun v hv => ?_, fun e => ?_⟩
  · rw [dv_sub hT' (fun e _ he => ht e he), ← h3 ℝ d hd v hv]
    exact dv_congr (fun e he => by simp [t, he]) v
  · have h0 : 0 ≤ ∑ v ∈ S, |d v| := sum_nonneg fun _ _ => abs_nonneg _
    by_cases he : e ∈ T'
    · have : |t e| = |∑ u ∈ B e, d u| := by
        simp only [t, he, if_true]; split <;> simp
      rw [this]
      exact (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum_of_subset_of_nonneg (h2 e he).2.2 fun _ _ _ => abs_nonneg _)
    · rw [ht e he, abs_zero]; exact h0

/-! ## D.6(3): splitting -/

/-- Rounding finitely many reals with integer sum to floors or ceilings, sum preserved. -/
theorem round_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (N : ℤ) (h : ∑ i ∈ s, x i = N) :
    ∃ n : ι → ℤ, (∀ i ∈ s, n i = ⌊x i⌋ ∨ n i = ⌈x i⌉) ∧ ∑ i ∈ s, n i = N := by
  obtain ⟨g, h1, h2⟩ := D_6_1 s (fun _ => true) (fun _ => false) x (by
    intro v; cases v
    · refine ⟨-N, ?_⟩; simp [dv, h]
    · exact ⟨N, by simp [dv, h]⟩)
  refine ⟨g, h1, ?_⟩
  have := h2 true
  simp only [dv, filter_true, Bool.false_eq_true, Bool.true_eq_false, filter_false, sum_empty, sub_zero, h] at this
  exact_mod_cast this

/-- **Lemma D.6(3), one step** (line 3172). `act c`, `ref c` are the areas of the four children. -/
theorem D_6_3_step (ν v E₀ : ℝ) (act ref : Fin 4 → ℝ) (N : ℤ)
    (hN : (N : ℝ) = ν * ∑ c, act c + v * ∑ c, ref c + E₀) :
    ∃ n : Fin 4 → ℤ, ∑ c, n c = N ∧
      (∀ c, n c = ⌊ν * act c + v * ref c + E₀ / 4⌋ ∨ n c = ⌈ν * act c + v * ref c + E₀ / 4⌉) ∧
      ∀ c, |(n c : ℝ) - ν * act c - v * ref c| ≤ 1 + |E₀| / 4 := by
  obtain ⟨n, h1, h2⟩ := round_sum univ (fun c => ν * act c + v * ref c + E₀ / 4) N (by
    rw [hN]; simp only [Fin.sum_univ_four]; ring)
  refine ⟨n, h2, fun c => h1 c (mem_univ c), fun c => ?_⟩
  have h3 := abs_sub_le_one_of_floor_or_ceil (h1 c (mem_univ c))
  have h4 : |E₀ / 4| = |E₀| / 4 := by rw [abs_div]; norm_num
  calc |(n c : ℝ) - ν * act c - v * ref c|
      = |((n c : ℝ) - (ν * act c + v * ref c + E₀ / 4)) + E₀ / 4| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by rw [h4]; linarith)

/-- index of a child: `c = (a,b)`, two bits -/
def kid (k : ℕ × ℕ) (c : Fin 4) : ℕ × ℕ := (2 * k.1 + c.val / 2, 2 * k.2 + c.val % 2)

/-- **Lemma D.6(3), iterated down the whole hierarchy.** Tiles of level `j` are pairs of indices. `act`, `ref`
are any additive areas. From a root total with discrepancy at most `4` one gets integer totals on all tiles,
additive over children, with discrepancy at most `2` at every level `j ≥ 1`. -/
theorem D_6_3 (ν v : ℝ) (act ref : ℕ → ℕ × ℕ → ℝ)
    (hact : ∀ j k, act j k = ∑ c, act (j + 1) (kid k c)) (href : ∀ j k, ref j k = ∑ c, ref (j + 1) (kid k c))
    (N₀ : ℤ) (h₀ : |(N₀ : ℝ) - ν * act 0 (0, 0) - v * ref 0 (0, 0)| ≤ 4) :
    ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = N₀ ∧ (∀ j k, N j k = ∑ c, N (j + 1) (kid k c)) ∧
      ∀ j k, 1 ≤ j → k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - ν * act j k - v * ref j k| ≤ 2 := by
  -- a splitting function
  have step : ∀ (j : ℕ) (k : ℕ × ℕ) (M : ℤ), ∃ n : Fin 4 → ℤ, ∑ c, n c = M ∧
      ∀ c, |(n c : ℝ) - ν * act (j+1) (kid k c) - v * ref (j+1) (kid k c)| ≤
        1 + |(M : ℝ) - ν * act j k - v * ref j k| / 4 := by
    intro j k M
    obtain ⟨n, h1, _, h3⟩ := D_6_3_step ν v ((M : ℝ) - ν * act j k - v * ref j k)
      (fun c => act (j+1) (kid k c)) (fun c => ref (j+1) (kid k c)) M (by rw [← hact, ← href]; ring)
    exact ⟨n, h1, h3⟩
  choose sp hsp1 hsp2 using step
  let bit : ℕ × ℕ → Fin 4 := fun k => ⟨2 * (k.1 % 2) + k.2 % 2, by omega⟩
  let N : ℕ → ℕ × ℕ → ℤ := fun j => Nat.rec (fun _ => N₀) (fun j r k => sp j (k.1/2, k.2/2) (r (k.1/2, k.2/2)) (bit k)) j
  have hNs : ∀ j k, N (j+1) k = sp j (k.1/2, k.2/2) (N j (k.1/2, k.2/2)) (bit k) := fun _ _ => rfl
  have hkid : ∀ k c, ((kid k c).1 / 2, (kid k c).2 / 2) = k ∧ bit (kid k c) = c := by
    rintro ⟨a, b⟩ ⟨c, hc⟩
    simp only [kid, bit, Prod.mk.injEq, Fin.mk.injEq]; omega
  refine ⟨N, rfl, fun j k => ?_, fun j k hj => ?_⟩
  · rw [← hsp1 j k (N j k)]
    refine sum_congr rfl fun c _ => ?_
    rw [hNs, (hkid k c).1, (hkid k c).2]
  · have hk : ∀ k : ℕ × ℕ, kid (k.1/2, k.2/2) (bit k) = k := by
      rintro ⟨a, b⟩; simp only [kid, bit, Prod.mk.injEq]; omega
    let R : ℕ → ℕ × ℕ → ℝ := fun j k => abs ((Int.cast (N j k) : ℝ) - ν * act j k - v * ref j k)
    have main : ∀ (j : ℕ) (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → R j k ≤ 4 ∧ (1 ≤ j → R j k ≤ 2) := by
      intro j
      induction j with
      | zero =>
        rintro ⟨a, b⟩ h1 h2
        simp only [pow_zero, Nat.lt_one_iff] at h1 h2; subst h1; subst h2
        exact ⟨h₀, by omega⟩
      | succ j ih =>
        intro k h1 h2
        rw [pow_succ] at h1 h2
        have h3 := (ih (k.1/2, k.2/2) (by simp only; omega) (by simp only; omega)).1
        have h4 := hsp2 j (k.1/2, k.2/2) (N j (k.1/2, k.2/2)) (bit k)
        rw [← hNs, hk] at h4
        change R (j+1) k ≤ 1 + R j (k.1/2, k.2/2) / 4 at h4
        exact ⟨by linarith, fun _ => by linarith⟩
    exact fun h1 h2 => (main j k h1 h2).2 hj

#print axioms D_6_1
#print axioms D_6_2
#print axioms tree_correction
#print axioms D_6_3
end FH.Fin
