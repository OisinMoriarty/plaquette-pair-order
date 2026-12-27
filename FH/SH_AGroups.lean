/-
  Group consecutive prescribed actions at distance less than ε.
  The span in a group is less than its length times ε. At separation
  δ on each site and ε = δ/(n+1), sites in one group are distinct.
-/
import FH.T8_Stmt
noncomputable section
namespace FH.QG.SH.A
open FH FH.T8
variable {ε δ t T x y : ℝ} {g l : List Action} {G : List (List Action)} {n : ℕ}

inductive Blocks (ε T : ℝ) : ℝ → List (List Action) → Prop where
  | nil : Blocks ε T T []
  | cons {x y z : ℝ} {g : List Action} {G : List (List Action)}
      (le : x ≤ y) (ran : ∀ a ∈ g, x ≤ a.t ∧ a.t ≤ y)
      (span : y - x < ε * g.length) (sep : y + ε ≤ z) (tail : Blocks ε T z G) :
      Blocks ε T x (g :: G)

theorem Blocks.gaps (h : Blocks ε T x G) (ht : t + ε ≤ x) :
    T8.gaps ε t T G := by
  induction h generalizing t with
  | nil => exact ht
  | cons hl hr _ hs _ ih =>
    exact ⟨_,ht.trans hl,fun a ha => ⟨ht.trans (hr a ha).1,(hr a ha).2⟩, ih hs⟩

theorem Blocks.short (h : Blocks ε T x G) (hg : g ∈ G) (a b : Action) (ha : a ∈ g) (hb : b ∈ g) :
    |a.t - b.t| < ε * g.length := by
  induction h with
  | nil => contradiction
  | cons _ hr hw _ _ ih =>
    rcases List.mem_cons.1 hg with rfl | hg
    · exact abs_lt.2 ⟨by linarith [(hr a ha).1,(hr b hb).2],by linarith [(hr a ha).2,(hr b hb).1]⟩
    exact ih hg

theorem Blocks.length (h : Blocks ε T x G) : G.length ≤ G.flatten.length := by
  induction h with
  | nil => simp
  | @cons _ _ _ g _ hl hr hw hs _ ih =>
    have hp : 0 < g.length := by
      by_contra! h
      rw [show g.length = 0 by omega,Nat.cast_zero,mul_zero] at hw
      linarith
    rw [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem Blocks.prepend (h : Blocks ε T x G) (hε : 0 < ε)
    (a : Action) (ha : a.t ≤ x) (ht : a.t + ε ≤ T) :
    ∃ H, H.flatten = a :: G.flatten ∧ Blocks ε T a.t H := by
  rcases le_or_gt (a.t + ε) x with hs | hs
  · refine ⟨[a]::G, rfl, .cons (y := a.t) le_rfl ?_ ?_ hs h⟩
    · simp
    · simpa using hε
  cases h with
  | nil => exact (not_lt.mpr ht hs).elim
  | @cons x y z g G hl hr hw hz hh =>
    refine ⟨(a::g)::G, rfl, .cons (ha.trans hl) ?_ ?_ hz hh⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨le_rfl,ha.trans hl⟩
      exact ⟨ha.trans (hr b hb).1,(hr b hb).2⟩
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem blocks (hε : 0 < ε) (hs : l.Pairwise fun a b => a.t ≤ b.t)
    (ht : ∀ a ∈ l, a.t + ε ≤ T) :
    ∃ G x, G.flatten = l ∧ Blocks ε T x G ∧ (x = T ∨ ∃ a ∈ l, x = a.t) := by
  induction l with
  | nil => exact ⟨[],T,rfl,.nil,Or.inl rfl⟩
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.1 hs
    obtain ⟨G,x,he,hg,hx⟩ := ih hb (fun b h => ht b (List.mem_cons_of_mem _ h))
    have ht' := ht a (List.mem_cons_self ..)
    have hax : a.t ≤ x := by
      rcases hx with rfl | ⟨b,hb,rfl⟩
      · linarith
      exact ha b hb
    obtain ⟨H,he',hh⟩ := hg.prepend hε a hax ht'
    exact ⟨H,a.t,by rw [he',he],hh,Or.inr ⟨a,List.mem_cons_self ..,rfl⟩⟩

def stepGap (δ : ℝ) (n : ℕ) := δ / (n + 1)
theorem stepGap_pos (hδ : 0 < δ) (n : ℕ) : 0 < stepGap δ n :=
  div_pos hδ (by positivity)
theorem stepGap_le (hδ : 0 < δ) (n : ℕ) : stepGap δ n ≤ δ :=
  div_le_self hδ.le (by simp)

theorem groups (hδ : 0 < δ) (hn : l.length ≤ n)
    (ht : t + δ ≤ T) (hr : ∀ a ∈ l, t + δ ≤ a.t ∧ a.t + δ ≤ T)
    (hd : l.Pairwise fun a b => a.u.x = b.u.x → δ ≤ |a.t-b.t|) :
    ∃ G : List (List Action), G.flatten.Perm l ∧ G.length ≤ n ∧
      T8.gaps (stepGap δ n) t T G ∧ ∀ g ∈ G, g.Pairwise fun a b => a.u.x ≠ b.u.x := by
  let cmp (a b : Action) := decide (a.t ≤ b.t)
  let s := l.mergeSort cmp
  have hp : s.Perm l := List.mergeSort_perm _ _
  have hs : s.Pairwise fun a b => a.t ≤ b.t := by
    refine (List.sorted_mergeSort (le := cmp) ?_ ?_ l).imp (fun h => of_decide_eq_true h)
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    intro a b
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hε := stepGap_pos hδ n
  have he := stepGap_le hδ n
  obtain ⟨G,x,hG,hb,hx⟩ := blocks hε hs (T := T) (fun a ha => by
    linarith only [he,(hr a (hp.mem_iff.1 ha)).2])
  have p : G.flatten.Perm l := hG.symm ▸ hp
  have len : G.flatten.length ≤ n := p.length_eq.trans_le hn
  refine ⟨G,p,hb.length.trans len,hb.gaps ?_,fun g hg => ?_⟩
  · rcases hx with rfl | ⟨a,ha,rfl⟩
    · linarith
    linarith only [he,(hr a (hp.mem_iff.1 ha)).1]
  have hsub := List.sublist_flatten_of_mem hg
  have hlen : (g.length:ℝ) ≤ n := by exact_mod_cast hsub.length_le.trans len
  have hw : stepGap δ n * g.length ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (show (g.length:ℝ) ≤ n + 1 by linarith) hε.le).trans ?_
    rw [stepGap,div_mul_cancel₀ _ (by positivity)]
  have hd' : G.flatten.Pairwise fun a b => a.u.x = b.u.x → δ ≤ |a.t-b.t| := by
    refine (p.pairwise_iff ?_).2 hd
    intro a b h he
    rw [abs_sub_comm]
    exact h he.symm
  exact (hd'.sublist hsub).imp_of_mem fun ha hb' h e =>
    not_lt.mpr (h e) ((hb.short hg _ _ ha hb').trans_le hw)

#print axioms groups
end FH.QG.SH.A

