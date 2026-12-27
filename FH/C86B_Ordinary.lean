/-
H.8. Ordinary moves in the actual pmC history. The spatial site of HI.Link
is in ZMod, the path site is in Fin. The direction bit of HI.Link is the
negation of the horizontal bit of FreeEvent. Positive current is arrival.
-/
import FH.C86B_Kernel
import FH.Sanity
import FH.PA_Vac

open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.C86B
open Classical

variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {ω : Hs d} {e : ExB d J}
  {G : Finset (MkB d J)} {P : Params}

/-- The bond current of a successful move. Marks are accounted for separately. -/
def move : Ac d → HI.Link d → ℝ
  | .inl ⟨.move x h a _ a' _,_⟩, i =>
      if i = ((vP d).symm (tp d x), !h) then ((a.n - a'.n : ℤ) : ℝ) else 0
  | _, _ => 0

lemma jump_move (h₂ : 2 ≤ d) (i : HI.Link d) (a b a' b' : Letter)
    (h : ie (.inl (i,a,b,a',b') : PA.Ix d) ∈ evo d) (x : HI.Site d) :
    R6.dA (.inl ⟨_,h⟩ : Ac d) (vP d x) =
      (if x = i.snd then a.n - a'.n else 0) -
      (if x = i.fst then a.n - a'.n else 0) := by
  have m : ordMove a b a' b' = true := (evo_mem.1 h).2
  have hc := (ordMove_conserves _ _ _ _ m).1
  have hn : tp d (nbr (PA.pt (vP d i.fst)) (!i.2)) = vP d i.snd :=
    pt_inj (by rw [pt_tp]; exact redT_nbr h₂ i)
  have ne := fs_ne2 h₂ i
  unfold R6.dA tu
  simp only [uo, ie, FreeEvent.units, List.map_cons, List.map_nil, tp_pt, hn]
  by_cases hx : i.fst = x
  · subst x
    simp [ne]
  by_cases hy : i.snd = x
  · subst x
    simp [ne, ne.symm]
    omega
  · simp [hx, hy, Ne.symm hx, Ne.symm hy]

lemma current_move (i : HI.Link d) (a b a' b' : Letter)
    (h : ie (.inl (i,a,b,a',b') : PA.Ix d) ∈ evo d) (j : HI.Link d) :
    move (.inl ⟨_,h⟩ : Ac d) j =
      if j = i then ((a.n - a'.n : ℤ) : ℝ) else 0 := by
  simp [move, ie, tp_pt, HI.Link.fst]

lemma move_mass (a : Ac d) : ∑ i, |move a i| ≤ 1 := by
  rcases a with ⟨a,ha⟩ | a
  · have hh := ha
    rw [evo_ix] at hh
    obtain ⟨r,_,hr⟩ := Finset.mem_image.1 hh
    subst a
    rcases r with ⟨i,a,b,a',b'⟩ | ⟨x,a,a'⟩
    · have m : ordMove a b a' b' = true := (evo_mem.1 ha).2
      have h : |((a.n - a'.n : ℤ) : ℝ)| = 1 := by
        rw [Int.cast_sub, abs_sub_comm, ← Int.cast_sub]
        rcases (ordMove_conserves _ _ _ _ m).2.2 with h | h <;> norm_num [h]
      rw [Int.cast_sub] at h
      simp [current_move, apply_ite abs, h]
    · simp [move, ie]
  · simp [move]

/-- The marked part is the proxy jump, with no bond attributed to the single
unit. Only the complete vertex will receive a marked current. -/
theorem action_row (h₂ : 2 ≤ d) (a : Ac d) (hg : gd a) (hn : am P 0 a ≠ 0)
    (g : HI.Site d → ℝ) :
    ∑ x, g x * (R6.dA a (vP d x) : ℝ) =
      (∑ i : HI.Link d, (g i.snd - g i.fst) * move a i) +
      ∑ x, g x * (if isMk a then (R6.dA a (vP d x) : ℝ) else 0) := by
  rcases a with ⟨a,ha⟩ | a
  · have hh := ha
    rw [evo_ix] at hh
    obtain ⟨r,_,hr⟩ := Finset.mem_image.1 hh
    subst a
    rcases r with ⟨i,a,b,a',b'⟩ | ⟨x,a,a'⟩
    · simp only [jump_move h₂ i a b a' b' ha, current_move i a b a' b' ha, isMk,
        Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero, add_zero]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    · simp [am, ie, amplitude] at hn
  · obtain ⟨x,p,q,s,rfl⟩ := hg
    simp [move,isMk]

omit [NeZero J] in
/-- A row identity on any selection of live events. -/
theorem selection_row (h₂ : 2 ≤ d) (hc : Can J ω) (S : Fin ω.1.1 → Prop)
    [DecidablePred S] (hn : ∀ i, S i → am P 0 (ω.1.2.2 i) ≠ 0) (g : HI.Site d → ℝ) :
    (∑ x, g x * ∑ i, if S i then (dnx ω (vP d x) i : ℝ) else 0) =
      (∑ e : HI.Link d, (g e.snd - g e.fst) *
        ∑ i, if S i then move (ω.1.2.2 i) e else 0) +
      ∑ x, g x * ∑ i, if S i then
        (if isMk (ω.1.2.2 i) then (dnx ω (vP d x) i : ℝ) else 0) else 0 := by
  simp only [Finset.mul_sum, dnx_eq]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs =>
    lhs
    rw [Finset.sum_comm]
  conv_rhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : S i
  · simp only [if_pos hi]
    exact action_row h₂ _ (hc.gd i) (hn _ hi) g
  · simp [hi]

/-- The site contribution of each prescribed unit up to the sample. Station
and edge markers, including null tethers, have no matrix entry. -/
def unitTerm (x : Pl d) (u : ℝ) (z : MkB d J) : ℤ :=
  z.act.elim 0 fun a => if a.1 ≤ u then R6.dA a.2 x else 0

def markPrefix (G : Finset (MkB d J)) (x : Pl d) (u : ℝ) : ℝ :=
  ((∑ z ∈ G, unitTerm x u z : ℤ) : ℝ)

def freeC (Q : Box) (J : ℕ) (ω : Hs d) (i : HI.Link d) (u : ℝ) : ℝ :=
  ∑ k, if inA Q J (ω.2 k,ω.1.2.2 k) ∧ ω.2 k ≤ u then move (ω.1.2.2 k) i else 0

/-- The first-variation boundary for an arbitrary row and (s,t]. -/
def wallTerm (Q : Box) (e : ExB d J) (g : HI.Site d → ℝ) (s t : ℝ) : ℝ :=
  ∑ x, g x * (boundary Q e (vP d x) t - boundary Q e (vP d x) s)

lemma On.markPrefix_eq (h : On P Q G e ω) (x : Pl d) (u : ℝ) :
    markPrefix G x u =
      ∑ i, if inA Q J (ω.2 i,ω.1.2.2 i) ∧ ω.2 i ≤ u then
        (if isMk (ω.1.2.2 i) then (dnx ω x i : ℝ) else 0) else 0 := by
  let f : ℝ × Ac d → ℤ := fun a => if a.1 ≤ u then R6.dA a.2 x else 0
  have he := (h.units.map f).sum_eq
  rw [sum_acs, unB_sum] at he
  unfold markPrefix unitTerm
  rw [← he, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f, Bool.and_eq_true, decide_eq_true_eq, dnx_eq]
  by_cases hi : inA Q J (ω.2 i,ω.1.2.2 i) <;> by_cases hj : ω.2 i ≤ u <;>
    by_cases hm : isMk (ω.1.2.2 i) = true <;> simp [hi,hj,hm]

/-- Row sum of the interior prefix. A mark contributes its proxy jump once. -/
theorem On.inside_row (h : On P Q G e ω) (h₂ : 2 ≤ d) (g : HI.Site d → ℝ) (u : ℝ) :
    (∑ x, g x * inside Q J ω (vP d x) u) =
      (∑ i : HI.Link d, (g i.snd - g i.fst) * freeC Q J ω i u) +
      ∑ x, g x * markPrefix G (vP d x) u := by
  simp only [h.markPrefix_eq]
  exact selection_row h₂ h.can (fun k => inA Q J (ω.2 k,ω.1.2.2 k) ∧ ω.2 k ≤ u)
    (fun i hi => h.live i hi.1) g

theorem On.proxy_row (h : On P Q G e ω) (h₂ : 2 ≤ d) (hl : Q.len < J)
    (g : HI.Site d → ℝ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ J) :
    (∑ x, g x * (proxy Q J ω (vP d x) t - proxy Q J ω (vP d x) s)) -
      (∑ i : HI.Link d, (g i.snd - g i.fst) * (freeC Q J ω i t - freeC Q J ω i s)) =
      wallTerm Q e g s t +
      ∑ x, g x * (markPrefix G (vP d x) t - markPrefix G (vP d x) s) := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ =>
    congrArg (g x * ·) (proxy_balance hl h.can h.kin h.wall (vP d x) s t hs hst ht)
  unfold wallTerm
  simp only [mul_sub, Finset.sum_sub_distrib] at he ⊢
  rw [h.inside_row h₂ g, h.inside_row h₂ g] at he
  linarith

end FH.C86B
#print axioms FH.C86B.jump_move
#print axioms FH.C86B.current_move
#print axioms FH.C86B.move_mass
#print axioms FH.C86B.action_row
#print axioms FH.C86B.selection_row
#print axioms FH.C86B.On.markPrefix_eq
#print axioms FH.C86B.On.inside_row
#print axioms FH.C86B.On.proxy_row
