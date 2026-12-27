/-
H.8. Recover the actual one-site units of every contributing primitive from
the filtered and oriented F0B mark list. This is pointwise, including clocks
on integer planes. The witness of a nonzero coefficient is allowed to use
an arbitrary field as in PB.Spn, so it need not be nonzero at the origin.
-/
import FH.C86B_Failed

open FH.PA FH.PB FH.HI FH.AR FH.R6
noncomputable section
namespace FH.C86B
open Classical

abbrev Piece {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
    (d J : ℕ) [NeZero d] [NeZero J] (κ : ℝ) :=
  Σ a : (F0B b ε P hor d J κ 0).ι, ((F0B b ε P hor d J κ 0).lab a).Θ₀

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {κ : ℝ}

local notation "𝐘" => Ysy b ε hor d
local notation "𝐅" => F0B b ε P hor d J κ 0

omit [NeZero J] in
lemma unitTerm_un (x : Pl d) (t : ℝ) (y : Pl d) (u : {u : ℝ // 0 < u ∧ u < J})
    (a a' : Letter) (s : ℤ) :
    unitTerm x t (.un y u a a' s) =
      if y = x ∧ u.1 ≤ t then a'.n - a.n else 0 := by
  by_cases hx : y = x <;>
    simp [unitTerm, MkB.act, R6.dA, tu, uo, hx]

variable (p : Piece b ε P hor d J κ)

abbrev config : 𝐘.Ω := p.2.1
abbrev supp : Finset (RC d J) := (𝐅.lab p.1).S
abbrev marks : Finset (MkB d J) := (𝐅.lab p.1).marks p.2
def extra : Pl d → ℝ → ℝ := failedQ b ε hor (config p)

def Visible : Prop := ∃ ω G s y, (𝐅.lab p.1).f ω G p.2 s y ≠ 0

def Deep (Q : Box) : Prop := ∀ c ∈ supp p, 0 < dep Q c

def LiveEntries : Prop := ∀ k,
    sit b (FHG.tor d) (((config p).1.2.1 k).1.mat D ε hor)
      ((config p).1.2.1 k).2.2 ((config p).1.2.1 k).2.1 ≠ 0

variable {p}

theorem Visible.data (hp : Visible p) :
    cfg b ε hor d J p.1.1 (config p) ∧ LiveEntries p := by
  obtain ⟨ω,G,s,y,h⟩ := hp
  have h : (if cfg b ε hor d J p.1.1 (config p) then
      f0 b ε P hor d J κ p.1.1 ω.1 (config p) y else 0) ≠ 0 := h
  split_ifs at h with hc
  · refine ⟨hc, fun k he => h ?_⟩
    unfold f0 swF
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [he, mul_zero, mul_zero])]
    simp
  · exact absurd rfl h

/-- The veto is recovered from the actual coefficient on the history
being integrated. In particular this conclusion needs no integral bound. -/
theorem veto_of_coeff (p : Piece b ε P hor d J κ) (ω : HB d J) (G s y)
    (h : (𝐅.lab p.1).f ω G p.2 s y ≠ 0) : veto b ε hor d J ω.1 (config p) := by
  have hf : (if cfg b ε hor d J p.1.1 (config p) then
      f0 b ε P hor d J κ p.1.1 ω.1 (config p) y else 0) ≠ 0 := h
  rw [if_pos (Visible.data (p := p) ⟨ω,G,s,y,h⟩).1] at hf
  by_contra hv
  exact hf (by unfold f0; rw [if_neg hv,mul_zero])

theorem marks_in (p : Piece b ε P hor d J κ) (z : MkB d J) (hz : z ∈ marks p) :
    z.cell ∈ supp p := F0B_inside b ε P hor d J κ 0 p.1 p.2 z hz

/-- The full support of a vertex survives filtering by the declared cells. -/
theorem Visible.unit_mem (hp : Visible p) (k : Fin (config p).1.1) (x : Pl d)
    (hx : x ∈ 𝐘.X ((config p).1.2.1 k).1) :
    unt b ε hor (J := J) (config p) hp.data.1.2.1 ⟨k,x⟩ ∈ marks p := by
  obtain ⟨_,ht,hf⟩ := hp.data.1
  refine Finset.mem_filter.2 ⟨?_, ?_⟩
  · exact (FH.PD.un_mem b ε hor J (orient p.2) x _ _ _ _).2 ⟨k,hx,rfl,rfl,rfl,rfl⟩
  · refine cell_SZ (ht.1 k).1 (ht.1 k).2 fun j hj => hf ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨k,hx,hj⟩⟩

omit [NeZero d] in
/-- A pin source carries a prescribed unit on its site. -/
lemma sourced (l : Lt (FHG.tor d)) (hs : l.src ≠ 0) (D : Local) : (l.X D).Nonempty := by
  rcases l with a | a | a | a | a | a | a | a
  all_goals first | exact absurd rfl hs | exact Finset.singleton_nonempty _

theorem Visible.sources (hp : Visible p) (hs : ∀ z ∈ marks p, z.src = 0) :
    ∀ k, ((config p).1.2.1 k).1.src = 0 := by
  intro k
  by_contra hn
  obtain ⟨x,hx⟩ := sourced _ hn D
  exact hn (hs _ (hp.unit_mem k x hx))

/-- Exactly one unit per site and vertex on its support. The orientation
bit and the station and edge marks do not alter these units. -/
theorem Visible.markPrefix_eq (hp : Visible p) (x : Pl d) (t : ℝ) :
    markPrefix (marks p) x t =
      ∑ k : Fin (config p).1.1, if (config p).2 k ≤ t then
        stepP b ε hor ((config p).1.2.1 k) x else 0 := by
  let θ := config p
  have hV := hp.data.1.1
  have hT := hp.data.1.2.1
  let f (k : Fin θ.1.1) := unt b ε hor (J := J) θ hT ⟨k,x⟩
  let S := Finset.univ.filter fun k : Fin θ.1.1 => x ∈ 𝐘.X (θ.1.2.1 k).1
  have hf : Function.Injective f := by
    intro i j h
    unfold f unt at h
    simp only [MkB.un.injEq, Subtype.mk.injEq] at h
    exact hT.2.injective h.2.1
  have hsub : S.image f ⊆ marks p := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.1 hz
    exact hp.unit_mem k x (Finset.mem_filter.1 hk).2
  have hout : ∀ z ∈ marks p, z ∉ S.image f → unitTerm x t z = 0 := by
    intro z hz hn
    cases z with
    | ed _ _ _ => rfl
    | ps _ _ => rfl
    | un y u a a' s =>
      rw [unitTerm_un]
      by_cases hy : y = x
      swap
      · exact if_neg fun h => hy h.1
      subst y
      have hm := (Finset.mem_filter.1 hz).1
      obtain ⟨k,hx,ht,rfl,rfl,rfl⟩ :=
        (FH.PD.un_mem b ε hor J (orient p.2) x u a a' s).1 hm
      exfalso
      refine hn (Finset.mem_image.2 ⟨k,Finset.mem_filter.2 ⟨Finset.mem_univ _,hx⟩,?_⟩)
      unfold f unt
      rw [MkB.un.injEq]
      exact ⟨rfl,Subtype.ext ht.symm,rfl,rfl,rfl⟩
  unfold markPrefix
  rw [← Finset.sum_subset hsub hout, Finset.sum_image hf.injOn]
  unfold S
  rw [Finset.sum_filter, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hx : x ∈ 𝐘.X (θ.1.2.1 k).1
  · rw [if_pos hx]
    unfold f unt
    rw [unitTerm_un]
    simp [θ,stepP]
  · rw [if_neg hx]
    have ho := hV.off k x hx
    simp [stepP,ho.1,ho.2]

theorem Visible.extra_off (hp : Visible p) {Q : Box} (hd : Deep p Q)
    (x : Pl d) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ J)
    (hx : ¬ (inS Q x ∧ inT Q J t)) : extra p x t = 0 := by
  have hn : stt (config p) t x = none := by
    by_contra hf
    exact hx (failed_inside b ε hor hp.data.1 hd ht ht' hf)
  simp [extra,failedQ,hn,residual]

end FH.C86B
#print axioms FH.C86B.unitTerm_un
#print axioms FH.C86B.Visible.data
#print axioms FH.C86B.veto_of_coeff
#print axioms FH.C86B.marks_in
#print axioms FH.C86B.Visible.unit_mem
#print axioms FH.C86B.sourced
#print axioms FH.C86B.Visible.sources
#print axioms FH.C86B.Visible.markPrefix_eq
#print axioms FH.C86B.Visible.extra_off
