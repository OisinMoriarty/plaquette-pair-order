/-
FH.W13_InReg. The probed inner weight of the torus reads the cells of its cube and is jointly measurable in the cube
and the history, for every finite probe family.
-/
import FH.W13_Weight
import FH.R6_Kq
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]

/-- products over the interior ordinary events read the cube -/
theorem prod_reads {M : Type*} [CommMonoid M] {Q : Box} {X : Finset (RC d J)} (hQ : cls' (d := d) (J := J) Q ⊆ X)
    {ω ω' : HB d J} (H : agB X ω ω') (f : ℝ × Ac d → M) (hf : ∀ a, f a ≠ 1 → inA Q J a ∧ isMk a.2 = false) :
    ∏ i, f (ω.1.2 i,ω.1.1.2.2 i) = ∏ i, f (ω'.1.2 i,ω'.1.1.2.2 i) := by
  have pr : ∀ ω : HB d J, ∏ i, f (ω.1.2 i,ω.1.1.2.2 i) = ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i,ω.1.1.2.2 i)), f a :=
    fun ω => by rw [Finset.prod_image fun i _ j _ h => FH.R5.acs_inj ω h]
  have sub : ∀ {ω ω' : HB d J}, agB X ω ω' → ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)), f a =
      ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)) ∪ Finset.univ.image (fun i => (ω'.1.2 i, ω'.1.1.2.2 i)), f a := by
    intro ω ω' H
    refine Finset.prod_subset Finset.subset_union_left fun a ha hn => ?_
    by_contra h
    obtain ⟨hi,hm⟩ := hf a h
    have ha' : a ∈ acs ω'.1 := by
      rcases Finset.mem_union.1 ha with h | h
      · exact absurd h hn
      · obtain ⟨i,-,hi⟩ := Finset.mem_image.1 h; exact FH.R5.mem_acs.2 ⟨i,hi⟩
    obtain ⟨j,hj⟩ := FH.R5.mem_acs.1 ha'
    have tm := ω'.2.tm j
    rw [show ω'.1.2 j = a.1 from congrArg Prod.fst hj] at tm
    obtain ⟨u,hu⟩ : ∃ u, u ∈ uo a.2 := by
      obtain ⟨t,a⟩ := a
      cases a with
      | inl e => obtain ⟨e,he⟩ := e; cases e <;> exact ⟨_,List.mem_map_of_mem List.mem_cons_self⟩
      | inr p =>
        have g := ω'.2.gd j
        rw [show ω'.1.1.2.2 j = Sum.inr p from congrArg Prod.snd hj] at g
        obtain ⟨x,a,a',s,rfl⟩ := g
        cases hm
    obtain ⟨i,hi⟩ := FH.R5.mem_acs.1 (((H.1 u.1 a.1 tm.1 tm.2 (hQ (FH.R5.cell_in tm.1 tm.2 (hi.2 u hu) hi.1))).2 a.2 ⟨u,hu,rfl⟩).2 ha')
    exact hn (Finset.mem_image.2 ⟨i,Finset.mem_univ _,hi⟩)
  rw [pr ω, pr ω', sub H, sub (agB.symm' H), Finset.union_comm]

/-- the proxy density reads the cube on the closed time interval, the seam included -/
theorem proxy_reads {Q : Box} (hl : Q.len < J) {X : Finset (RC d J)} (hQ : cls' (d := d) (J := J) Q ⊆ X)
    {ω ω' : HB d J} (H : agB X ω ω') (x : Pl d) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ J) :
    C86B.proxy Q J ω.1 x u = C86B.proxy Q J ω'.1 x u := by
  unfold C86B.proxy
  split_ifs with h
  swap
  · rfl
  obtain ⟨hx,ht⟩ := h
  rcases h0.eq_or_lt with q | q
  · subst q
    rw [C86B.vl_zero ω.2, C86B.vl_zero ω'.2, H.2 x (hQ (cell_cl le_rfl FH.PB.dpos hx (le_of_lt ht)))]
  rcases h1.eq_or_lt with q' | q'
  · subst q'
    have h00 := (C86B.inT_J (J := J) Q).1 ht
    have a := md_pos (J := J) Q.t0
    have ev : ∀ᶠ s in 𝓝[<] (J:ℝ), md J Q.t0 < s ∧ (∀ i, ω.1.2 i < s) ∧ (∀ i, ω'.1.2 i < s) ∧ s < J := by
      refine (Ioo_mem_nhdsLT a.2 |> fun h => ?_ : ∀ᶠ s in 𝓝[<] (J:ℝ), md J Q.t0 < s).and
        ((eventually_all.2 fun i => ?_).and ((eventually_all.2 fun i => ?_).and self_mem_nhdsWithin))
      · filter_upwards [h] with s hs using hs.1
      · filter_upwards [Ioo_mem_nhdsLT (ω.2.tm i).2] with s hs using hs.1
      · filter_upwards [Ioo_mem_nhdsLT (ω'.2.tm i).2] with s hs using hs.1
    obtain ⟨s,s0,s1,s2,s3⟩ := ev.exists
    have hs0 : 0 < s := a.1.trans_lt s0
    have hT : inT Q J s := by
      rw [C86B.time_arc hl hs0.le s3.le, if_pos h00]
      exact .inl s0
    have e : ∀ γ : HB d J, (∀ i, γ.1.2 i < s) → vl γ.1 x J = vl γ.1 x s := by
      intro γ hγ
      have k : ∀ i, (γ.1.2 i ≤ (J:ℝ) ↔ γ.1.2 i ≤ s) := fun i => iff_of_true (γ.2.tm i).2.le (hγ i).le
      unfold vl
      simp only [k]
    rw [e ω s1, e ω' s2, (H.1 x s hs0 s3 (hQ (FH.R5.cell_in hs0 s3 hx hT))).1]
  · rw [(H.1 x u q q' (hQ (FH.R5.cell_in q q' hx ht))).1]

/-- the event coefficient of one named action -/
def ordA (ρ : ℝ → Ac d → E → ℂ) (Q : Box) (J : ℕ) (a : ℝ × Ac d) : E → ℂ :=
  if inA Q J a then match a.2 with | .inl v => ρ a.1 (.inl v) | .inr _ => 0 else 0

theorem event_one : eventJ 1 (0 : E → ℂ) (0 : Coord T (Pl d) E → ℂ) = 1 := by
  have h : (eventOnly 0 : Coord T (Pl d) E → ℂ) = 0 := by funext z; cases z <;> rfl
  have h2 : linear (0 : Coord T (Pl d) E → ℂ) = 0 := by
    have := linear_add (0 : Coord T (Pl d) E → ℂ) 0
    simpa using this
  unfold eventJ
  rw [h, h2]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact map_one Jet.scalar

theorem path_congr {ι : Type*} [Fintype ι] (z : ℂ) {f f' : T → Pl d → ℂ} (a : ι → ℂ) (g : ι → E → ℂ)
    (h : ∀ t x, f t x = f' t x) (p : Coord T (Pl d) E → ℂ) : pathJ z f a g p = pathJ z f' a g p := by
  rw [show f = f' from funext fun t => funext (h t)]

theorem linear_coord {Ω : Type*} [MeasurableSpace Ω] {α : Type} [Fintype α] {f : Ω → α → ℂ}
    (h : ∀ a, Measurable fun w => f w a) : Jet.Coord fun w => linear (f w) := by
  unfold linear
  refine Jet.Coord.sum _ fun i _ => Jet.Coord.sum _ fun a _ => fun u => ?_
  unfold atom
  split_ifs
  · exact h a
  · exact measurable_const

theorem proxy_six (Q : Box) (ω : Hs d) (x : Pl d) (u : ℝ) : |C86B.proxy Q J ω x u| ≤ 6 := by
  unfold C86B.proxy
  split_ifs
  · exact (let_two _).trans (by norm_num)
  · norm_num

theorem proxy_meas (c : Nm d) (x : Pl d) :
    Measurable (Function.uncurry fun (p : (Fin c.1 → ℝ) × Box) u => C86B.proxy p.2 J (⟨c,p.1⟩ : Hs d) x u) := by
  have jm : Measurable fun p : ((Fin c.1 → ℝ) × Box) × ℝ => ((vl (⟨c,p.1.1⟩ : Hs d) x p.2).n : ℝ) :=
    (measurable_of_countable (fun l : Letter => (l.n : ℝ))).comp (let_m fun l => vl_j c x (measurable_fst.comp measurable_fst) measurable_snd l)
  have mS : MeasurableSet {p : ((Fin c.1 → ℝ) × Box) × ℝ | inS p.1.2 x ∧ inT p.1.2 J p.2} :=
    mand ((measurable_snd.comp measurable_fst) (inS_q fun S => S x)) (inT_j (measurable_snd.comp measurable_fst) measurable_snd)
  exact Measurable.ite mS jm measurable_const

theorem read_meas {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) (c : Nm d) (t : T) (x : Pl d) :
    Measurable fun p : (Fin c.1 → ℝ) × Box => r.read t (C86B.proxy p.2 J (⟨c,p.1⟩ : Hs d) x) := by
  have h1 := proxy_meas (J := J) c x
  have h2 : ∀ (p : (Fin c.1 → ℝ) × Box) (u : ℝ), |C86B.proxy p.2 J (⟨c,p.1⟩ : Hs d) x u| ≤ 6 := fun p u => proxy_six _ _ _ _
  exact hp.readm _ h1 h2 t

theorem path_coord {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] {f : Ω → T → Pl d → ℂ} {g : Ω → ι → E → ℂ}
    (hf : ∀ t x, Measurable fun w => f w t x) (hg : ∀ i e, Measurable fun w => g w i e) :
    Jet.Coord fun w => pathJ (T := T) (X := Pl d) 1 (f w) (fun _ : ι => 1) (g w) 0 := by
  have a1 : Jet.Coord fun w => FH.C86Z.expJ (linear (exposure (E := E) (f w))) := by
    refine Jet.Coord.exp (linear_coord ?_)
    rintro (⟨t,x⟩ | e)
    · exact hf t x
    · exact measurable_const
  have a2 : ∀ i, Jet.Coord fun w => linear (eventOnly (T := T) (X := Pl d) (g w i)) := by
    intro i
    refine linear_coord ?_
    rintro (z | e)
    · exact measurable_const
    · exact hg i e
  have e1 : ∀ w, pathJ (T := T) (X := Pl d) 1 (f w) (fun _ : ι => 1) (g w) 0 =
      FH.C86Z.expJ (linear (exposure (E := E) (f w))) * ∏ i, (1 + linear (eventOnly (T := T) (X := Pl d) (g w i))) := by
    intro w
    have h1 : (Jet.base 1 : Jet (Coord T (Pl d) E)) = 1 := map_one Jet.scalar
    unfold pathJ FH.C86Z.weight eventJ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Complex.exp_zero, h1, one_mul]
  simp only [e1]
  exact a1.mul (Jet.Coord.prod _ fun i _ => (Jet.Coord.const 1).add (a2 i))

set_option maxHeartbeats 2000000 in
/-- **the regularity clause for the actual inner weight** -/
theorem in_reg {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) : InReg (M := pmC d J P hor) agB (inside P hor d J r ρ 0) where
  reads Q X ω ω' hQ H := by
    have h1 := prod_reads hQ H (fun a => eventJ (T := T) (X := Pl d) 1 (ordA ρ Q.1 J a) 0) (by
      intro a ha
      have hi : inA Q.1 J a := by
        by_contra h
        exact ha (by dsimp only; rw [ordA, if_neg h]; exact event_one)
      refine ⟨hi,?_⟩
      cases h : a.2 with
      | inl v => rfl
      | inr v => exact (ha (by dsimp only; rw [ordA, if_pos hi, h]; exact event_one)).elim)
    have h2 : (fun (t : T) (x : Pl d) => r.read t (C86B.proxy Q.1 J ω.1 x)) = fun t x => r.read t (C86B.proxy Q.1 J ω'.1 x) :=
      funext fun t => funext fun x => r.congr t _ _ fun u h0 h1 => proxy_reads (cb_len Q) hQ H x u h0 h1
    change pathJ 1 (fun t x => r.read t (C86B.proxy Q.1 J ω.1 x)) (fun _ => 1) (ordinary d J ρ Q.1 ω.1) 0 =
      pathJ 1 (fun t x => r.read t (C86B.proxy Q.1 J ω'.1 x)) (fun _ => 1) (ordinary d J ρ Q.1 ω'.1) 0
    rw [h2]
    unfold pathJ
    congr 2
  meas := by
    have h : Jet.Coord fun p : Hs d × Box => pathJ (T := T) (X := Pl d) 1 (fun t x => r.read t (C86B.proxy p.2 J p.1 x))
        (fun _ => 1) (ordinary d J ρ p.2 p.1) 0 := by
      intro u
      refine hs_prod fun c => ?_
      have m1 : ∀ t x, Measurable fun p : (Fin c.1 → ℝ) × Box => r.read t (C86B.proxy p.2 J (⟨c,p.1⟩ : Hs d) x) := by
        intro t x
        exact read_meas hp c t x
      have m2 : ∀ (i : Fin c.1) e, Measurable fun p : (Fin c.1 → ℝ) × Box => ordinary d J ρ p.2 (⟨c,p.1⟩ : Hs d) i e := by
        intro i e
        have h1 : ∀ p : (Fin c.1 → ℝ) × Box, ordinary d J ρ p.2 (⟨c,p.1⟩ : Hs d) i e =
            if inA p.2 J (p.1 i,c.2.2 i) then (match c.2.2 i with | .inl v => ρ (p.1 i) (.inl v) e | .inr _ => 0) else 0 := by
          intro p
          unfold ordinary
          dsimp only
          split_ifs
          · cases c.2.2 i <;> rfl
          · rfl
        simp only [h1]
        refine Measurable.ite (inA_j c i) ?_ measurable_const
        cases c.2.2 i with
        | inl v => exact (hp.ordm _ e).comp ((measurable_pi_apply i).comp measurable_fst)
        | inr v => exact measurable_const
      have k : Jet.Coord fun p : (Fin c.1 → ℝ) × Box => pathJ (T := T) (X := Pl d) 1
          (fun t x => r.read t (C86B.proxy p.2 J (⟨c,p.1⟩ : Hs d) x)) (fun _ : Fin c.1 => 1) (ordinary d J ρ p.2 (⟨c,p.1⟩ : Hs d)) 0 := by
        exact path_coord (Ω := (Fin c.1 → ℝ) × Box) (ι := Fin c.1)
          (f := fun p t x => r.read t (C86B.proxy p.2 J (⟨c,p.1⟩ : Hs d) x))
          (g := fun p => ordinary d J ρ p.2 (⟨c,p.1⟩ : Hs d)) m1 m2
      exact k u
    have k : Measurable fun p : CbB d J × HB d J => (p.2.1,p.1.1) :=
      (measurable_subtype_coe.comp measurable_snd).prodMk (measurable_subtype_coe.comp measurable_fst)
    exact Jet.Coord.via h k fun _ => rfl

#print axioms in_reg
end FH.W13.Phys
