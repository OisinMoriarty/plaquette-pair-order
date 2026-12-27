/-
FH.W13_Weight. The probed inner weight of the actual kernel has the load `C (1 + r³ + K + k)`. C depends on the
geometric constant of the cells and on the norm of the probes only.
-/
import FH.W13_Steps
import FH.W13_Interface
import FH.Clip_Bare
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical
open FH.W13.Slot (vacant)

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]

theorem let_two (a : Letter) : |((a.n : ℤ) : ℝ)| ≤ 2 := by cases a <;> norm_num [Letter.n]

theorem cellR_site (p : Pl d × ℝ) : (cellR p : RC d J).1.1 = p.1 := by
  unfold cellR
  split_ifs <;> rfl

/-- the pairs (site, integer time) inside a cube are cells of it -/
theorem grid_count (Q : Box) : ∑ x ∈ bs Q d, ∑ k ∈ Finset.range J, (if inT Q J (k:ℝ) then (1:ℝ) else 0) ≤
    ((cls' (d := d) (J := J) Q).card : ℝ) := by
  rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun p : Pl d × ℕ => cellR (p.1,(p.2:ℝ))) (fun p hp => ?_) fun p hp q hq he => ?_)
  · obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h1,h3⟩ := Finset.mem_product.1 h1
    exact cell_cl (by positivity) (by exact_mod_cast Finset.mem_range.1 h3) (mem_bs.1 h1) h2.le
  · have hp := (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
    have hq := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2
    obtain ⟨a1,a2,k,a3⟩ := cellR_c (J := J) p.1 (t := (p.2:ℝ)) (by positivity) (by exact_mod_cast Finset.mem_range.1 hp)
    have he : (cellR (p.1,(p.2:ℝ)) : RC d J) = cellR (q.1,(q.2:ℝ)) := he
    have hs : p.1 = q.1 := by simpa only [cellR_site] using congrArg (fun z : RC d J => z.1.1) he
    refine Prod.ext hs ?_
    have ht := congrArg (fun z : RC d J => z.1.2) he
    simp only [cellR, Int.fract_natCast, if_true, Int.floor_natCast] at ht
    have ht := congrArg Fin.val ht
    simp only [FH.PA.tj] at ht
    have hp := Finset.mem_range.1 hp
    have hq := Finset.mem_range.1 hq
    have hJ : (0:ℤ) < J := by exact_mod_cast (Nat.zero_lt_of_lt hp)
    have e1 := Int.emod_nonneg ((p.2:ℤ)-1) hJ.ne'
    have e2 := Int.emod_nonneg ((q.2:ℤ)-1) hJ.ne'
    have h3 : ((p.2:ℤ)-1) % J = ((q.2:ℤ)-1) % J := by omega
    have h5 : (J:ℤ) ∣ ((p.2:ℤ)-1) - ((q.2:ℤ)-1) := Int.ModEq.dvd (show ((q.2:ℤ)-1) ≡ ((p.2:ℤ)-1) [ZMOD J] from h3.symm)
    obtain ⟨m,hm⟩ := h5
    have : m = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h <;> nlinarith
    subst this
    omega

theorem site_count (Q : Box) : ((bs Q d).card : ℝ) ≤ ((cls' (d := d) (J := J) Q).card : ℝ) := by
  have m := md_pos (J := J) Q.t0
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x : Pl d => cellR (x,md J Q.t0)) (fun x hx => ?_) fun x hx y hy he => ?_)
  · exact cell_cl m.1 m.2 (mem_bs.1 hx) (t0_cl Q)
  · have he : (cellR (x,md J Q.t0) : RC d J) = cellR (y,md J Q.t0) := he
    simpa only [cellR_site] using congrArg (fun z : RC d J => z.1.1) he

/-- one site: the proxy density is a constant plus steps -/
theorem proxy_row {r : Readout J T} {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ (k : ℕ) (I : Set ℝ) (a : ℝ), I.OrdConnected → I ⊆ Set.Icc (k:ℝ) (k+1) →
      ∑ t, ‖r.read t (I.indicator fun _ => a)‖ ≤ B * |a|)
    {Q : Box} (hl : Q.len < J) {e : ExB d J} {ω : Hs d} (hc : Can J ω) (hk : Kin Q J e.1 e.2.1 ω) {x : Pl d}
    (hx : inS Q x) :
    rnorm r (C86B.proxy Q J ω x) ≤ B * (2 * ∑ k ∈ Finset.range J, (if inT Q J (k:ℝ) then (1:ℝ) else 0) + 4 +
      ∑ i, if inT Q J (ω.2 i) then |((R6.dA (ω.1.2.2 i) x : ℤ) : ℝ)| else 0) := by
  let a : Bool ⊕ Fin ω.1.1 → ℝ := Sum.elim (fun o => if o then ((e.1 x).n : ℝ) else -((e.2.1 x).n : ℝ))
    fun i => if inT Q J (ω.2 i) then ((R6.dA (ω.1.2.2 i) x : ℤ) : ℝ) else 0
  let U : Bool ⊕ Fin ω.1.1 → Set ℝ := Sum.elim (fun o => if o then Set.Ioi (md J Q.t0) else Set.Ici (mdR J Q.t1))
    fun i => Set.Ici (ω.2 i)
  have hU : ∀ i, IsUpperSet (U i) := by
    rintro (o | i)
    · cases o
      · exact isUpperSet_Ici _
      · exact isUpperSet_Ioi _
    · exact isUpperSet_Ici _
  have hf : ∀ u : ℝ, 0 ≤ u → u ≤ J → C86B.proxy Q J ω x u =
      ((if inT Q J 0 then (ω.1.2.1 x).n else 0 : ℤ) : ℝ) + ∑ i, (U i).indicator (fun _ => a i) u := by
    intro u h0 h1
    have eq := congrArg (fun z : ℤ => (z : ℝ)) (C86B.arc_prefix (e := e) hl hc hk hx h0 h1)
    simp only [C86B.proxy, hx, true_and, C86B.timed, C86B.faces, Int.cast_add, Int.cast_sub, Int.cast_sum,
      apply_ite Int.cast, Int.cast_zero] at eq ⊢
    rw [eq, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [U, a, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false, Set.indicator_apply,
      Set.mem_Ioi, Set.mem_Ici, dnx_eq]
    have s : ∑ i, (if inT Q J (ω.2 i) ∧ ω.2 i ≤ u then ((R6.dA (ω.1.2.2 i) x : ℤ) : ℝ) else 0) =
        ∑ i, if ω.2 i ≤ u then (if inT Q J (ω.2 i) then ((R6.dA (ω.1.2.2 i) x : ℤ) : ℝ) else 0) else 0 :=
      Finset.sum_congr rfl fun i _ => by by_cases h : inT Q J (ω.2 i) <;> by_cases h' : ω.2 i ≤ u <;> simp [h,h']
    rw [s]
    split_ifs <;> ring
  refine (rnorm_step r (NeZero.pos J) hB hr _ _ a U hU hf).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hB
  have h1 : ∑ k ∈ Finset.range J, |C86B.proxy Q J ω x k| ≤ 2 * ∑ k ∈ Finset.range J, (if inT Q J (k:ℝ) then (1:ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold C86B.proxy
    by_cases h : inT Q J (k:ℝ)
    · rw [if_pos ⟨hx,h⟩, if_pos h, mul_one]; exact let_two _
    · rw [if_neg fun q => h q.2, if_neg h]; simp
  have h2 : ∑ i, |a i| ≤ 4 + ∑ i, if inT Q J (ω.2 i) then |((R6.dA (ω.1.2.2 i) x : ℤ) : ℝ)| else 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [a, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false, abs_neg]
    refine add_le_add (by linarith [let_two (e.1 x), let_two (e.2.1 x)]) (Finset.sum_le_sum fun i _ => ?_)
    split_ifs <;> simp
  linarith

theorem am_pin' {a : EvT d} (h : a.1.isPin = true) : am P 0 (.inl a) = 0 := by
  obtain ⟨a,ha⟩ := a
  cases a with
  | pin => simp [am, amplitude]
  | move => cases h

/-- all jumps of the charge inside the cube -/
theorem jumps {Q : CbB d J} (hd : 2 ≤ d) {G : Finset (MkB d J)} {e : ExB d J} {ω : HB d J}
    (h : C86B.On P Q.1 G e ω.1) :
    ∑ x ∈ bs Q.1 d, ∑ i, (if inT Q.1 J (ω.1.2 i) then |((R6.dA (ω.1.1.2.2 i) x : ℤ) : ℝ)| else 0) ≤
      4 * KiB Q ω + 2 * (unB G).length + 2 * ((rcB Q.1 e).acts.length : ℝ) := by
  have hq := Q.2
  have hL2 : Q.1.L2 ≤ d := by have := hq.1.2.1; have := hq.2.2.2.2; omega
  have hL1 : Q.1.L1 ≤ d := by have := hq.2.2.2.2; omega
  have w := wall_charge (Q := Q.1) hL1 hL2 hd h.can h.wall
  have um : (((acs ω.1).filter fun a => decide (inA Q.1 J a) && isMk a.2).length : ℝ) = (unB G).length := by
    exact_mod_cast h.units.length_eq
  have ue : (((acs ω.1).filter fun a => decide (inA Q.1 J a) && isMk a.2).length : ℝ) =
      ∑ i, if inA Q.1 J (ω.1.2 i,ω.1.1.2.2 i) ∧ isMk (ω.1.1.2.2 i) = true then (1:ℝ) else 0 := by
    have := sum_acs ω.1 (fun a => decide (inA Q.1 J a) && isMk a.2) fun _ => 1
    have t := congrArg (fun z : ℤ => (z:ℝ)) this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    push_cast at t
    rw [← t]
    simp
  rw [ue] at um
  have ke : (KiB Q ω : ℝ) = ∑ i, if isMv (ω.1.1.2.2 i) = true ∧ inA Q.1 J (ω.1.2 i,ω.1.1.2.2 i) then (1:ℝ) else 0 := by
    unfold KiB
    rw [Finset.card_filter]; push_cast; rfl
  rw [← um, ke, Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
  refine le_trans ?_ (add_le_add_left w _)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hT : inT Q.1 J (ω.1.2 i)
  · simp only [hT, if_true, true_and]
    by_cases hA : inA Q.1 J (ω.1.2 i,ω.1.1.2.2 i)
    · simp only [hA, not_true, if_false, and_true, true_and, add_zero]
      cases ha : ω.1.1.2.2 i with
      | inl a =>
        have hv := h.live i hA
        rw [ha] at hv
        have hp : a.1.isPin = false := by
          by_contra hp
          exact hv (am_pin' (Bool.eq_true_of_not_eq_false hp))
        have := dA_total (d := d) (a := .inl a) (ha ▸ h.can.gd i) (bs Q.1 d)
        simpa [isMv, isMk, hp] using this
      | inr p =>
        have g := h.can.gd i
        rw [ha] at g
        have mk : isMk (Sum.inr p : Ac d) = true := by obtain ⟨x,a,a',s,rfl⟩ := g; rfl
        have mv : isMv (Sum.inr p : Ac d) = false := by obtain ⟨x,a,a',s,rfl⟩ := g; rfl
        have := dA_mark g mk (bs Q.1 d)
        simpa [mk, mv] using this
    · simp [hA]
  · have : ¬ inA Q.1 J (ω.1.2 i,ω.1.1.2.2 i) := fun h => hT h.1
    simp [hT, this]

/-- the readout norm of the whole proxy density -/
theorem proxy_total {r : Readout J T} {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ (k : ℕ) (I : Set ℝ) (a : ℝ), I.OrdConnected → I ⊆ Set.Icc (k:ℝ) (k+1) →
      ∑ t, ‖r.read t (I.indicator fun _ => a)‖ ≤ B * |a|)
    {Q : CbB d J} (hd : 2 ≤ d) {G : Finset (MkB d J)} {e : ExB d J} {ω : HB d J} (h : C86B.On P Q.1 G e ω.1) :
    ∑ x, rnorm r (C86B.proxy Q.1 J ω.1 x) ≤ B * (6 * (cls' (d := d) (J := J) Q.1).card +
      (4 * KiB Q ω + 2 * (unB G).length + 2 * ((rcB Q.1 e).acts.length : ℝ))) := by
  have z : ∀ x ∉ bs Q.1 d, rnorm r (C86B.proxy Q.1 J ω.1 x) = 0 := by
    intro x hx
    have hx : ¬ inS Q.1 x := fun q => hx (mem_bs.2 q)
    have : C86B.proxy Q.1 J ω.1 x = 0 := by funext u; simp [C86B.proxy, hx]
    unfold rnorm
    rw [this]
    exact Finset.sum_eq_zero fun t _ => by rw [r.zero, norm_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (bs Q.1 d)) fun x _ hx => z x hx]
  refine (Finset.sum_le_sum fun x hx => proxy_row hB hr (cb_len Q) h.can h.kin (mem_bs.1 hx)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ _x ∈ bs Q.1 d, (4:ℝ) = (bs Q.1 d).card * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [s1]
  have a1 := grid_count (d := d) (J := J) Q.1
  have a2 := site_count (d := d) (J := J) Q.1
  have a3 := jumps hd h
  linarith

/-- constant of the load -/
def cW (Cv B : ℝ) : ℝ := 4 * B * (48 * Cv + 20)

theorem linear_mass_exposure {r : Readout J T} (f : Pl d → ℝ → ℝ) :
    (linear (exposure (E := E) fun t x => r.read t (f x))).mass ≤ 4 * ∑ x, rnorm r (f x) := by
  refine (mass_linear _).trans (le_of_eq ?_)
  rw [Fintype.sum_sum_type]
  simp only [exposure, norm_zero, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem linear_mass_event (g : E → ℂ) :
    (linear (eventOnly (T := T) (X := Pl d) g)).mass ≤ 4 * ∑ e, ‖g e‖ := by
  refine (mass_linear _).trans (le_of_eq ?_)
  rw [Fintype.sum_sum_type]
  simp [eventOnly]

set_option maxHeartbeats 3000000 in
/-- **the weights clause for the actual kernel.** `3 σ ≤ 1` is needed: admission allows `s^(2+3σ)` half-actions. -/
theorem weights {κ C : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) (hσ : 3 * P.σ ≤ 1) (hd : 2 ≤ d) {Cv R : ℝ} (hCv : 0 ≤ Cv)
    (hcell : ∀ (a : (pmC d J P hor).Pt) (u : ℝ), 1 ≤ u → (((pmC d J P hor).B a u).card : ℝ) ≤ Cv * u^3) (hR : 1 ≤ R)
    (hC : cW Cv B ≤ C) :
    Weights C R KiB (Spn (famC (F0B b ε P hor d J κ 0))) (inside P hor d J r ρ 0) := by
  intro a Q hQ e had hpl hre G hG hdeep
  have hB := hp.one
  have hs1 : R ≤ Q.1.s := hQ.s1
  have hs2 : Q.1.s ≤ 2 * R := hQ.s2
  have s0 : 0 < Q.1.s := by linarith
  have hin : ∀ z ∈ G, 0 < dep Q.1 z.cell := by
    intro z hz
    have : Q.1.s / 6 ≤ dep Q.1 z.cell := (hdeep z hz).2
    linarith
  have hu : ((unB G).length : ℝ) ≤ (pmC d J P hor).kE G := Nat.cast_le.2 (spn_units hG)
  have hw : ((rcB Q.1 e).acts.length : ℝ) ≤ Q.1.s^3 := by
    have ha : Admitted P (FHG.Hof 0) Q.1 (rcB Q.1 e) := had.2.2
    have m := ha.2.2.2.1
    rw [test2, FH.H22.acts_count Q.2.1.1 (FH.Fin.feetOn_of_wf _ ha.1 (by rw [ha.2.1]; simp))] at m
    have h1 : 1 ≤ Q.1.s := hR.trans hs1
    calc
      _ ≤ Q.1.s ^ (2+3*P.σ) := by simpa [tol₀] using m
      _ ≤ Q.1.s ^ (3:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = _ := by exact_mod_cast Real.rpow_natCast Q.1.s 3
  have hs3 : Q.1.s^3 ≤ 8 * R^3 := by
    calc
      _ ≤ (2*R)^3 := pow_le_pow_left₀ s0.le hs2 3
      _ = _ := by ring
  filter_upwards [C86B.on_kernel P hin e] with ω hω
  have total := proxy_total (r := r) (by linarith) hp.read hd hω
  let X : Fin ω.1.1.1 → Jet (Coord T (Pl d) E) := fun i => linear (eventOnly (ordinary d J ρ Q.1 ω.1 i))
  let V : Jet (Coord T (Pl d) E) := linear (exposure fun t x => r.read t (C86B.proxy Q.1 J ω.1 x))
  have R3 : 0 ≤ R^3 := by positivity
  have k0 : (0:ℝ) ≤ KiB Q ω := by positivity
  have k1 : (0:ℝ) ≤ (pmC d J P hor).kE G := by positivity
  have z1 : ∀ f : Coord T (Pl d) E → ℂ, linear f vacant = 0 := fun f => zero_linear f
  refine ⟨ω.1.1.1,X,V,?_,z1 _,fun i => z1 _,?_,?_⟩
  · unfold inside pathJ Jet.bare
    dsimp only
    have e1 : (Jet.base 1 : Jet (Coord T (Pl d) E)) = 1 := map_one Jet.scalar
    have e2 : ∀ i, eventJ 1 (ordinary d J ρ Q.1 ω.1 i) (0 : Coord T (Pl d) E → ℂ) = 1 + X i := by
      intro i
      unfold eventJ
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [e1]
    have e3 : FH.C86Z.weight (exposure fun t x => r.read t (C86B.proxy Q.1 J ω.1 x)) (0 : Coord T (Pl d) E → ℂ) = expJ V := by
      unfold FH.C86Z.weight
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero]
      rw [e1, one_mul]
    rw [e1, one_mul, e3, mul_comm]
    rw [Jet.exp_eq]
    congr 1
    exact Finset.prod_congr rfl fun i _ => e2 i
  · have one : ∀ i, (X i).mass ≤ 4 * B * (if isMv (ω.1.1.2.2 i) = true ∧ inA Q.1 J (ω.1.2 i,ω.1.1.2.2 i) then (1:ℝ) else 0) := by
      intro i
      refine (linear_mass_event _).trans ?_
      by_cases hi : inA Q.1 J (ω.1.2 i,ω.1.1.2.2 i)
      · unfold ordinary
        cases ha : ω.1.1.2.2 i with
        | inl v =>
          rw [ha] at hi
          have hv := hω.live i (by rw [ha]; exact hi)
          rw [ha] at hv
          have hpn : v.1.isPin = false := by
            by_contra h
            exact hv (am_pin' (Bool.eq_true_of_not_eq_false h))
          simp only [hi, if_true, isMv, hpn, Bool.not_false, and_self, mul_one]
          exact mul_le_mul_of_nonneg_left (hp.ord _ _) (by norm_num)
        | inr v =>
          have : ∀ e, ‖(if inA Q.1 J (ω.1.2 i,.inr v) then (0 : E → ℂ) else 0) e‖ = 0 := by
            intro e; split_ifs <;> simp
          simp only [this, Finset.sum_const_zero, mul_zero]
          split_ifs <;> linarith
      · have : ordinary d J ρ Q.1 ω.1 i = 0 := if_neg hi
        rw [this]
        simp [hi]
    have ke : (KiB Q ω : ℝ) = ∑ i, if isMv (ω.1.1.2.2 i) = true ∧ inA Q.1 J (ω.1.2 i,ω.1.1.2.2 i) then (1:ℝ) else 0 := by
      unfold KiB
      rw [Finset.card_filter]; push_cast; rfl
    refine (Finset.sum_le_sum fun i _ => one i).trans ?_
    rw [← Finset.mul_sum, ← ke]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by linarith))
    have : 4 * B * 1 ≤ cW Cv B := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    calc
      _ = 4 * B * 1 * KiB Q ω := by ring
      _ ≤ cW Cv B * (1+R^3+KiB Q ω+(pmC d J P hor).kE G) :=
        mul_le_mul this (by linarith) k0 (by unfold cW; positivity)
  · refine (Jet.mass_part V).trans ((linear_mass_exposure _).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_left total (by norm_num)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by linarith))
    have hc : ((cls' (d := d) (J := J) Q.1).card : ℝ) ≤ Cv * (8*R^3) := by
      refine (Nat.cast_le.2 (Finset.card_le_card hQ.sub)).trans ((hcell a (2*R) (by linarith)).trans (le_of_eq ?_))
      ring
    unfold cW
    rw [mul_assoc (4*B), ← mul_assoc 4 B]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have q1 := mul_nonneg hCv R3
    have q2 := mul_nonneg hCv k0
    have q3 := mul_nonneg hCv k1
    nlinarith

#print axioms grid_count
#print axioms jumps
#print axioms proxy_total
#print axioms weights
end FH.W13.Phys
