/-
C86Q_Local. `W13_Repairs.LocatedL` for the actual torus model: a function
of the expansion whose support misses the cell of a window has no derivative
in that window. The only condition on the couplings is `LocalC`; the z slope
`flowJ` satisfies it by the support of the current, the l slope is zero at
vertices. The base cases need no exclusion of boundary times for the
ordinary events (all histories), and only integer times for the marked ones.
-/
import FH.C86Q_Blind
import FH.C86F_Input
import FH.C86F_Torus
import FH.IX_Orient
import FH.W13_Repairs

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.C86Q
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open FH.W13.Repairs (LocalC LocatedL)

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {d : ℕ} [NeZero d]
  {q : Couplings b ε hor d} {h₂ : 2 ≤ d}

/-! ### supports of the slopes -/

/-- the physical z slope is local -/
theorem flow_local (hD : D.Good) (v : (Ysy b ε hor d).V) (i : Link d) (h : FH.C86F.Physical.flowJ b ε hor h₂ v i ≠ 0) :
    vP d i.fst ∈ (Ysy b ε hor d).X v.1 ∧ vP d i.snd ∈ (Ysy b ε hor d).X v.1 := by
  unfold FH.C86F.Physical.flowJ at h
  split_ifs at h with hn
  · exact absurd rfl h
  · by_cases hs : v.1.src = 0
    · exact FH.C86F.link_support h₂ hD hs hn i h
    · refine absurd ?_ h
      unfold C86B.vertexJ
      rw [current_source hD hs hn]; rfl

/-- **every channel is local at the vertices** under `LocalC` -/
theorem chW_local (hD : D.Good) (hq : LocalC q) (ch : Fin 3) (v : (Ysy b ε hor d).V) (i : Link d) (h : chW q h₂ ch v i ≠ 0) :
    vP d i.fst ∈ (Ysy b ε hor d).X v.1 := by
  fin_cases ch
  · exact (hq v i h).1
  · exact (flow_local hD v i h).1
  · exact absurd rfl h

/-- an event with a slope on the bond i acts at the first site of i -/
theorem chO_unit (ch : Fin 3) (a : EvT d) (i : Link d) (h : chO q ch (.inl a) i ≠ 0) :
    ∃ u ∈ uo (.inl a : Ac d), u.1 = vP d i.fst := by
  have h0 : onLink i (.inl a) ≠ 0 := by
    intro e
    have := chO_le q ch (.inl a) i
    rw [e, mul_zero] at this
    exact h (abs_nonpos_iff.mp this)
  obtain ⟨a,ha⟩ := a
  cases a with
  | pin x a a' => exact absurd rfl h0
  | move x hh a b' a' b'' =>
    unfold onLink at h0
    dsimp only at h0
    split_ifs at h0 with hi
    · subst hi
      refine ⟨_, List.mem_cons_self .., ?_⟩
      exact ((vP d).apply_symm_apply (tp d x)).symm
    · exact absurd rfl h0

/-! ### base cases -/
section paths
variable {ι T E X : Type} [Fintype ι] [Fintype T] [Fintype X] [Fintype E]

theorem linear_blind {α : Type} [Fintype α] {f : α → ℂ} {e : α} (h : f e = 0) : Blind e (C86Z.linear f) := by
  unfold C86Z.linear
  refine Blind.sum fun i _ => Blind.sum fun a _ u hu => ?_
  obtain ⟨j,hj⟩ := hu
  unfold C86Z.atom
  split_ifs with he
  · rw [← he] at hj
    by_cases hij : j = i
    · subst hij
      rw [Function.update_self] at hj
      rw [Option.some.inj hj, h]
    · rw [Function.update_of_ne hij] at hj
      exact absurd hj (by simp [Slot.vacant])
  · rfl

theorem path_blind (z : ℂ) (f : T → X → ℂ) (a : ι → ℂ) {g : ι → E → ℂ} {p : Coord T X E → ℂ} {e : E}
    (h : ∀ i, g i e = 0) : Blind (.inr e) (pathJ z f a g p) := by
  unfold pathJ C86Z.weight eventJ
  exact (Blind.base _).mul (((Blind.base _).mul (linear_blind (by rfl)).exp).mul
    (Blind.prod fun i _ => (Blind.base _).add (linear_blind (h i))))
end paths

variable {P : Params} {J : ℕ} [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E]
  {F : Wins d E} {k : Fin J} {e : E}

omit [NeZero J] in
theorem win_time {κ : Prop} [Decidable κ] {x : ℝ} (h : (if κ then x else 0) ≠ 0) : κ ∧ x ≠ 0 := by
  split_ifs at h with hk
  · exact ⟨hk,h⟩
  · exact absurd rfl h

/-- an event of a window has its cell in every cube that contains the event -/
theorem cel_cube {Q : Box} {i : Link d} {u : ℝ} (hx : inS Q (vP d i.fst)) (ht : inT Q J u)
    (h0 : (k:ℝ) < u) (h1 : u ≤ k + 1) : cel i k ∈ cls' (d := d) (J := J) Q := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have hp : pos (cel i k) = ((((vP d i.fst).1 : ℕ) : ℝ), (((vP d i.fst).2 : ℕ) : ℝ), ((k : ℕ) : ℝ) + 1/2) := by
    simp [pos, cel]
  simp only [rlc, hp]
  refine ⟨by linarith [hx.1], by linarith [hx.2], ?_⟩
  have h2 := cdf_tri (p := J) (dpos (d := J)) (u - (Q.t0 + Q.len/2)) ((k:ℝ) + 1/2 - u)
  have h3 := cdf_le (p := J) (dpos (d := J)) ((k:ℝ) + 1/2 - u)
  have h4 : |(k:ℝ) + 1/2 - u| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
  rw [show u - (Q.t0 + Q.len/2) + ((k:ℝ) + 1/2 - u) = (k:ℝ) + 1/2 - (Q.t0 + Q.len/2) by ring] at h2
  have h5 : |cdf J (u - (Q.t0 + Q.len/2))| < Q.len/2 := ht
  linarith

theorem in_blind (hlo : 0 ≤ F.lo e) (hhi : F.hi e ≤ 1) :
    InBlind (.inr e) (cel (F.li e) k) (C86Z.Physical.inside P hor d J (noRead J) (F.O q h₂ k) 0) := by
  intro Q γ hz
  refine path_blind 1 _ _ fun i => ?_
  unfold C86Z.Physical.ordinary
  split_ifs with hA
  swap
  · rfl
  revert hA
  cases ha : γ.1.1.2.2 i with
  | inr _ => intro _; rfl
  | inl a =>
    intro hA
    by_contra hne
    have h1 : ((win q h₂ k (F.lo e) (F.hi e) (F.ch e) (F.li e)).o (γ.1.2 i) (.inl a)) ≠ 0 := by
      intro h0
      apply hne
      change F.ph e * ((win q h₂ k (F.lo e) (F.hi e) (F.ch e) (F.li e)).o (γ.1.2 i) (.inl a) : ℂ) = 0
      rw [h0]; simp
    obtain ⟨ht,hs⟩ := win_time h1
    obtain ⟨u,hu,he⟩ := chO_unit (F.ch e) a (F.li e) hs
    refine hz (cel_cube ?_ hA.1 (by linarith [ht.1]) (by linarith [ht.2]))
    rw [← he]; exact hA.2 u hu

theorem prim_blind (hD : D.Good) (hq : LocalC q) (hlo : 0 ≤ F.lo e) (hhi : F.hi e ≤ 1) (κ : ℝ) (a) :
    LabBlind (.inr e) (cel (F.li e) k) ((C86Z.Physical.primaryJ b ε P hor d J κ (noRead J) (F.V q h₂ k) 0).lab a) := by
  intro hz
  have nt : ∀ᵐ θ ∂((C86Z.Physical.init b ε P hor d J κ).lab a).π₀, NoTicks θ.1 :=
    Measure.quasiMeasurePreserving_fst.ae (noTicks_piZ (Ysy b ε hor d) _ _ _ _ _ _ _)
  refine nt.mono fun θ hθ s _ ω G => ?_
  by_cases hc : cfg b ε hor d J a.1 θ.1
  swap
  · have h0 : ((C86Z.Physical.init b ε P hor d J κ).lab a).f ω G θ s (C86Z.Physical.turn 1) = 0 := if_neg hc
    change Blind _ (pathJ (((C86Z.Physical.init b ε P hor d J κ).lab a).f ω G θ s (C86Z.Physical.turn 1)) _ _ _ _)
    rw [h0]
    unfold pathJ
    rw [show (Jet.base 0 : Jet (Coord Empty (Pl d) E)) = 0 from map_zero Jet.scalar, zero_mul]
    exact Blind.zero
  refine path_blind _ _ _ fun i => ?_
  by_contra hne
  have h1 : ((win q h₂ k (F.lo e) (F.hi e) (F.ch e) (F.li e)).w (θ.1.2 i) (θ.1.1.2.1 i)) ≠ 0 := by
    intro h0
    apply hne
    change C86Z.Physical.factor b ε hor d 0 _ *
      (F.ph e * ((win q h₂ k (F.lo e) (F.hi e) (F.ch e) (F.li e)).w (θ.1.2 i) (θ.1.1.2.1 i) : ℂ)) = 0
    rw [h0]; simp
  obtain ⟨ht,hs⟩ := win_time h1
  have hX := chW_local (h₂ := h₂) hD hq (F.ch e) _ (F.li e) hs
  have hn : θ.1.2 i ≠ ((k:ℕ)+1 : ℕ) := hθ i _
  push_cast at hn
  have hfoot : ((vP d (F.li e).fst : Sl d), k) ∈ foot 1 J θ.1 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨i, hX, ?_⟩⟩
    simp only [slabS, mul_one, Set.mem_Ico]
    exact ⟨by linarith [ht.1], lt_of_le_of_ne (by linarith [ht.2]) hn⟩
  exact hz (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.2.2 hfoot⟩)

/-! ### the theorem -/

/-- `LocatedL` from the scalar induction data -/
theorem located_of {A : ℝ} {C₅ : ℝ} {h : ℕ → ℝ} (hD : D.Good)
    (S : Scalars (M := pmC d J P hor) (mGB d J) KiB (Spn (famC (F0B b ε P hor d J c.κ 0))) agB (CN.thin c A) C₅ R₀ 67 h
      (C86Z.Physical.init b ε P hor d J c.κ) N) : LocatedL q h₂ P J c R₀ N := by
  intro hq E _ F k e hlo hhi
  have key := (stage_blind (e := (.inr e : C86Z.Coord Empty (Pl d) E)) (z := cel (F.li e) k)
    (W := C86Z.Physical.inside P hor d J (noRead J) (F.O q h₂ k) 0)
    (H₀ := C86Z.Physical.primaryJ b ε P hor d J c.κ (noRead J) (F.V q h₂ k) 0)
    S.hM S.hc S.th S.hok S.st (in_blind hlo hhi) (prim_blind hD hq hlo hhi c.κ) N le_rfl).1
  have key' := FH.W13.Phys.move_thin (W := C86Z.Physical.inside P hor d J (noRead J) (F.O q h₂ k) 0) (c := c) A (R₀ := R₀)
    (H := C86Z.Physical.primaryJ b ε P hor d J c.κ (noRead J) (F.V q h₂ k) 0) (k := N)
    (fun s => PotBlind (.inr e : C86Z.Coord Empty (Pl d) E) (cel (F.li e) k : (pmC d J P hor).Cell) s.2.pot) key
  intro a hz γ G u hu
  exact key' a hz γ G u hu

/-- **`LocatedL` for the actual model.** Every admissible family of couplings
with `LocalC`, every stage number, every volume. The zero-rate scalar stages
`Earlier` enter through the geometry of the labels only. -/
theorem locatedL {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N →
      ∀ (q : Couplings b ε hor d) (h₂ : 2 ≤ d), LocatedL q h₂ P J c R₀ N := by
  obtain ⟨R₁,h1,H⟩ := FH.W13.Phys.stages hD c hc A 8 hA
  refine ⟨R₁,h1,?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hd h4 N he q h₂
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    intro _ E _ F k e _ _ a
    exact Empty.elim a
  obtain ⟨h,_,o⟩ := H R₀ hR
  have hp : Interface.Probes b ε hor d J (noRead J) (fun _ _ (_ : Empty) => (0:ℂ)) (fun _ _ _ => 0) 8 :=
    probes_of (fun _ _ => by simp) (fun _ e => e.elim) (fun _ v => by simp; positivity) (fun _ e => e.elim)
  obtain ⟨C₅,S⟩ := (o ε b P hor d J e0 hσ hd h4 Empty Empty (noRead J) _ _ hp N hN he).scal
  exact located_of hD S

#print axioms flow_local
#print axioms chW_local
#print axioms locatedL
end FH.C86Q
