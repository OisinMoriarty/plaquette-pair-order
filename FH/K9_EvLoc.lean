/-
K9_EvLoc. Locality of the event coordinates at the retained histories: if the
slopes of the slot e live on ordinary events and vertices which touch the site x
at a time in (k,k+1], then a function of the expansion whose support misses the
cell ((x,k),none) has no coefficient with the slot e. Any readout, any number of
slots. The companion of `V84K.denLoc`.
-/
import FH.V84K_DenLoc
import FH.C86Q_Local

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.K9
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q FH.V84K
open FH.RiskH.NP.Part RQ

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {T E : Type} [Fintype T] [Fintype E]
  {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

/-- the slopes of the slot e are carried by the site x and the time cell k:
`ord` for the ordinary events, `ver` for the vertices -/
structure Near (b : SBas D) (ε : ℝ) (hor : Bool) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (e : E) (x : Pl d) (k : Fin J) : Prop where
  ord : ∀ s (a : EvT d), ρ s (.inl a) e ≠ 0 → (k:ℝ) < s ∧ s ≤ k + 1 ∧ ∃ w ∈ FH.PA.uo (.inl a : Ac d), w.1 = x
  ver : ∀ s v, τ s v e ≠ 0 → (k:ℝ) < s ∧ s ≤ k + 1 ∧ x ∈ (Ysy b ε hor d).X v.1

theorem ev_in {e : E} {x : Pl d} {k : Fin J} (h : Near b ε hor ρ τ e x k) :
    InBlind (.inr e) (cl x k) (C86Z.Physical.inside P hor d J r ρ 0) := by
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
    obtain ⟨h0,h1,w,hw,he⟩ := h.ord _ a hne
    exact hz (cl_cube (he ▸ hA.2 w hw) hA.1 h0.le h1)

theorem ev_prim {e : E} {x : Pl d} {k : Fin J} (h : Near b ε hor ρ τ e x k) (κ : ℝ) (a) :
    LabBlind (.inr e) (cl x k) ((C86Z.Physical.primaryJ b ε P hor d J κ r τ 0).lab a) := by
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
    rw [show (Jet.base 0 : Jet (Coord T (Pl d) E)) = 0 from map_zero Jet.scalar, zero_mul]
    exact Blind.zero
  refine path_blind _ _ _ fun i => ?_
  by_contra hne
  obtain ⟨h0,h1,hX⟩ := h.ver _ _ hne
  have hn : θ.1.2 i ≠ ((k:ℕ)+1 : ℕ) := hθ i _
  push_cast at hn
  have hfoot : ((x : Sl d), k) ∈ foot 1 J θ.1 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨i, hX, ?_⟩⟩
    simp only [slabS, mul_one, Set.mem_Ico]
    exact ⟨by linarith, lt_of_le_of_ne (by linarith) hn⟩
  exact hz (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.2.2 hfoot⟩)

/-- **Event locality at the retained histories.** -/
def EvLoc (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  ∀ {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (e : E) (x : Pl d) (k : Fin J), Near b ε hor ρ τ e x k →
    ∀ a, cl x k ∉ (Interface.scalN b ε P hor d J c R₀ N).sup a → ∀ ω ∈ Tz d J, ∀ G,
      Blind (.inr e) ((Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω G)

theorem evLoc_of {A : ℝ} {C₅ : ℝ} {h : ℕ → ℝ}
    (S : Scalars (M := keep (pmC d J P hor) (Tz d J)) (mGB d J) (moves _ _ KiB)
      (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (agrees _ _ agB) (CN.thin c A) C₅ R₀ 67 h
      (fam _ (C86Z.Physical.init b ε P hor d J c.κ)) N) : EvLoc b ε P hor d J c R₀ N := by
  intro T E _ _ r ρ τ e x k hn
  let W := C86Z.Physical.inside P hor d J r ρ 0
  let H₀ := C86Z.Physical.primaryJ b ε P hor d J c.κ r τ 0
  have hi : InBlind (M := pmC d J P hor) (.inr e : C86Z.Coord T (Pl d) E) (cl x k) W := ev_in hn
  have hl := ev_prim (r := r) (P := P) hn c.κ
  have key := (stage_blind (e := (.inr e : C86Z.Coord T (Pl d) E)) (z := cl x k)
    (M := keep (pmC d J P hor) (Tz d J)) (W := resW (Tz d J) W) (H₀ := resF (Tz d J) H₀) S.hM S.hc S.th S.hok S.st
    (fun Q ω hz => hi Q ω.1 hz)
    (fun a hz => (hl a hz).mono fun θ hθ s hs ω G => hθ s (fun i k => ⟨(hs i k).s1,(hs i k).s2,(hs i k).sub,(hs i k).deep⟩) ω.1 G) N le_rfl).1
  have k1 := FH.RiskH.NP.General.cover 0 d J P hor
  let p : Pack _ (keep (pmC d J P hor) (Tz d J)) → Prop := fun x' =>
    PotBlind (.inr e : C86Z.Coord T (Pl d) E) (cl x k : (pmC d J P hor).Cell) x'.2.pot
  have key1 : p (resS (Tz d J) ⟨_,stageJ W (CN.thin c A) R₀ H₀ N⟩) := (stages k1 W H₀ (CN.thin c A) R₀ N) ▸ (show p ⟨_,_⟩ from key)
  exact FH.W13.Phys.move_thin (W := W) (c := c) A (R₀ := R₀) (H := H₀) (k := N)
    (fun s => ∀ a, cl x k ∉ s.1.1.sup a → ∀ γ ∈ Tz d J, ∀ G,
      Blind (.inr e : C86Z.Coord T (Pl d) E) (s.2.pot.val a γ G))
    (fun a hz γ hγ G => key1 a hz ⟨γ,hγ⟩ G)

/-- **`EvLoc` for the actual model from `EarlierT`.** -/
theorem evLoc {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N → EvLoc b ε P hor d J c R₀ N := by
  obtain ⟨R₁,h1,H⟩ := outT hD c hc A 8 hA
  refine ⟨R₁,h1,?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hd h4 N hN he
  obtain ⟨h,HS⟩ := H R₀ hR
  obtain ⟨C₅,S⟩ := (HS ε b P hor d J e0 hσ hd h4 Empty Empty _ _ _
    (FH.B86T.Phys.none_probes b ε hor d J (by norm_num)) N hN he).scal
  exact evLoc_of S

/-- an ordinary event on the bond i acts at the first site of i -/
theorem onLink_site {i : Link d} {a : EvT d} (h : onLink i (.inl a) ≠ 0) :
    ∃ w ∈ FH.PA.uo (.inl a : Ac d), w.1 = vP d i.fst := by
  obtain ⟨a,ha⟩ := a
  cases a with
  | pin x a a' => exact absurd rfl h
  | move x hh a b' a' b'' =>
    unfold onLink at h
    dsimp only at h
    split_ifs at h with hi
    · subst hi
      exact ⟨_, List.mem_cons_self .., ((vP d).apply_symm_apply (tp d x)).symm⟩
    · exact absurd rfl h
end FH.K9
#print axioms FH.K9.evLoc
#print axioms FH.K9.onLink_site
