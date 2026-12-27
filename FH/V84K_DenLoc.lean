/-
V84K_DenLoc. Locality of the density coordinates, at the retained histories:
a function of the expansion whose support misses the refined cell ((x,k),none)
has no coefficient with a density at the site x and a time in the CLOSED
interval [k,k+1]. Both closed cells at an integer time qualify, so the unit
cell of a sample never has to be shifted.
-/
import FH.V84K_Need

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.V84K
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q
open FH.RiskH.NP.Part RQ

section paths
variable {ι T E X : Type} [Fintype ι] [Fintype T] [Fintype X] [Fintype E]
theorem path_blind_den (z : ℂ) {f : T → X → ℂ} (a : ι → ℂ) (g : ι → E → ℂ) (p : Coord T X E → ℂ) {t : T} {x : X}
    (h : f t x = 0) : Blind (.inl (t,x)) (pathJ z f a g p) := by
  unfold pathJ C86Z.weight eventJ
  exact (Blind.base _).mul (((Blind.base _).mul (linear_blind (f := exposure f) (e := .inl (t,x)) h).exp).mul
    (Blind.prod fun i _ => (Blind.base _).add (linear_blind (f := eventOnly (g i)) (e := .inl (t,x)) rfl)))
end paths

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {T E : Type} [Fintype T] [Fintype E]
  {u : T → ℝ} {hu : ∀ t, 0 ≤ u t ∧ u t ≤ J} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

/-- the refined cell of a site and a unit time cell -/
def cl (x : Pl d) (k : Fin J) : RC d J := ((x,k),none)

theorem cl_cube {Q : Box} {x : Pl d} {k : Fin J} {s : ℝ} (hx : inS Q x) (ht : inT Q J s)
    (h0 : (k:ℝ) ≤ s) (h1 : s ≤ k + 1) : cl x k ∈ cls' (d := d) (J := J) Q := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have hp : pos (cl x k) = (((x.1 : ℕ) : ℝ), ((x.2 : ℕ) : ℝ), ((k : ℕ) : ℝ) + 1/2) := by simp [pos, cl]
  simp only [rlc, hp]
  refine ⟨by linarith [hx.1], by linarith [hx.2], ?_⟩
  have h2 := cdf_tri (p := J) (dpos (d := J)) (s - (Q.t0 + Q.len/2)) ((k:ℝ) + 1/2 - s)
  have h3 := cdf_le (p := J) (dpos (d := J)) ((k:ℝ) + 1/2 - s)
  have h4 : |(k:ℝ) + 1/2 - s| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
  rw [show s - (Q.t0 + Q.len/2) + ((k:ℝ) + 1/2 - s) = (k:ℝ) + 1/2 - (Q.t0 + Q.len/2) by ring] at h2
  have h5 : |cdf J (s - (Q.t0 + Q.len/2))| < Q.len/2 := ht
  linarith

theorem den_in {t : T} {x : Pl d} {k : Fin J} (h0 : (k:ℝ) ≤ u t) (h1 : u t ≤ k + 1) :
    InBlind (.inl (t,x)) (cl x k) (C86Z.Physical.inside P hor d J (Readout.sample u hu) ρ 0) := by
  intro Q γ hz
  refine path_blind_den 1 _ _ _ ?_
  change ((FH.C86B.proxy Q.1 J γ.1 x (u t) : ℝ) : ℂ) = 0
  unfold FH.C86B.proxy
  rw [if_neg fun h => hz (cl_cube h.1 h.2 h0 h1)]
  simp

/-- a time in the open cell with the same past -/
theorem same_past {n : ℕ} (v : Fin n → ℝ) {k : ℕ} (hv : ∀ i, v i ≠ k ∧ v i ≠ k + 1) {s : ℝ} (h0 : (k:ℝ) ≤ s) (h1 : s ≤ k+1) :
    ∃ s', (k:ℝ) < s' ∧ s' < k + 1 ∧ ∀ i, v i ≤ s ↔ v i ≤ s' := by
  rcases h1.eq_or_lt with rfl | h1
  · have e : ∀ᶠ s' in nhdsWithin ((k:ℝ)+1) (Set.Iio (k+1)), (k:ℝ) < s' ∧ s' < k+1 ∧ ∀ i, v i ≤ k+1 ↔ v i ≤ s' := by
      refine ((eventually_gt_nhds (by linarith : (k:ℝ) < k+1)).filter_mono nhdsWithin_le_nhds).and
        ((show ∀ᶠ s' in nhdsWithin ((k:ℝ)+1) (Set.Iio (k+1)), s' < (k:ℝ)+1 from self_mem_nhdsWithin).and (eventually_all.2 fun i => ?_))
      rcases lt_or_gt_of_ne (hv i).2 with h | h
      · filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with s' hs
        exact ⟨fun _ => hs.le, fun _ => h.le⟩
      · filter_upwards [self_mem_nhdsWithin] with s' hs
        have hs : s' < k+1 := hs
        exact ⟨fun h' => by linarith, fun h' => by linarith⟩
    exact e.exists
  · have e : ∀ᶠ s' in nhdsWithin s (Set.Ioi s), (k:ℝ) < s' ∧ s' < k+1 ∧ ∀ i, v i ≤ s ↔ v i ≤ s' := by
      have m : ∀ᶠ s' in nhdsWithin s (Set.Ioi s), s < s' := self_mem_nhdsWithin
      refine (m.mono fun _ h => h0.trans_lt h).and
        (((eventually_lt_nhds h1).filter_mono nhdsWithin_le_nhds).and (eventually_all.2 fun i => ?_))
      rcases le_or_gt (v i) s with h | h
      · filter_upwards [m] with s' hs
        exact ⟨fun _ => h.trans hs.le, fun _ => h⟩
      · filter_upwards [(eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with s' hs
        exact ⟨fun h' => by linarith, fun h' => by linarith⟩
    exact e.exists

theorem den_prim {t : T} {x : Pl d} {k : Fin J} (h0 : (k:ℝ) ≤ u t) (h1 : u t ≤ k + 1) (κ : ℝ) (a) :
    LabBlind (.inl (t,x)) (cl x k) ((C86Z.Physical.primaryJ b ε P hor d J κ (Readout.sample u hu) τ 0).lab a) := by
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
  refine path_blind_den _ _ _ _ ?_
  change ((FH.C86B.failedQ b ε hor θ.1 x (u t) : ℝ) : ℂ) = 0
  have hn : stt θ.1 (u t) x = none := by
    by_contra hf
    obtain ⟨s', hs0, hs1, hs⟩ := same_past θ.1.2 (k := k) (fun i => ⟨hθ i k, by exact_mod_cast hθ i (k+1)⟩) h0 h1
    have e : stt θ.1 (u t) = stt θ.1 s' := by
      unfold stt Nt
      congr 2
      exact Finset.filter_congr fun i _ => hs i
    rw [e] at hf
    have kJ : (k:ℝ) + 1 ≤ J := by exact_mod_cast k.isLt
    have m := cell_of b ε hor hc.2.2 (t := s') (by have := (Nat.cast_nonneg (α := ℝ) k.val); linarith) (by linarith) hf
    have fl : ⌊s'⌋ = (k:ℤ) := Int.floor_eq_iff.2 ⟨by exact_mod_cast hs0.le, by exact_mod_cast hs1⟩
    have fr : Int.fract s' ≠ 0 := by unfold Int.fract; rw [fl]; push_cast; exact (sub_pos.2 hs0).ne'
    apply hz
    convert m using 1
    unfold cellR cl
    rw [if_neg fr, fl]
    have kk : FH.PA.tj J (k:ℤ) = k := by
      apply Fin.ext
      change (((k.val:ℤ) % (J:ℤ)).toNat) = k.val
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.isLt)]; simp
    rw [kk]
  unfold FH.C86B.failedQ
  rw [hn]; simp [FH.C86B.residual]

/-- **Density locality at the retained histories.** The only input is the
scalar induction data of `RQ.outT`. -/
def DenLoc (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  ∀ {T E : Type} [Fintype T] [Fintype E] (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (t : T) (x : Pl d) (k : Fin J), (k:ℝ) ≤ u t → u t ≤ k + 1 →
    ∀ a, cl x k ∉ (Interface.scalN b ε P hor d J c R₀ N).sup a → ∀ ω ∈ Tz d J, ∀ G,
      Blind (.inl (t,x)) ((Interface.potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).val a ω G)

theorem denLoc_of {A : ℝ} {C₅ : ℝ} {h : ℕ → ℝ}
    (S : Scalars (M := keep (pmC d J P hor) (Tz d J)) (mGB d J) (moves _ _ KiB)
      (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (agrees _ _ agB) (CN.thin c A) C₅ R₀ 67 h
      (fam _ (C86Z.Physical.init b ε P hor d J c.κ)) N) : DenLoc b ε P hor d J c R₀ N := by
  intro T E _ _ u hu ρ τ t x k h0 h1
  let W := C86Z.Physical.inside P hor d J (Readout.sample u hu) ρ 0
  let H₀ := C86Z.Physical.primaryJ b ε P hor d J c.κ (Readout.sample u hu) τ 0
  have hi : InBlind (M := pmC d J P hor) (.inl (t,x) : C86Z.Coord T (Pl d) E) (cl x k) W := den_in h0 h1
  have hl := den_prim (b := b) (ε := ε) (P := P) (hor := hor) (τ := τ) (hu := hu) (x := x) h0 h1 c.κ
  have key := (stage_blind (e := (.inl (t,x) : C86Z.Coord T (Pl d) E)) (z := cl x k)
    (M := keep (pmC d J P hor) (Tz d J)) (W := resW (Tz d J) W) (H₀ := resF (Tz d J) H₀) S.hM S.hc S.th S.hok S.st
    (fun Q ω hz => hi Q ω.1 hz)
    (fun a hz => (hl a hz).mono fun θ hθ s hs ω G => hθ s (fun i k => ⟨(hs i k).s1,(hs i k).s2,(hs i k).sub,(hs i k).deep⟩) ω.1 G) N le_rfl).1
  have k1 := FH.RiskH.NP.General.cover 0 d J P hor
  let p : Pack _ (keep (pmC d J P hor) (Tz d J)) → Prop := fun x' =>
    PotBlind (.inl (t,x) : C86Z.Coord T (Pl d) E) (cl x k : (pmC d J P hor).Cell) x'.2.pot
  have key1 : p (resS (Tz d J) ⟨_,stageJ W (CN.thin c A) R₀ H₀ N⟩) := (stages k1 W H₀ (CN.thin c A) R₀ N) ▸ (show p ⟨_,_⟩ from key)
  exact FH.W13.Phys.move_thin (W := W) (c := c) A (R₀ := R₀) (H := H₀) (k := N)
    (fun s => ∀ a, cl x k ∉ s.1.1.sup a → ∀ γ ∈ Tz d J, ∀ G,
      Blind (.inl (t,x) : C86Z.Coord T (Pl d) E) (s.2.pot.val a γ G))
    (fun a hz γ hγ G => key1 a hz ⟨γ,hγ⟩ G)

/-- **`DenLoc` for the actual model from `EarlierT`.** -/
theorem denLoc {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N → DenLoc b ε P hor d J c R₀ N := by
  obtain ⟨R₁,h1,H⟩ := outT hD c hc A 8 hA
  refine ⟨R₁,h1,?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hd h4 N hN he
  obtain ⟨h,HS⟩ := H R₀ hR
  obtain ⟨C₅,S⟩ := (HS ε b P hor d J e0 hσ hd h4 Empty Empty _ _ _
    (FH.B86T.Phys.none_probes b ε hor d J (by norm_num)) N hN he).scal
  exact denLoc_of S
end FH.V84K
#print axioms FH.V84K.denLoc
