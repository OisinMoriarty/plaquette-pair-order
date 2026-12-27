/-
The outputs of H.6 for the actual torus from `EarlierT` (hence from `TestBridge`,
`RQ.region_of_test`), at every retained history: moments, corrections, (H8).
The bounds precede the volume, the stage number and the probes, as in `B86T_Phys`.
-/
import FH.RQ_Region
import FH.RQ_Keep
import FH.B86T_Phys
import FH.C86Q_Local
open MeasureTheory Filter
set_option linter.unusedVariables false
noncomputable section
namespace RQ
open FH Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13 FH.RiskH
open FH.C86Z FH.C86Z.Physical FH.RiskH.NP.Part
open FH.W13.Phys (stage_thin move_thin B0 cW)
open FH.B86T (Books Book up size size_sum src src_lt src_val)

theorem books_keep {M : PM} {S : Set M.Hist} {E : M.Ext → Prop} (v : Cover M 0 S E) {F : Fam M 0} {c : Cst} {R₀ : ℝ}
    {h : ℕ → ℝ} {N : ℕ} (B : Books c R₀ (fam S F) h N) : Books c R₀ F h N := by
  intro j hj
  have k := B j hj
  unfold up at k
  rw [v.stage] at k
  exact ⟨⟨⟨k.geo.gx.cell_card,k.geo.gx.col⟩,k.geo.mass,k.geo.near,k.geo.diam⟩,k.pos,k.ble,k.decay,k.r1,k.cv⟩

theorem books_thin {M : PM} {F : Fam M 0} {c : Cst} (A : ℝ) {R₀ : ℝ} {h : ℕ → ℝ} {N : ℕ}
    (B : Books (CN.thin c A) R₀ F h N) : Books c R₀ F h N := by
  intro j hj
  have k := B j hj
  unfold up at k
  rw [stage_thin] at k
  exact ⟨⟨k.geo.gx,k.geo.mass,k.geo.near,k.geo.diam⟩,k.pos,k.ble,k.decay,k.r1,k.cv⟩

/-- the results of the recursion at the retained histories, for one probe family -/
structure OutT {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    {T E : Type} [Fintype T] [Fintype E] (c : Cst) (A R₀ : ℝ) (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (h : ℕ → ℝ) (N : ℕ) : Prop where
  scal : ∃ C₅, Scalars (M := keep (pmC d J P hor) (NP.General.chosen 0 d J)) (mGB d J) (moves _ _ KiB)
    (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (agrees _ _ agB) (CN.thin c A) C₅ R₀ 67 h (fam _ (init b ε P hor d J c.κ)) N
  books : Books c R₀ (init b ε P hor d J c.κ) h N
  correction : ∀ j < N, ∀ a : {a // Elig (2^j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a)},
    ∀ ω ∈ NP.General.chosen 0 d J, ∀ G,
    (correctionJ (inside P hor d J r ρ 0) (Interface.potN b ε P hor d J c R₀ r ρ τ j)
      ((torus b ε P hor d J c.κ r ρ τ c R₀ j 0).fam.lab a.1) (c.Rj R₀ j) ω G).mass ≤
    c.Rj R₀ j ^ 67 * (FH.B86A.liftA (h j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a.1)).book c.c₀
  moments : ∀ j < N, ∀ a : {a // Elig (2^j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a)},
    TrialT (NP.General.chosen 0 d J) (inside P hor d J r ρ 0) (Interface.potN b ε P hor d J c R₀ r ρ τ j)
      ((torus b ε P hor d J c.κ r ρ τ c R₀ j 0).fam.lab a.1) (c.Rj R₀ j)
  value : ∀ a, ∀ ω ∈ NP.General.chosen 0 d J, ∀ G,
    ((Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω G).mass ≤ size c R₀ (init b ε P hor d J c.κ) h N a

set_option maxHeartbeats 3000000 in
theorem outT {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ,
      ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ B → ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N →
      OutT b ε P hor d J c A R₀ r ρ τ h N := by
  have hc' := CN.thin_ok hc hA
  obtain ⟨R₁,h1,H⟩ := scalars hc' 67 (B0 B) R6.c5 (le_max_left _ _)
  let C := max 1 (cW c.Cv B)
  refine ⟨max R₁ (absorb (CN.thin c A) (growth (C+8*c.Cv))),h1.trans (le_max_left _ _),fun R₀ hR => ?_⟩
  obtain ⟨h,h0,HS⟩ := H R₀ ((le_max_left _ _).trans hR)
  refine ⟨h,?_⟩
  intro ε b P hor d J _ _ e0 hσ hd h4 T E _ _ r ρ τ hp N hN he
  have v := he 0 hN
  have cov := NP.General.cover 0 d J P hor
  have S := HS (M := keep (pmC d J P hor) (NP.General.chosen 0 d J)) (mGB d J) (moves _ _ KiB)
    (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (agrees _ _ agB) (fam _ (init b ε P hor d J c.κ)) N v.md v.hk
    fun j hj => by rw [stage_thin]; exact (he j hj).st
  have hw : ∀ j < N, Weights C (Cst.Rj (CN.thin c A) R₀ j) KiB (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (inside P hor d J r ρ 0) :=
    fun j hj => FH.W13.Phys.weights hp hσ (by omega) (zero_le_one.trans hc.v) (fun a u hu => v.md.geo.ball_card a u hu)
      (FH.R6.Rj1 hc' v.th.h1 j) (le_max_right _ _)
  have st := FH.W13.Phys.start (P := P) (J := J) hD e0 hd h4 (FH.B86S.slack_ok hc).1 hp
  rw [← h0] at st
  have o := outputs cov S (le_max_left _ _) ((le_max_right R₁ _).trans hR) le_rfl
    (inside_proj P hor d J r ρ) (FH.W13.Phys.in_reg (P := P) hp) hw st
  have o' : ∀ j < N, ∀ a, Elig (2^j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a) →
      (∀ ω ∈ NP.General.chosen 0 d J, ∀ G, (correctionJ (inside P hor d J r ρ 0)
        (stageJ (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) j).pot
        ((stageJ (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) j).fam.lab a) (c.Rj R₀ j) ω G).mass ≤
        c.Rj R₀ j^67 * (FH.B86A.liftA (h j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a)).book c.c₀) ∧
      TrialT (NP.General.chosen 0 d J) (inside P hor d J r ρ 0)
        (stageJ (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) j).pot
        ((stageJ (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) j).fam.lab a) (c.Rj R₀ j) :=
    fun j hj => move_thin (W := inside P hor d J r ρ 0) (c := c) A (R₀ := R₀) (H := primaryJ b ε P hor d J c.κ r τ 0) (k := j) (fun s =>
      ∀ a, Elig (2^j) (s.1.2.lab a) →
        (∀ ω ∈ NP.General.chosen 0 d J, ∀ G, (correctionJ (inside P hor d J r ρ 0) s.2.pot (s.2.fam.lab a) (c.Rj R₀ j) ω G).mass ≤
          c.Rj R₀ j^67 * (FH.B86A.liftA (h j) (s.1.2.lab a)).book c.c₀) ∧
        TrialT (M := pmC d J P hor) (NP.General.chosen 0 d J) (inside P hor d J r ρ 0) s.2.pot (s.2.fam.lab a) (c.Rj R₀ j)) (o j hj)
  refine ⟨⟨_,S⟩,books_thin A (books_keep cov (FH.B86T.books S)),fun j hj a => (o' j hj a.1 a.2).1,
    fun j hj a => (o' j hj a.1 a.2).2,fun a ω hω G => ?_⟩
  have e := src_val (inside P hor d J r ρ 0) (primaryJ b ε P hor d J c.κ r τ 0) (c := c) (R₀ := R₀) (N := N) a ω G
  refine (congrArg Jet.mass e).trans_le ?_
  exact (o' _ (src_lt a) _ (src c R₀ _ N a).2.2).1 ω hω G

/-- (H8) at the retained histories, with bounds which precede the probes -/
theorem h8T {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N → 1 ≤ B →
      ∃ f : (stage c R₀ (init b ε P hor d J c.κ) N).1.ι → ℝ,
        (∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
          Interface.Probes b ε hor d J r ρ τ B → ∀ a, ∀ ω ∈ NP.General.chosen 0 d J, ∀ G,
            ((Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω G).mass ≤ f a) ∧
        ∀ (k i : ℕ) (z : RC d J) (S : Finset (stage c R₀ (init b ε P hor d J c.κ) N).1.ι),
          FH.B86T.Large (FH.B86T.jetC c.Cv k) (67+9+k) c.ν R₀ →
          (∀ a ∈ S, i ≤ (stage c R₀ (init b ε P hor d J c.κ) N).1.gen a ∧ z ∈ (stage c R₀ (init b ε P hor d J c.κ) N).1.sup a) →
          ∑ a ∈ S, (1 + (pmC d J P hor).diam ((stage c R₀ (init b ε P hor d J c.κ) N).1.sup a))^k * f a ≤
            FH.HR.dlt (FH.B86T.jetC c.Cv k) 67 c.ν c.ϱ R₀ i k := by
  obtain ⟨R₁,h1,H⟩ := outT hD c hc A B hA
  refine ⟨R₁,h1,fun R₀ hR => ?_⟩
  obtain ⟨h,HS⟩ := H R₀ hR
  intro ε b P hor d J _ _ e0 hσ hd h4 N hN he hB
  have o := HS ε b P hor d J e0 hσ hd h4 Empty Empty _ _ _ (FH.B86T.Phys.none_probes b ε hor d J hB) N hN he
  exact ⟨size c R₀ _ h N,fun T E _ _ r ρ τ hp => (HS ε b P hor d J e0 hσ hd h4 T E r ρ τ hp N hN he).value,
    fun k i z S hL hS => size_sum hc o.books k i z S hL hS⟩

/-- `C86Q.LocatedL` at the retained histories -/
theorem locatedT {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N →
      ∀ (q : FH.C86Q.Couplings b ε hor d) (h₂ : 2 ≤ d), FH.W13.Repairs.LocalC q →
      ∀ (E : Type) [Fintype E] (F : FH.C86Q.Wins d E) (k : Fin J) (e : E), 0 ≤ F.lo e → F.hi e ≤ 1 →
      ∀ a, FH.C86Q.cel (F.li e) k ∉ (stage c R₀ (init b ε P hor d J c.κ) N).1.sup a →
        ∀ γ ∈ NP.General.chosen 0 d J, ∀ G (u : Slot (C86Z.Coord Empty (Pl d) E)), (∃ j, u j = some (.inr e)) →
          (Interface.potN b ε P hor d J c R₀ (FH.C86Q.noRead J) (F.O q h₂ k) (F.V q h₂ k) N).val a γ G u = 0 := by
  obtain ⟨R₁,h1,H⟩ := outT hD c hc A 8 hA
  refine ⟨R₁,h1,?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hd h4 N hN he q h₂ hq E _ F k e hlo hhi
  obtain ⟨h,HS⟩ := H R₀ hR
  obtain ⟨C₅,S⟩ := (HS ε b P hor d J e0 hσ hd h4 Empty Empty _ _ _
    (FH.B86T.Phys.none_probes b ε hor d J (by norm_num)) N hN he).scal
  let T := NP.General.chosen 0 d J
  let W := C86Z.Physical.inside P hor d J (FH.C86Q.noRead J) (F.O q h₂ k) 0
  let H₀ := C86Z.Physical.primaryJ b ε P hor d J c.κ (FH.C86Q.noRead J) (F.V q h₂ k) 0
  have hi : FH.C86Q.InBlind (M := pmC d J P hor) (.inr e : C86Z.Coord Empty (Pl d) E) (FH.C86Q.cel (F.li e) k) W :=
    FH.C86Q.in_blind hlo hhi
  have hl := FH.C86Q.prim_blind (P := P) (J := J) (h₂ := h₂) (k := k) hD hq hlo hhi c.κ
  have key := (FH.C86Q.stage_blind (e := (.inr e : C86Z.Coord Empty (Pl d) E)) (z := FH.C86Q.cel (F.li e) k)
    (M := keep (pmC d J P hor) T) (W := resW T W) (H₀ := resF T H₀) S.hM S.hc S.th S.hok S.st
    (fun Q ω hz => hi Q ω.1 hz)
    (fun a hz => (hl a hz).mono fun θ hθ s hs ω G => hθ s (fun i k => ⟨(hs i k).s1,(hs i k).s2,(hs i k).sub,(hs i k).deep⟩) ω.1 G) N le_rfl).1
  have k1 := FH.RiskH.NP.General.cover 0 d J P hor
  let p : Pack _ (keep (pmC d J P hor) T) → Prop := fun x =>
    FH.C86Q.PotBlind (.inr e : C86Z.Coord Empty (Pl d) E) (FH.C86Q.cel (F.li e) k : (pmC d J P hor).Cell) x.2.pot
  have key1 : p (resS T ⟨_,stageJ W (CN.thin c A) R₀ H₀ N⟩) := (stages k1 W H₀ (CN.thin c A) R₀ N) ▸ (show p ⟨_,_⟩ from key)
  have key2 := move_thin (W := W) (c := c) A (R₀ := R₀) (H := H₀) (k := N)
    (fun s => ∀ a, FH.C86Q.cel (F.li e) k ∉ s.1.1.sup a → ∀ γ ∈ T, ∀ G,
      FH.C86Q.Blind (.inr e : C86Z.Coord Empty (Pl d) E) (s.2.pot.val a γ G))
    (fun a hz γ hγ G => key1 a hz ⟨γ,hγ⟩ G)
  intro a hz γ hγ G u hu
  exact key2 a hz γ hγ G u hu

/-- every law which is absolutely continuous for the path measure at rate zero lives on the retained histories -/
theorem retained {P : Params} (hor : Bool) {d J : ℕ} [NeZero d] [NeZero J] {ν : Measure (HB d J)} (hν : ν ≪ muB P J 0 ∅) :
    ∀ᵐ ω ∂ν, ω ∈ NP.General.chosen 0 d J := hν.ae_le ((NP.General.cover 0 d J P hor).mu ∅)
end RQ
#print axioms RQ.outT
#print axioms RQ.h8T
#print axioms RQ.locatedT
#print axioms RQ.retained
