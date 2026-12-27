/-
V84K_Wire. `C86Q.Final.NeedFieldU` from three open propositions:

  NeedTie      the exact identity `JTie` for the a/z/l family of W17_
  NeedAt C3    `Clause3` at the call sites of h13
  NeedAt C4    `Clause4` at the call sites of h13

Everything else is discharged: F from `K8.with_book`, `Core` from
`W13L.Phys.core_call`, |g| ≤ |Λ|^5 from Lemma H.11, the choice of `Rates`
(the largest of the asked lower bounds, sample 1), the numbers (V84K_Num).

STATUS: NeedTie, NeedAt C3, NeedAt C4 ARE DEFINITIONS, INPUT.
`needField_of`, `needFieldU_of` are proved, CONDITIONAL on them.

`NeedAt S` is the form for one statement S on the book; `NeedAt.and`,
`NeedAt.mono` combine such statements, with their own constants and thresholds.
-/
import FH.V84K_Num
import FH.V84K_Items
import FH.W13L_Use
import FH.K8_Wire
import FH.Q84K_H11

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84KW
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q
open FH.C86Q.Wire (Call Zc le2 H9T RestT Sums)
open FH.W14 (coupA)
open FH.W17
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)
open FH.Q84 (Rates Field costs)

/-- a statement on one book, for the couplings `coupA` -/
abbrev Stat (D : Local) := ∀ (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (L J : ℕ) [NeZero L] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
  (_ : 2 ≤ L), J86.Book L J (Lab' b ε P hor L J c R₀ N) → (HI.Link L → HI.Site L → ℝ) → (HI.Link L → ℝ) → J86D.Join.Costs → Prop

/-- the constants which the clauses may ask to be large -/
def Big (k : ℝ) (cs : J86D.Join.Costs) : Prop :=
  k ≤ cs.density ∧ k ≤ cs.current ∧ k ≤ cs.product ∧ k ≤ cs.primitive ∧ k ≤ cs.linked

theorem Big.mono {k k' : ℝ} {cs} (h : k ≤ k') (B : Big k' cs) : Big k cs :=
  ⟨h.trans B.1, h.trans B.2.1, h.trans B.2.2.1, h.trans B.2.2.2.1, h.trans B.2.2.2.2⟩

variable [FHGR.U.Item3] {D : Local}

/-- S holds at every call site, for every nonnegative F with the local (H8),
every g of (H17) and offset d ≤ |Λ|^5, and all costs above a constant k that
is chosen before R₀. (H12) is available through `RestT`. -/
def NeedAt (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) (S : Stat D) : Prop :=
  ∀ c₀ Cβ : ℝ, 0 < c₀ → c₀ < Cβ → ∀ A : ℝ, 0 ≤ A → ∀ M : ℝ, 2 ≤ M →
    ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ →
      ∀ (Cs : ℝ → ℝ → ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
        (∀ Df Λ r₀ ε₀, 0 < Cs Df Λ r₀ ε₀) → (∀ Df Λ r₀ ε₀, Tendsto (e Df Λ r₀ ε₀) atTop (𝓝 0)) →
        ∃ (k : ℝ → ℝ → ℝ → ℝ → ℝ) (t : Thr), ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
          ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)]
            (h : Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n),
            RestT b ε (Pm' D F { q with ε := ε } μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L) (coupA b ε hor L (le2 h.four)) (le2 h.four)
              (Cs q.Df q.Λ q.r₀ q.ε₀) (e q.Df q.Λ q.r₀ q.ε₀ q.R₀) M (Nn L ^ 40)⁻¹ →
            ∀ (f : (Interface.scalN b ε (Pm' D F { q with ε := ε } μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L)).ι → ℝ)
              (hf : ∀ a, 0 ≤ f a), V84K.LDom b ε (Pm' D F { q with ε := ε } μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L) 8 f →
            ∀ (a : HI.Site L) (u : ℝ), PU a u → ∀ g : HI.Link L → HI.Site L → ℝ, FH.Q84M.PartOf HY.prof a u g →
              ∀ d : HI.Link L → ℝ, (∀ i, |d i| ≤ (Nn L)^5) → ∀ cs : J86D.Join.Costs, Big (k q.Df q.Λ q.r₀ q.ε₀) cs →
                S b ε (Pm' D F { q with ε := ε } μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L) (le2 h.four) (book f hf) g d cs

def C3 : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  V84K.Clause3 (coupA b ε hor L h₂) h₂ B (J86.E.nearby J) g d cs (fun e => (2,e)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂)
def C4 : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g d cs =>
  V84K.Clause4 (coupA b ε hor L h₂) h₂ B (J86.E.nearby J) g d cs (fun e => (0,e)) (ro3 b ε hor L h₂) (ve3 b ε hor L h₂)

section comb
variable {rk : FHG.RankRule} {b : SBas D} {cst : CstF} {hor : Bool} {S S' : Stat D}
theorem NeedAt.mono (h : NeedAt rk b cst hor S)
    (i : ∀ b ε P hor L J [NeZero L] [NeZero J] c R₀ N h₂ B g d cs, S b ε P hor L J c R₀ N h₂ B g d cs → S' b ε P hor L J c R₀ N h₂ B g d cs) :
    NeedAt rk b cst hor S' := by
  intro c₀ Cβ h0 h1 A hA M hM F hF hτ Cs e hC he
  obtain ⟨k,t,h⟩ := h c₀ Cβ h0 h1 A hA M hM F hF hτ Cs e hC he
  refine ⟨k,t,fun q => ?_⟩
  obtain ⟨L1,h⟩ := h q
  exact ⟨L1,fun ε ok L _ hL μ m n _ hc hr f hf hl a u hu g hg d hd cs hk =>
    i _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h ε ok L hL μ m n hc hr f hf hl a u hu g hg d hd cs hk)⟩

theorem NeedAt.and (h : NeedAt rk b cst hor S) (h' : NeedAt rk b cst hor S') :
    NeedAt rk b cst hor fun b ε P hor L J _ _ c R₀ N h₂ B g d cs => S b ε P hor L J c R₀ N h₂ B g d cs ∧ S' b ε P hor L J c R₀ N h₂ B g d cs := by
  intro c₀ Cβ h0 h1 A hA M hM F hF hτ Cs e hC he
  obtain ⟨k,t,h⟩ := h c₀ Cβ h0 h1 A hA M hM F hF hτ Cs e hC he
  obtain ⟨k',t',h'⟩ := h' c₀ Cβ h0 h1 A hA M hM F hF hτ Cs e hC he
  refine ⟨fun a l r e => max (k a l r e) (k' a l r e),t.sup t',fun q => ?_⟩
  obtain ⟨L1,h⟩ := h q
  obtain ⟨L2,h'⟩ := h' q
  exact ⟨max L1 L2,fun ε ok L _ hL μ m n _ hc hr f hf hl a u hu g hg d hd cs hk =>
    ⟨h ε ok.left L ((le_max_left _ _).trans hL) μ m n hc hr f hf hl a u hu g hg d hd cs (hk.mono (le_max_left _ _)),
     h' ε ok.right L ((le_max_right _ _).trans hL) μ m n hc hr f hf hl a u hu g hg d hd cs (hk.mono (le_max_right _ _))⟩⟩
end comb

/-- **INPUT.** the exact identity for the a/z/l family and its cuts, at the call sites -/
def NeedTie (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) : Prop :=
  ∀ c₀ Cβ : ℝ, 0 < c₀ → c₀ < Cβ → ∀ A : ℝ, 0 ≤ A → ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ →
    ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
      ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)]
        (h : Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n),
        FH.W13.L.Phys.JTie b ε μ hor (Pm' D F { q with ε := ε } μ m) L (2*L*n) (cq cst F q) q.R₀
          (ro3 b ε hor L (le2 h.four)) (ve3 b ε hor L (le2 h.four)) (Jd F q L) (fun _ => op3 b ε (Pm' D F { q with ε := ε } μ m) hor L (le2 h.four))

/-- a threshold for constants, total -/
def radR (D : Local) (hD : D.Good) (A : ℝ) (hA : 0 ≤ A) (c : Cst) : ℝ :=
  if hc : c.Ok then max (FH.V84KF.field_use hD c hc A hA).choose (FH.K8.with_book hD c hc A 8 hA).choose else 1

variable {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr} {hor : Bool}

set_option maxHeartbeats 4000000 in
/-- **`Final.NeedField`**, CONDITIONAL on `NeedTie`, `NeedAt C3`, `NeedAt C4` -/
theorem needField_of (hD : D.Good) (h1 : CstB6 CN.C40 D cst t1) (hLC : FH.CN.CstLC D cst t1)
    (h4 : FH.RiskH.NP.SimplePath.TestBridge D b cst rk t4) (h5 : ∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t)
    (Clow : ℝ) (hCl : 0 < Clow) (hlc : FH.HY.LCin rk (FH.P.modelP D (FH.R6.prefB D b cst)) Clow)
    (nt : NeedTie rk b cst hor) (n3 : NeedAt rk b cst hor C3) (n4 : NeedAt rk b cst hor C4) :
    FH.C86Q.Final.NeedField hD rk b cst hor := by
  intro c₀ Cβ h0 h01 A hA M hM M2 F hF hτ Cs e hC he
  obtain ⟨tt,nt⟩ := nt c₀ Cβ h0 h01 A hA F hF hτ
  obtain ⟨k,tc,nc⟩ := (n3.and n4) c₀ Cβ h0 h01 A hA M M2 F hF hτ Cs e hC he
  obtain ⟨tk,co⟩ := FH.W13.L.Phys.core_call hD h1 hLC h4 h5 Clow hCl hlc hor c₀ Cβ A F hF hτ
  obtain ⟨Kg,Kg0,hKg⟩ := FH.J86S.pointwise FH.Q84.H_11_prof
  let kk : ℝ → ℝ → ℝ → ℝ → ℝ := fun a l r e => max 1 (k a l r e)
  have k1 : ∀ a l r e, 0 ≤ kk a l r e := fun a l r e => zero_le_one.trans (le_max_left _ _)
  let rr : ℝ → ℝ → ℝ → ℝ → Rates := fun a l r e' =>
    ⟨Cs a l r e', 1/2, 3, kk a l r e', kk a l r e', kk a l r e', kk a l r e', kk a l r e', 1,
      hC a l r e', by norm_num, by norm_num, k1 a l r e', k1 a l r e', k1 a l r e', k1 a l r e', k1 a l r e', zero_le_one⟩
  let tl : Thr := ⟨0, fun a l r e => radR D hD A hA (cst F a l r e), 1, zero_lt_one⟩
  refine ⟨rr, ((tt.sup tc).sup tk).sup tl, fun a l r e' => ⟨rfl,rfl,le_rfl⟩, fun q => ?_⟩
  obtain ⟨Lt,nt⟩ := nt q
  obtain ⟨Lc,nc⟩ := nc q
  obtain ⟨Lo,co⟩ := co q
  refine ⟨max (max Lt Lc) (max Lo (max ⌈Kg⌉₊ ⌈D.τ⁻¹⌉₊)), fun ε ok L _ hL μ m n _ h => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨l1,l2⟩,l3,l4,l5⟩ := hL
  intro P c Q p rest ν U B law
  have hc : (cq cst F q).Ok := h.cstOk
  have hR : radR D hD A hA (cq cst F q) ≤ q.R₀ := ok.right.R.2
  unfold radR at hR
  rw [dif_pos hc, max_le_iff] at hR
  have hσ : 3 * P.σ ≤ 1 := FH.C86Q.sigma_fix hF.ok { q with ε := ε } μ m
  have hPτ : P.τ = D.τ := by first | rfl | exact hτ
  have hP0 : 0 ≤ P.τ := by rw [hPτ]; exact hD.τpos.le
  obtain ⟨f,hf,hl,-⟩ := (FH.K8.with_book hD (cq cst F q) hc A 8 hA).choose_spec.2 q.R₀ hR.2 ε b P hor L (2*L*n) ok.right.e.1 hσ
    h.even h.four (Jd F q L) h.early
  refine ⟨f, hf, ℕ, V84K.events P (2*L*n) c q.R₀ (Jd F q L) (coupA b ε hor L (le2 h.four)) (le2 h.four), hl.2, ?_⟩
  intro a u hu g hg d hd
  have ct := co ε ok.left.right L l3 μ m n h Empty _ (noRead (2*L*n)) _ _ _ (probes3_none hD (le2 h.four))
    (nt ε ok.left.left.left L l1 μ m n h)
  have hx := FH.V84KF.nn_ge h.four
  have LN : (L:ℝ) ≤ Nn L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast (by have := h.four; omega : 1 ≤ L)
    unfold Nn; nlinarith
  have x5 : Nn L ≤ Nn L ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hK : (1:ℝ) ≤ Nn L ^ 5 := by linarith
  have hgK : ∀ i x, |g i x| ≤ Nn L ^ 5 := fun i x => (hKg L h.even a u hu g hg i x).trans
    (((Nat.le_ceil Kg).trans (by exact_mod_cast l4)).trans (LN.trans x5))
  have big : Big (k q.Df q.Λ q.r₀ q.ε₀) (costs D hD hM F.νt (rr q.Df q.Λ q.r₀ q.ε₀)) :=
    ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
  obtain ⟨c3,c4⟩ := nc ε ok.left.left.right L l2 μ m n h rest f hf hl a u hu g hg d hd _ big
  have hb : 1 ≤ Nn L * (D.τ * ((2*L*n : ℕ):ℝ)) := by
    have t0 := hD.τpos
    have a1 : D.τ⁻¹ ≤ Nn L := ((Nat.le_ceil _).trans (by exact_mod_cast l5)).trans LN
    have a2 : (1:ℝ) ≤ ((2*L*n : ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (2*L*n))
    have a3 : 1 ≤ Nn L * D.τ := by rwa [inv_le_iff_one_le_mul₀ t0] at a1
    rw [← mul_assoc]; nlinarith
  have fin := (FH.V84KF.field_use hD (cq cst F q) hc A hA).choose_spec.2 q.R₀ hR.1 ε μ b P hor L (2*L*n) ok.right.e.1 hσ hP0 h.even h.four
    (Jd F q L) h.stage h.early (le2 h.four) f hf hl _ ct g d (Nn L ^ 5) hK hgK hd (costs D hD hM F.νt (rr q.Df q.Λ q.r₀ q.ε₀))
    (le_max_left _ _) (FH.V84KF.num_sample h.four) (FH.V84KF.num_third h.four hb) (FH.V84KF.num_fourth h.four hb) c3 c4 q.R₀
  have ej : ((2*L*n : ℕ):ℝ) = 2*L*n := by push_cast; ring
  rw [ej] at fin
  exact fin

omit [FHGR.U.Item3] in
/-- **`Final.NeedFieldU`** from the three open propositions for all constants -/
theorem needFieldU_of (hor : Bool)
    (nt : FH.C86Q.Final.ForAll fun I D hD cst => @NeedTie I D FH.RZ.RK (FH.RZ.bs hD) cst hor)
    (n3 : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor C3)
    (n4 : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor C4) :
    FH.C86Q.Final.NeedFieldU hor := by
  obtain ⟨C1,nt⟩ := nt
  obtain ⟨C2,n3⟩ := n3
  obtain ⟨C3',n4⟩ := n4
  refine ⟨fun x => max (max (C1 x) (C2 x)) (max (C3' x) (R6.CN.C40 x)), fun T D hD cst S K ru => ?_⟩
  have S1 := nt T D hD cst (S.mono fun _ => (le_max_left _ _).trans (le_max_left _ _)) K ru
  have S2 := n3 T D hD cst (S.mono fun _ => (le_max_right _ _).trans (le_max_left _ _)) K ru
  have S3 := n4 T D hD cst (S.mono fun _ => (le_max_left _ _).trans (le_max_right _ _)) K ru
  obtain ⟨t,h1,h2⟩ := (S.mono (Cf := R6.CN.C40) fun _ => (le_max_right _ _).trans (le_max_right _ _)).cb
  letI := FH.R5.item3 T
  obtain ⟨t4,h4⟩ := K.lcb
  obtain ⟨Clow,hCl,hlc⟩ := K.lcin
  exact needField_of hD h1 h2 h4 K.topL Clow hCl hlc S1 S2 S3
end FH.V84KW
#print axioms FH.V84KW.needField_of
#print axioms FH.V84KW.needFieldU_of
