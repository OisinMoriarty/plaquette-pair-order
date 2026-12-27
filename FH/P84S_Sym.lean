/-
The primitive families correspond under every motion. With the kernels
and the prefix induction this proves the symmetry field for the actual
prefixes at zero field, for both reflections and reversal.
-/
import FH.P84S_Veto
import FH.P84S_AttachedPrefix
open FH.HI FH.HR FH.P FH.PA FH.PB FH.AR FH.R6 FH.CT FH.C FH.CN FHG
noncomputable section
namespace FH.P84S
namespace Motion
variable {m : Motion} {n : ℕ} [NeZero n] {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {κ : ℝ}
    {ρ₀ ρ : ℝ}

theorem fits_of {Z : Finset (Sl n × Fin n)} (h : SZr n n Z ⊆ m.frame n) : m.Fits Z :=
  fun _ hz => h (Gate.node_mem.mpr hz)

def Rel (m : Motion) (Z Z' : (F0B b ε P true n n κ 0).ι) : Prop :=
  SZr n n Z.val ⊆ m.frame n ∧ Z'.val = Z.val.image m.mb

theorem make (hn : 16 ≤ n) (hD : D.Good) (Z : (F0B b ε P true n n κ 0).ι)
    (h : SZr n n Z.val ⊆ m.frame n) :
    ∃ Z' : (F0B b ε P true n n κ 0).ι, Z'.val = Z.val.image m.mb := by
  refine ⟨⟨_,Z.property.1.image _,connected Z.property.2.1,?_⟩,rfl⟩
  rw [gamma hn hD (fits_of h)]
  exact Z.property.2.2

theorem star_frame {Z : Finset (Sl n × Fin n)} (h : SZr n n Z ⊆ m.frame n) :
    SZr n n (Z.image m.mb) ⊆ m.frame n := by
  rw [star_image,← m.frame_image]
  exact Finset.image_subset_image h

theorem pairs (hn : 16 ≤ n) (hD : D.Good) :
    BRel (m.Rel (b:=b) (ε:=ε) (P:=P) (κ:=κ) (n:=n))
      (fun Z => SZr n n Z.val ⊆ m.frame n) (fun Z => SZr n n Z.val ⊆ m.frame n) := by
  constructor
  · intro Z h
    obtain ⟨Z',e⟩ := make hn hD Z h
    exact ⟨Z',h,e⟩
  · intro Z' h
    obtain ⟨Z,e⟩ := make hn hD Z' h
    refine ⟨Z,?_,?_⟩
    · rw [e]; exact star_frame h
    · rw [e,image_back]
  · intro Z U V p q
    exact Subtype.ext (p.2.trans q.2.symm)
  · intro Z U V p q
    apply Subtype.ext
    rw [← image_back (m:=m) Z.val,← image_back (m:=m) U.val,← p.2,← q.2]

theorem labels (hn : 16 ≤ n) (hD : D.Good) (u : m.Cubes n P) (law : m.Lawful)
    (h₁ : 3000 ≤ ρ₀) (h₂ : 200*ρ ≤ n) (Z Z' : (F0B b ε P true n n κ 0).ι) (v : m.Rel Z Z') :
    Attached.LR (comparison u law h₁ h₂) ((famC (F0B b ε P true n n κ 0)).lab Z)
      ((famC (F0B b ε P true n n κ 0)).lab Z') := by
  rcases Z with ⟨A,h⟩
  rcases Z' with ⟨A',h'⟩
  have hA : A' = A.image m.mb := v.2
  subst A'
  have hz : m.Fits A := fits_of v.1
  refine ⟨v.1,?_,?_,(Finset.card_image_of_injective _ mb_inj).symm,
    F0B_inside b ε P true n n κ 0 _,?_⟩
  · exact star_image.trans (m.cell_image _).symm
  · obtain ⟨x,hx⟩ := h.1
    exact ⟨(x,none),Gate.node_mem.2 hx⟩
  · refine ⟨m.Link A,Equiv.refl Empty,law_link hn hD hz P κ h.2.2.1 h.2.2.2,
      fun k => Empty.elim k,?_⟩
    intro θ θ' l
    refine ⟨link_marks hn hD hz l,?_⟩
    intro s s' _ p p' hp l₁ l₂ y
    obtain ⟨y,rfl⟩ := y
    exact value hn hD hz l P κ hp l₁ l₂

theorem family (hn : 16 ≤ n) (hD : D.Good) (u : m.Cubes n P) (law : m.Lawful)
    (h₁ : 3000 ≤ ρ₀) (h₂ : 200*ρ ≤ n) :
    Attached.FR (comparison u law h₁ h₂) (famC (F0B b ε P true n n κ 0))
      (famC (F0B b ε P true n n κ 0)) m.Rel :=
  ⟨pairs hn hD,labels hn hD u law h₁ h₂⟩
end Motion

/-- **The field `sym`**, for every required prefix. -/
theorem sym [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : FH.PA.CstF}
    {Cf : ℝ → ℝ} {t₁ : FHG.Fix3 → FHG.Thr} (h₁ : FH.R6.CstB6 Cf D cst t₁) :
    FH.SY.SymR D b cst :=
  Attached.sym_of_local hD h₁ 3000 fun _ _ _ _ _ _ _ _ r _ _ hA s =>
    r.bridge_primitive s hA _
      ⟨_,Motion.family (by have := s.size; omega) hD _ _ hA s.high⟩
end FH.P84S
#print axioms FH.P84S.Motion.family
#print axioms FH.P84S.sym
