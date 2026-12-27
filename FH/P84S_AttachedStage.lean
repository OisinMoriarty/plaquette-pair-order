/-
Zero-field specialization with the attached-mark hypothesis of the five label constructors and the
stage induction in CN_IsoL and CN_IsoS. All support and size
conditions are the original CN.SInv at the original C.stage.
-/
import FH.P84S_AttachedKernel
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84S.Attached
open FH.C Classical
open FH.CN (TrC BRel Mono Near SInv)
open FH.P84S.Fixed (LocI PR TQ ZeroFld subW dis trQ on_eq I_eq fail_eq)
section
variable {M M' : PM} {g R₁ R₂ : ℝ} (I : LocI M M' g R₁ R₂)
theorem MR_bi {n : ℕ} {G : Fin n → ML M} {G' : Fin n → ML M'} (h : ∀ i, I.MR (G i) (G' i)) : I.MR (Finset.univ.biUnion G) (Finset.univ.biUnion G') := by
  have : ∀ J : Finset (Fin n), I.MR (J.biUnion G) (J.biUnion G') := fun J => by
    induction J using Finset.induction_on with
    | empty => simpa using I.M0
    | insert i J hi ih => rw [Finset.biUnion_insert, Finset.biUnion_insert]; exact I.Mu _ _ _ _ (h i) ih
  exact this _
variable {U : Pot M} {U' : Pot M'} {F : Fam M g} {F' : Fam M' g} {ru : U.ι → U'.ι → Prop} {rf : F.ι → F'.ι → Prop} (hU : PR I U U' ru) (hF : FR I F F' rf)
  {R : ℝ} {W : ℕ} (r1 : R₁ ≤ R) (r2 : R ≤ R₂) (r0 : 0 ≤ R) (v : SInv U F R W) (v' : SInv U' F' R W) (j : ℕ) (c₀ ε' : ℝ)
/-- labels -/
theorem el_eq {L : Label M g} {L' : Label M' g} (h : LR I L L') : Elig W L ↔ Elig W L' := by unfold Elig; rw [h.m]
include hU hF r1 r2 r0 v v'
/-- `G_A` for eligible labels of the families -/
theorem GA_F {a a'} (h : rf a a') (e : Elig W (F.lab a)) (b4 : M.B (F.lab a).anchor (4 * R) ⊆ I.W) {p p'} (hp : I.HR (M.B (F.lab a).anchor (4 * R)) p p') (y : ZeroFld) : GA U (F.lab a) R y p.1 p.2 = GA U' (F'.lab a') R y p'.1 p'.2 :=
  GA_eq I (hF.lab a a' h) hU r1 r2 r0 v.mono v'.mono (v.small a e) b4 (v.near _) (v'.near _) hp y
/-- the relation between the indices of `V` and `V'` -/
def rV (rf : F.ι → F'.ι → Prop) (I : LocI M M' g R₁ R₂) (R : ℝ) (W : ℕ) (u : {a : F.ι // Elig W (F.lab a)}) (u' : {a : F'.ι // Elig W (F'.lab a)}) : Prop := rf u.1 u'.1 ∧ M.B (F.lab u.1).anchor (4 * R) ⊆ I.W
/-- **`V` corresponds** -/
theorem V_PR : PR I (Vpot U F R W j) (Vpot U' F' R W j) (rV rf I R W) where
  bi := {
    tot := fun u hu => by
      have hu : M.B (F.lab u.1).anchor (4 * R) ⊆ I.W := hu
      obtain ⟨a', h⟩ := hF.bi.tot u.1 ((v.small _ u.2).trans ((v.mono _ _ _ (by linarith)).trans hu))
      exact ⟨⟨a', (el_eq I (hF.lab _ _ h)).1 u.2⟩, h, hu⟩
    tot' := fun u' hu => by
      have hu : M'.B (F'.lab u'.1).anchor (4 * R) ⊆ I.W' := hu
      obtain ⟨a, h⟩ := hF.bi.tot' u'.1 ((v'.small _ u'.2).trans ((v'.mono _ _ _ (by linarith)).trans hu))
      exact ⟨⟨a, (el_eq I (hF.lab _ _ h)).2 u'.2⟩, h, I.B2 _ _ _ (anc I (hF.lab _ _ h)) hu⟩
    fn := fun a a' b' h h' => Subtype.ext (hF.bi.fn _ _ _ h.1 h'.1)
    ij := fun a b a' h h' => Subtype.ext (hF.bi.ij _ _ _ h.1 h'.1) }
  sub := fun u u' h => ⟨h.2, I.B1 _ _ _ (anc I (hF.lab _ _ h.1)) h.2⟩
  val := fun u u' h p p' hp y => GA_F I hU hF r1 r2 r0 v v' h.1 u.2 h.2 hp y
/-- `1 - e^{-V[Q]}` -/
theorem res_eq {b b'} (hb : I.AR b b') (b32 : M.B b (32 * R) ⊆ I.W) {Q Q'} (hQ : I.CR Q Q') (hc : M.cells Q ⊆ M.B b (2 * R)) {p p'} (hp : I.HR (M.B b (32 * R)) p p') (y : ZeroFld) :
    resF U F R W j Q y p.1 p.2 = resF U' F' R W j Q' y p'.1 p'.2 := by
  have b2 : M.B b (2 * R) ⊆ I.W := (v.mono _ _ _ (by linarith)).trans b32
  unfold resF
  rw [on_eq I (V_PR I hU hF r1 r2 r0 v v' j) hQ b32 (fun u hu => v.far _ _ fun h => hu (Finset.disjoint_of_subset_right hc h)) (fun u' hu => ?_) hp y]
  refine (v'.far _ b' fun h => hu ?_).trans ?_
  · rw [(I.cc _ _ hQ).2]; rw [I.B1 _ _ _ hb b2] at h
    exact Finset.disjoint_of_subset_right (Finset.image_subset_image hc) h
  · rw [I.B1 _ _ _ hb b32]; exact subW I b32
/-! ## sums of potentials -/
omit hF r1 r2 r0 v v' in
theorem add_PR {V : Pot M} {V' : Pot M'} {rv : V.ι → V'.ι → Prop} (hV : PR I V V' rv) : PR I (U.add V) (U'.add V') (Sum.LiftRel ru rv) where
  bi := {
    tot := by
      rintro (u | u) hu
      · obtain ⟨u', h⟩ := hU.bi.tot u hu; exact ⟨.inl u', .inl h⟩
      · obtain ⟨u', h⟩ := hV.bi.tot u hu; exact ⟨.inr u', .inr h⟩
    tot' := by
      rintro (u | u) hu
      · obtain ⟨u', h⟩ := hU.bi.tot' u hu; exact ⟨.inl u', .inl h⟩
      · obtain ⟨u', h⟩ := hV.bi.tot' u hu; exact ⟨.inr u', .inr h⟩
    fn := by
      rintro _ _ _ (h | h) (h' | h')
      · rw [hU.bi.fn _ _ _ h (by assumption)]
      · rw [hV.bi.fn _ _ _ h (by assumption)]
    ij := by
      rintro _ _ _ (h | h) (h' | h')
      · rw [hU.bi.ij _ _ _ h (by assumption)]
      · rw [hV.bi.ij _ _ _ h (by assumption)] }
  sub := by
    rintro _ _ (h | h)
    · exact hU.sub _ _ h
    · exact hV.sub _ _ h
  val := by
    rintro _ _ (h | h) p p' hp y
    · exact hU.val _ _ h p p' hp y
    · exact hV.val _ _ h p p' hp y
/-! ## the labels of kinds 3, 4, 5 -/
omit hU in
theorem anF {a a'} (h : rf a a') : I.AR (F.lab a).anchor (F'.lab a').anchor := anc I (hF.lab _ _ h)
omit hU hF r1 r2 v' in
theorem b32S {a} (e : Elig W (F.lab a)) : (F.lab a).S ⊆ M.B (F.lab a).anchor (32 * R) := (v.small a e).trans (v.mono _ _ _ (by linarith))
/-- kind 3 -/
theorem fail_LR {a a'} (h : rf a a') (e : Elig W (F.lab a)) (b : M.B (F.lab a).anchor (32 * R) ⊆ I.W) : LR I (failed R W (F.lab a)) (failed R W (F'.lab a')) := by
  have l := hF.lab _ _ h
  obtain ⟨r, h1, h2⟩ := law_all I l
  have b2 : M.B (F.lab a).anchor (2 * R) ⊆ M.B (F.lab a).anchor (32 * R) := v.mono _ _ _ (by linarith)
  refine ⟨b, I.B1 _ _ _ (anF I hF r1 r2 r0 v v' h) b, (v.ne a).mono (b32S r0 v e), by show (F.lab a).m + W = (F'.lab a').m + W; rw [l.m], fun θ z hz => b32S r0 v e (l.ins θ.1 z hz), r, Equiv.refl Unit, h1,
    fun k => ⟨anF I hF r1 r2 r0 v v' h, rfl, r1, r2, b2⟩, fun θ θ' hθ => ⟨(h2 θ θ' hθ).1, fun s s' hs p p' hp hm hm' y => ?_⟩⟩
  show (F.lab a).f p.1 p.2 θ.1 θ.2 y * ((M.fail g (s ()) p.1 p.2 : ℝ) : ℂ) = (F'.lab a').f p'.1 p'.2 θ'.1 θ'.2 y * ((M'.fail g (s' ()) p'.1 p'.2 : ℝ) : ℂ)
  have hs0 : TQ I (F.lab a).anchor R (s ()) (s' ()) := hs ()
  rw [(h2 θ θ' hθ).2 p p' (I.HRm _ _ _ _ (b32S r0 v e) hp) hm hm' y, fail_eq I hs0 b2 hp]
omit hU hF r1 r2 r0 v v' in
theorem sum4 {n n' : ℕ} {b : M.Pt} {q : Tr M n} {q' : Tr M' n'} (hq : TQ I b R q q') {X} (hX : M.B b (2 * R) ⊆ X) {p p'} (hp : I.HR X p p') {f : M.Cb → ℂ} {f' : M'.Cb → ℂ} (hf : ∀ Q Q', I.CR Q Q' → M.cells Q ⊆ M.B b (2 * R) → f Q = f' Q') :
    ∑ i, (M.I g (q.2 i) p.1 p.2 : ℂ) * (∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) p.1 p.2 : ℝ) : ℂ)) * f (q.2 i) =
      ∑ i, (M'.I g (q'.2 i) p'.1 p'.2 : ℂ) * (∏ l ∈ Finset.univ.filter (· < i), ((1 - M'.I g (q'.2 l) p'.1 p'.2 : ℝ) : ℂ)) * f' (q'.2 i) := by
  obtain ⟨rfl, h⟩ := hq
  have e : ∀ i, M.I g (q.2 i) p.1 p.2 = M'.I g (q'.2 i) p'.1 p'.2 := fun i => I_eq I (h i).1 (I.HRm _ _ _ _ ((h i).2.1.trans hX) hp)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e, hf _ _ (h i).1 (h i).2.1]
  congr 2; exact Finset.prod_congr rfl fun l _ => by rw [e]
/-- kind 4 -/
theorem true_LR {a a'} (h : rf a a') (e : Elig W (F.lab a)) (b : M.B (F.lab a).anchor (32 * R) ⊆ I.W) : LR I (trueRes U F R W j ε' (F.lab a)) (trueRes U' F' R W j ε' (F'.lab a')) := by
  have l := hF.lab _ _ h
  have hA := anF I hF r1 r2 r0 v v' h
  have b2 : M.B (F.lab a).anchor (2 * R) ⊆ M.B (F.lab a).anchor (32 * R) := v.mono _ _ _ (by linarith)
  obtain ⟨r, k, h1, h2, h3⟩ := l.law
  refine ⟨b, I.B1 _ _ _ hA b, (v.ne a).mono (b32S r0 v e), by show (F.lab a).m + W = (F'.lab a').m + W; rw [l.m], fun θ z hz => b32S r0 v e (l.ins θ.1 z hz), _, k, h1.prod (trQ I rfl hA r1 r2 (b2.trans b)).2,
    fun i => ⟨(h2 i).1, (h2 i).2.1, (h2 i).2.2.1, (h2 i).2.2.2.1, (h2 i).2.2.2.2.trans (b32S r0 v e)⟩, fun θ θ' hθ => ⟨(h3 _ _ hθ.1).1, fun s s' hs p p' hp hm hm' y => ?_⟩⟩
  show (F.lab a).f p.1 p.2 θ.1 s y * _ = (F'.lab a').f p'.1 p'.2 θ'.1 s' y * _
  rw [(h3 _ _ hθ.1).2 s s' hs p p' (I.HRm _ _ _ _ (b32S r0 v e) hp) hm hm' y,
    sum4 I hθ.2 b2 hp (f := fun Q => resF U F R W j Q y p.1 p.2) (f' := fun Q => resF U' F' R W j Q y p'.1 p'.2) fun Q Q' hQ hc => res_eq I hU hF r1 r2 r0 v v' j hA b hQ hc hp y]
/-- kind 5 -/
theorem dum_LR {a a'} (h : rf a a') (e : Elig W (F.lab a)) (b : M.B (F.lab a).anchor (32 * R) ⊆ I.W) : LR I (dumRes U F R W j c₀ ε' (F.lab a)) (dumRes U' F' R W j c₀ ε' (F'.lab a')) := by
  have l := hF.lab _ _ h
  have hA := anF I hF r1 r2 r0 v v' h
  have b2 : M.B (F.lab a).anchor (2 * R) ⊆ M.B (F.lab a).anchor (32 * R) := v.mono _ _ _ (by linarith)
  have b4' : M.B (F.lab a).anchor (4 * R) ⊆ M.B (F.lab a).anchor (32 * R) := v.mono _ _ _ (by linarith)
  refine ⟨b, I.B1 _ _ _ hA b, (v.ne a).mono (b32S r0 v e), by show (F.lab a).m + W = (F'.lab a').m + W; rw [l.m], fun θ z hz => absurd hz (Finset.notMem_empty z), _, Equiv.refl Empty, (trQ I rfl hA r1 r2 (b2.trans b)).2,
    fun i => i.elim, fun θ θ' hθ => ⟨I.M0, fun s s' hs p p' hp hm hm' y => ?_⟩⟩
  have hp4 := I.HRm _ _ _ _ b4' hp
  have s1 := v.small a e
  refine ex_eq I l hU r0 v.mono v'.mono s1 (b4'.trans b) (v.near _) (v'.near _) hp4 (congrArg Neg.neg ?_)
  have key : ∀ (n n' : ℕ) (q : Tr M n) (q' : Tr M' n'), TQ I (F.lab a).anchor R q q' → ∑ i, GAi U (F.lab a) y q i p.1 p.2 * resF U F R W j (q.2 i) y p.1 p.2 = ∑ i, GAi U' (F'.lab a') y q' i p'.1 p'.2 * resF U' F' R W j (q'.2 i) y p'.1 p'.2 := by
    rintro n n' q q' ⟨rfl, hq⟩
    exact Finset.sum_congr rfl fun i _ => by
      rw [Gi_eq I l hU r0 v.mono v'.mono s1 (b4'.trans b) (v.near _) (v'.near _) hq i hp4 y, res_eq I hU hF r1 r2 r0 v v' j hA b (hq i).1 (hq i).2.1 hp y]; rfl
  exact key _ _ _ _ hθ
/-! ## clusters -/
/-- particles correspond -/
def rP (rf : F.ι → F'.ι → Prop) : Particle F W → Particle F' W → Prop
  | .inl a, .inl a' => rf a a' | .inr a, .inr a' => rf a.1 a'.1 | _, _ => False
omit hU r1 r2 r0 v v' in
theorem rP_lab {p : Particle F W} {p' : Particle F' W} (h : rP rf p p') : LR I p.lab p'.lab ∧ p.tru = p'.tru := by
  rcases p with a | a <;> rcases p' with a' | a'
  · exact ⟨hF.lab _ _ h, rfl⟩
  · exact h.elim
  · exact h.elim
  · exact ⟨hF.lab _ _ h, rfl⟩
omit hU in
theorem tS_eq {L : Label M g} {L' : Label M' g} (l : LR I L L') (hw : tS R W L ⊆ I.W) : tS R W L' = (tS R W L).image I.φ := by
  unfold tS at *
  by_cases e : Elig W L
  · rw [if_pos e] at hw ⊢; rw [if_pos ((el_eq I l).1 e)]; exact I.B1 _ _ _ (anc I l) hw
  · rw [if_neg e, if_neg fun e' => e ((el_eq I l).2 e')]; exact l.S
omit hU in
theorem tS_W {L : Label M g} {L' : Label M' g} (l : LR I L L') (hw : tS R W L' ⊆ I.W') : tS R W L ⊆ I.W := by
  unfold tS at *
  by_cases e : Elig W L
  · rw [if_pos e]; rw [if_pos ((el_eq I l).1 e)] at hw; exact I.B2 _ _ _ (anc I l) hw
  · rw [if_neg e]; exact l.sub
omit hU in
theorem S_tS (a : F.ι) : (F.lab a).S ⊆ tS R W (F.lab a) := by
  unfold tS; split_ifs with e
  · exact b32S r0 v e
  · exact subset_rfl
/-- a particle as a label -/
theorem part_LR {p : Particle F W} {p' : Particle F' W} (h : rP rf p p') (hw : tS R W p.lab ⊆ I.W) : LR I (p.asLabel U F R W c₀) (p'.asLabel U' F' R W c₀) ∧ (p.asLabel U F R W c₀).S ⊆ tS R W p.lab := by
  rcases p with a | a <;> rcases p' with a' | a'
  · exact ⟨hF.lab _ _ h, S_tS I hF r1 r2 r0 v v' a⟩
  · exact h.elim
  · exact h.elim
  · have h : rf a.1 a'.1 := h
    have e32 : tS R W (F.lab a.1) = M.B (F.lab a.1).anchor (32 * R) := if_pos a.2
    have b : M.B (F.lab a.1).anchor (32 * R) ⊆ I.W := e32 ▸ hw
    have b4' : M.B (F.lab a.1).anchor (4 * R) ⊆ M.B (F.lab a.1).anchor (32 * R) := v.mono _ _ _ (by linarith)
    refine ⟨⟨b, I.B1 _ _ _ (anF I hF r1 r2 r0 v v' h) b, (v.ne a.1).mono (b32S r0 v a.2), (hF.lab _ _ h).m, fun θ z hz => absurd hz (Finset.notMem_empty z), _, Equiv.refl Empty, TrC.unit, fun i => i.elim,
      fun θ θ' _ => ⟨I.M0, fun s s' hs p p' hp hm hm' y => ?_⟩⟩, e32.ge⟩
    exact congrArg Neg.neg (GA_F I hU hF r1 r2 r0 v v' h a.2 (b4'.trans b) (I.HRm _ _ _ _ b4' hp) y)
/-- the relation between clusters -/
def rC (rf : F.ι → F'.ι → Prop) (I : LocI M M' g R₁ R₂) (R : ℝ) (W : ℕ) (c : CIx F R W) (c' : CIx F' R W) : Prop :=
  (∃ h : c.1.1 = c'.1.1, ∀ i, rP rf (c.1.2 i) (c'.1.2 (Fin.cast h i))) ∧ ∀ i, tS R W (c.1.2 i).lab ⊆ I.W
set_option maxHeartbeats 1000000 in
/-- **kind 1** -/
theorem clus_LR {c : CIx F R W} {c' : CIx F' R W} (h : rC rf I R W c c') : LR I (cluster U F R W c₀ c) (cluster U' F' R W c₀ c') := by
  obtain ⟨⟨n, p⟩, hn, hc⟩ := c; obtain ⟨⟨n', p'⟩, hn', hc'⟩ := c'
  obtain ⟨⟨e, h⟩, hw⟩ := h
  change n = n' at e
  subst e
  have h : ∀ i, rP rf (p i) (p' i) := h
  have hw : ∀ i, tS R W (p i).lab ⊆ I.W := hw
  have P := fun i => part_LR I hU hF r1 r2 r0 v v' c₀ (h i) (hw i)
  have sub : ∀ i, ((p i).asLabel U F R W c₀).S ⊆ Finset.univ.biUnion fun i => tS R W (p i).lab := fun i => (P i).2.trans (Finset.subset_biUnion_of_mem (fun i => tS R W (p i).lab) (Finset.mem_univ i))
  choose r k h1 h2 h3 using fun i => (P i).1.law
  refine ⟨Finset.biUnion_subset.2 fun i _ => hw i, ?_, ?_, (show ∑ i, ((p i).asLabel U F R W c₀).m = ∑ i, ((p' i).asLabel U' F' R W c₀).m from Finset.sum_congr rfl fun i _ => (P i).1.m), ?_, _, Equiv.sigmaCongrRight k, TrC.pi h1, ?_, fun θ θ' hθ => ⟨MR_bi I fun i => (h3 i _ _ (hθ i)).1, fun s s' hs q q' hq hm hm' y => ?_⟩⟩
  · show (Finset.univ.biUnion fun i => tS R W (p' i).lab) = (Finset.univ.biUnion fun i => tS R W (p i).lab).image I.φ
    rw [Finset.biUnion_image]
    exact Finset.biUnion_congr rfl fun i _ => tS_eq I hF r1 r2 r0 v v' (rP_lab I hF (h i)).1 (hw i)
  · have n0 : 0 < n := by change 2 ≤ n at hn; omega
    obtain ⟨z, hz⟩ := (P ⟨0, n0⟩).1.ne
    exact ⟨z, sub _ hz⟩
  · intro θ z hz
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz
    exact sub i ((P i).1.ins _ z hi)
  · rintro ⟨i, l⟩
    exact ⟨(h2 i l).1, (h2 i l).2.1, (h2 i l).2.2.1, (h2 i l).2.2.2.1, (h2 i l).2.2.2.2.trans (sub i)⟩
  · show ((n.factorial : ℂ)⁻¹) * ∏ i, ((p i).asLabel U F R W c₀).f q.1 q.2 (θ i) (fun k => s ⟨i, k⟩) y = ((n.factorial : ℂ)⁻¹) * ∏ i, ((p' i).asLabel U' F' R W c₀).f q'.1 q'.2 (θ' i) (fun k => s' ⟨i, k⟩) y
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (h3 i _ _ (hθ i)).2 (fun k => s ⟨i, k⟩) (fun k => s' ⟨i, k⟩) (fun l => hs ⟨i, l⟩) q q' (I.HRm _ _ _ _ (sub i) hq)
      (fun _ hu => hm (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩))
      (fun _ hu => hm' (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩)) y)
/-! ## the new family -/
/-- the relation between the new labels -/
def rN (rf : F.ι → F'.ι → Prop) (I : LocI M M' g R₁ R₂) (R : ℝ) (W : ℕ) :
    (CIx F R W ⊕ {a : F.ι // ¬ Elig W (F.lab a)} ⊕ (Fin 3 × {a : F.ι // Elig W (F.lab a)})) → (CIx F' R W ⊕ {a : F'.ι // ¬ Elig W (F'.lab a)} ⊕ (Fin 3 × {a : F'.ι // Elig W (F'.lab a)})) → Prop
  | .inl c, .inl c' => rC rf I R W c c'
  | .inr (.inl a), .inr (.inl a') => rf a.1 a'.1
  | .inr (.inr (k, a)), .inr (.inr (k', a')) => k = k' ∧ rf a.1 a'.1 ∧ M.B (F.lab a.1).anchor (32 * R) ⊆ I.W
  | _, _ => False
omit hU r1 r2 r0 v v' in
theorem rP_ex (p : Particle F W) (h : p.lab.S ⊆ I.W) : ∃ p' : Particle F' W, rP rf p p' := by
  rcases p with a | a
  · obtain ⟨a', h⟩ := hF.bi.tot a h; exact ⟨.inl a', h⟩
  · obtain ⟨a', h⟩ := hF.bi.tot a.1 h; exact ⟨.inr ⟨a', (el_eq I (hF.lab _ _ h)).1 a.2⟩, h⟩
omit hU r1 r2 r0 v v' in
theorem rP_ex' (p' : Particle F' W) (h : p'.lab.S ⊆ I.W') : ∃ p : Particle F W, rP rf p p' := by
  rcases p' with a | a
  · obtain ⟨a', h⟩ := hF.bi.tot' a h; exact ⟨.inl a', h⟩
  · obtain ⟨a', h⟩ := hF.bi.tot' a.1 h; exact ⟨.inr ⟨a', (el_eq I (hF.lab _ _ h)).2 a.2⟩, h⟩
omit hU r1 r2 r0 v v' in
theorem rP_fn {p : Particle F W} {p' q' : Particle F' W} (h : rP rf p p') (h' : rP rf p q') : p' = q' := by
  rcases p with a | a <;> rcases p' with a' | a' <;> rcases q' with b' | b' <;> first | exact h.elim | exact h'.elim | skip
  · exact congrArg Sum.inl (hF.bi.fn _ _ _ h h')
  · exact congrArg Sum.inr (Subtype.ext (hF.bi.fn _ _ _ h h'))
omit hU r1 r2 r0 v v' in
theorem rP_ij {p q : Particle F W} {p' : Particle F' W} (h : rP rf p p') (h' : rP rf q p') : p = q := by
  rcases p with a | a <;> rcases p' with a' | a' <;> rcases q with b' | b' <;> first | exact h.elim | exact h'.elim | skip
  · exact congrArg Sum.inl (hF.bi.ij _ _ _ h h')
  · exact congrArg Sum.inr (Subtype.ext (hF.bi.ij _ _ _ h h'))
omit hU in
/-- the conditions on a cluster list are the same -/
theorem cix {n : ℕ} {p : Fin n → Particle F W} {p' : Fin n → Particle F' W} (h : ∀ i, rP rf (p i) (p' i)) (hw : ∀ i, tS R W (p i).lab ⊆ I.W) :
    ((∀ i j, Relation.ReflTransGen (fun a b => ¬ Disjoint (tS R W (p a).lab) (tS R W (p b).lab)) i j) ∧ ∀ i j, i ≠ j → (p i).tru = true → (p j).tru = true → Disjoint (p i).lab.S (p j).lab.S) ↔
    ((∀ i j, Relation.ReflTransGen (fun a b => ¬ Disjoint (tS R W (p' a).lab) (tS R W (p' b).lab)) i j) ∧ ∀ i j, i ≠ j → (p' i).tru = true → (p' j).tru = true → Disjoint (p' i).lab.S (p' j).lab.S) := by
  have l := fun i => rP_lab I hF (h i)
  have e1 : (fun a b => ¬ Disjoint (tS R W (p' a).lab) (tS R W (p' b).lab)) = fun a b => ¬ Disjoint (tS R W (p a).lab) (tS R W (p b).lab) := by
    funext a b; rw [tS_eq I hF r1 r2 r0 v v' (l a).1 (hw a), tS_eq I hF r1 r2 r0 v v' (l b).1 (hw b), dis I (hw a) (hw b)]
  rw [e1]
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun k => ?_)
  rw [(l i).2, (l k).2, (l i).1.S, (l k).1.S, dis I (l i).1.sub (l k).1.sub]
/-- **the new families correspond** -/
theorem new_FR : FR I (newFam U F R W j c₀ ε') (newFam U' F' R W j c₀ ε') (rN rf I R W) where
  bi := {
    tot := by
      rintro (c | a | ⟨k, a⟩) hS
      · obtain ⟨⟨n, p⟩, hn, hc⟩ := c
        have hw : ∀ i, tS R W (p i).lab ⊆ I.W := fun i => (Finset.subset_biUnion_of_mem (fun i => tS R W (p i).lab) (Finset.mem_univ i)).trans hS
        have sl : ∀ i, (p i).lab.S ⊆ I.W := fun i => by
          refine subset_trans ?_ (hw i)
          rcases p i with a | a <;> exact S_tS I hF r1 r2 r0 v v' _
        choose p' hp' using fun i => rP_ex I hF (p i) (sl i)
        exact ⟨.inl ⟨⟨n, p'⟩, hn, (cix I hF r1 r2 r0 v v' hp' hw).1 hc⟩, ⟨rfl, hp'⟩, hw⟩
      · obtain ⟨a', h⟩ := hF.bi.tot a.1 hS
        exact ⟨.inr (.inl ⟨a', fun e => a.2 ((el_eq I (hF.lab _ _ h)).2 e)⟩), h⟩
      · have hS : M.B (F.lab a.1).anchor (32 * R) ⊆ I.W := by
          have e : ((newFam U F R W j c₀ ε').lab (.inr (.inr (k, a)))).S = M.B (F.lab a.1).anchor (32 * R) := by
            show (if k = 0 then failed R W (F.lab a.1) else if k = 1 then trueRes U F R W j ε' (F.lab a.1) else dumRes U F R W j c₀ ε' (F.lab a.1)).S = _
            split_ifs <;> rfl
          exact e ▸ hS
        obtain ⟨a', h⟩ := hF.bi.tot a.1 ((b32S r0 v a.2).trans hS)
        exact ⟨.inr (.inr (k, ⟨a', (el_eq I (hF.lab _ _ h)).1 a.2⟩)), rfl, h, hS⟩
    tot' := by
      rintro (c | a | ⟨k, a⟩) hS
      · obtain ⟨⟨n, p'⟩, hn, hc⟩ := c
        have hw' : ∀ i, tS R W (p' i).lab ⊆ I.W' := fun i => (Finset.subset_biUnion_of_mem (fun i => tS R W (p' i).lab) (Finset.mem_univ i)).trans hS
        have sl : ∀ i, (p' i).lab.S ⊆ I.W' := fun i => by
          refine subset_trans ?_ (hw' i)
          have q : ∀ a : F'.ι, (F'.lab a).S ⊆ tS R W (F'.lab a) := fun a => by
            unfold tS; split_ifs with e
            · exact b32S r0 v' e
            · exact subset_rfl
          rcases p' i with a | a <;> exact q _
        choose p hp using fun i => rP_ex' I hF (p' i) (sl i)
        have hw : ∀ i, tS R W (p i).lab ⊆ I.W := fun i => tS_W I hF r1 r2 r0 v v' (rP_lab I hF (hp i)).1 (hw' i)
        exact ⟨.inl ⟨⟨n, p⟩, hn, (cix I hF r1 r2 r0 v v' hp hw).2 hc⟩, ⟨rfl, hp⟩, hw⟩
      · obtain ⟨a', h⟩ := hF.bi.tot' a.1 hS
        exact ⟨.inr (.inl ⟨a', fun e => a.2 ((el_eq I (hF.lab _ _ h)).1 e)⟩), h⟩
      · have hS : M'.B (F'.lab a.1).anchor (32 * R) ⊆ I.W' := by
          have e : ((newFam U' F' R W j c₀ ε').lab (.inr (.inr (k, a)))).S = M'.B (F'.lab a.1).anchor (32 * R) := by
            show (if k = 0 then failed R W (F'.lab a.1) else if k = 1 then trueRes U' F' R W j ε' (F'.lab a.1) else dumRes U' F' R W j c₀ ε' (F'.lab a.1)).S = _
            split_ifs <;> rfl
          exact e ▸ hS
        obtain ⟨a', h⟩ := hF.bi.tot' a.1 ((b32S r0 v' a.2).trans hS)
        exact ⟨.inr (.inr (k, ⟨a', (el_eq I (hF.lab _ _ h)).2 a.2⟩)), rfl, h, I.B2 _ _ _ (anF I hF r1 r2 r0 v v' h) hS⟩
    fn := by
      rintro (c | a | ⟨k, a⟩) (c' | a' | ⟨k', a'⟩) (d' | b' | ⟨l', b'⟩) h h' <;> first | exact h.elim | exact h'.elim | skip
      · obtain ⟨⟨n, p⟩, hn, hc⟩ := c; obtain ⟨⟨n', p'⟩, hn', hc'⟩ := c'; obtain ⟨⟨n'', q'⟩, hn'', hc''⟩ := d'
        obtain ⟨⟨e, h⟩, -⟩ := h; obtain ⟨⟨e', h'⟩, -⟩ := h'
        change n = n' at e; change n = n'' at e'; subst e e'
        have : p' = q' := funext fun i => rP_fn I hF (h i) (h' i)
        subst this; rfl
      · exact congrArg _ (congrArg _ (Subtype.ext (hF.bi.fn _ _ _ h h')))
      · obtain ⟨rfl, h, -⟩ := h; obtain ⟨rfl, h', -⟩ := h'
        exact congrArg _ (congrArg _ (Prod.ext rfl (Subtype.ext (hF.bi.fn _ _ _ h h'))))
    ij := by
      rintro (c | a | ⟨k, a⟩) (d | b | ⟨l, b⟩) (c' | a' | ⟨k', a'⟩) h h' <;> first | exact h.elim | exact h'.elim | skip
      · obtain ⟨⟨n, p⟩, hn, hc⟩ := c; obtain ⟨⟨n', p'⟩, hn', hc'⟩ := c'; obtain ⟨⟨n'', q⟩, hn'', hc''⟩ := d
        obtain ⟨⟨e, h⟩, -⟩ := h; obtain ⟨⟨e', h'⟩, -⟩ := h'
        change n = n' at e; change n'' = n' at e'; subst e e'
        have : p = q := funext fun i => rP_ij I hF (h i) (h' i)
        subst this; rfl
      · exact congrArg _ (congrArg _ (Subtype.ext (hF.bi.ij _ _ _ h h')))
      · obtain ⟨rfl, h, -⟩ := h; obtain ⟨rfl, h', -⟩ := h'
        exact congrArg _ (congrArg _ (Prod.ext rfl (Subtype.ext (hF.bi.ij _ _ _ h h')))) }
  lab := by
    rintro (c | a | ⟨k, a⟩) (c' | a' | ⟨k', a'⟩) h <;> first | exact h.elim | skip
    · exact clus_LR I hU hF r1 r2 r0 v v' c₀ h
    · exact hF.lab _ _ h
    · obtain ⟨rfl, h, b⟩ := h
      show LR I (if k = 0 then failed R W (F.lab a.1) else if k = 1 then trueRes U F R W j ε' (F.lab a.1) else dumRes U F R W j c₀ ε' (F.lab a.1))
        (if k = 0 then failed R W (F'.lab a'.1) else if k = 1 then trueRes U' F' R W j ε' (F'.lab a'.1) else dumRes U' F' R W j c₀ ε' (F'.lab a'.1))
      split_ifs
      · exact fail_LR I hU hF r1 r2 r0 v v' h a.2 b
      · exact true_LR I hU hF r1 r2 r0 v v' j ε' h a.2 b
      · exact dum_LR I hU hF r1 r2 r0 v v' j c₀ ε' h a.2 b
end
section gen
variable {M M' : PM} {g R₁ R₂ : ℝ} (I : LocI M M' g R₁ R₂)
/-- **naturality of the stages** -/
theorem stage_iso (c : Cst) (R₀ : ℝ) {F₀ : Fam M g} {F₀' : Fam M' g} {r} (h0 : FR I F₀ F₀' r) (n : ℕ) (hR : ∀ k < n, R₁ ≤ c.Rj R₀ k ∧ c.Rj R₀ k ≤ R₂ ∧ 0 ≤ c.Rj R₀ k)
    (hv : ∀ k < n, SInv (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 (c.Rj R₀ k) (2 ^ k)) (hv' : ∀ k < n, SInv (stage c R₀ F₀' k).1 (stage c R₀ F₀' k).2 (c.Rj R₀ k) (2 ^ k)) :
    ∀ k ≤ n, ∃ ru rf, PR I (stage c R₀ F₀ k).1 (stage c R₀ F₀' k).1 ru ∧ FR I (stage c R₀ F₀ k).2 (stage c R₀ F₀' k).2 rf := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun u _ => u.elim, r, ⟨⟨fun u => u.elim, fun u => u.elim, fun u => u.elim, fun u => u.elim⟩, fun u => u.elim, fun u => u.elim⟩, h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨ru, rf, hU, hF⟩ := ih (by omega)
    obtain ⟨a1, a2, a3⟩ := hR k (by omega)
    have v := hv k (by omega); have v' := hv' k (by omega)
    exact ⟨_, _, add_PR I hU (V_PR I hU hF a1 a2 a3 v v' k), new_FR I hU hF a1 a2 a3 v v' k c.c₀ (c.eps R₀ k)⟩
end gen

end FH.P84S.Attached
#print axioms FH.P84S.Attached.V_PR
#print axioms FH.P84S.Attached.add_PR
#print axioms FH.P84S.Attached.new_FR
#print axioms FH.P84S.Attached.stage_iso
