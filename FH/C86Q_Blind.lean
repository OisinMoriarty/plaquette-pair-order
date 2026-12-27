/-
C86Q_Blind. A jet is blind to a probe e when every coefficient with an entry
in e vanishes. Induction over the stages of C.4: if the inner weight of a
cube and the starting labels are blind to e whenever they miss the cell z,
then so is every function of every later potential. No integrability and no
measurability is used: a Bochner integral of a function that is a.e. zero
is zero.
-/
import FH.W13_RegFam
open MeasureTheory Filter
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.C86Q
open Classical
open FH.W13 FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ correctionJ newPotJ resJ sumJ trialJ triesJ insideJ markedJ
  denJ innerNumJ numJ earlier excludeJ intJ chooseJ particleJ clusterJ failedJ trueResJ dumResJ newFamJ stepJ stageJ
  expJ invJ ratioJ e4 tailJ defect)

variable {α : Type}

def Blind (e : α) (X : Jet α) : Prop := ∀ u : Slot α, (∃ j, u j = some e) → X u = 0

namespace Blind
variable {e : α} {X Y : Jet α}

theorem zero : Blind e (0 : Jet α) := fun _ _ => rfl
theorem add (h : Blind e X) (h' : Blind e Y) : Blind e (X+Y) := fun u hu => by
  change X u + Y u = 0; rw [h u hu, h' u hu, add_zero]
theorem neg (h : Blind e X) : Blind e (-X) := fun u hu => by
  change -(X u) = 0; rw [h u hu, neg_zero]
theorem sub (h : Blind e X) (h' : Blind e Y) : Blind e (X-Y) := fun u hu => by
  change X u - Y u = 0; rw [h u hu, h' u hu, sub_zero]
theorem tsum {ι : Type*} {f : ι → Jet α} (h : ∀ i, Blind e (f i)) : Blind e (sumJ f) := fun u hu => by
  change ∑' i, f i u = 0
  simp only [fun i => h i u hu, tsum_zero]
theorem int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Jet α} (h : ∀ᵐ ω ∂μ, Blind e (f ω)) :
    Blind e (intJ μ f) := fun u hu => by
  change ∫ ω, f ω u ∂μ = 0
  exact integral_eq_zero_of_ae (h.mono fun ω hω => hω u hu)
theorem ite {p : Prop} [Decidable p] (h : p → Blind e X) (h' : ¬p → Blind e Y) : Blind e (if p then X else Y) := by
  split_ifs with hp
  · exact h hp
  · exact h' hp

variable [Fintype α]
theorem base (z : ℂ) : Blind e (Jet.base z : Jet α) := fun u hu => by
  rw [Jet.base_cf, if_neg]
  rintro rfl
  obtain ⟨j,hj⟩ := hu
  exact absurd hj (by simp [Slot.vacant])
theorem one : Blind e (1 : Jet α) := by
  have : (1 : Jet α) = Jet.base 1 := (map_one Jet.scalar).symm
  rw [this]; exact base 1
theorem mul (h : Blind e X) (h' : Blind e Y) : Blind e (X*Y) := fun w hw => by
  rw [Jet.prod_cf]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs with hs
  · obtain ⟨j,hj⟩ := hw
    have hm : Slot.merge u v = w := by first | exact hs.2 | exact hs.1
    rw [← hm] at hj
    unfold Slot.merge at hj
    cases hu : u j with
    | some x =>
      rw [hu] at hj
      rw [h u ⟨j,by rw [hu]; exact hj⟩, zero_mul]
    | none =>
      rw [hu] at hj
      rw [h' v ⟨j,by simpa using hj⟩, mul_zero]
  · rfl
theorem pow (h : Blind e X) (n : ℕ) : Blind e (X^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem sum {ι : Type*} {s : Finset ι} {f : ι → Jet α} (h : ∀ i ∈ s, Blind e (f i)) : Blind e (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Blind e) (fun _ _ => add) zero h
theorem prod {ι : Type*} {s : Finset ι} {f : ι → Jet α} (h : ∀ i ∈ s, Blind e (f i)) : Blind e (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Blind e) (fun _ _ => mul) one h
theorem tail (h : Blind e X) : Blind e (tailJ X) := h.sub (base _)
theorem exp (h : Blind e X) : Blind e (expJ X) :=
  (base _).mul (sum fun n _ => (base _).mul (h.tail.pow n))
theorem inv (h : Blind e X) : Blind e (invJ X) :=
  (base _).mul (sum fun n _ => ((base _).mul h.tail).neg.pow n)
theorem ratio (p : Prop) (h : Blind e X) (h' : Blind e Y) : Blind e (ratioJ p X Y) := by
  unfold ratioJ
  exact ite (fun _ => h.mul h'.inv) fun _ => zero
end Blind

variable [Fintype α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U V : Pot M} {F : Fam M 0} {L L' : Label M 0}
  {W : InnerJ α M} {P : PotJ α U} {P' : PotJ α V} {f : FamJ α F} {H : LabelJ α L} {H' : LabelJ α L'}

def InBlind (e : α) (z : M.Cell) (W : InnerJ α M) : Prop := ∀ Q ω, z ∉ M.cells Q → Blind e (W.wi Q ω)
def PotBlind (e : α) (z : M.Cell) (P : PotJ α U) : Prop := ∀ a, z ∉ U.sup a → ∀ ω G, Blind e (P.val a ω G)
def LabBlind (e : α) (z : M.Cell) (H : LabelJ α L) : Prop :=
  z ∉ L.S → ∀ᵐ θ ∂L.π₀, ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G, Blind e (H.val ω G θ s)

variable {e : α} {z : M.Cell}

theorem PotBlind.add (h : PotBlind e z P) (h' : PotBlind e z P') : PotBlind e z (P.add P') := by
  rintro (a | a) hz ω G
  · exact h a hz ω G
  · exact h' a hz ω G

theorem PotBlind.on (h : PotBlind e z P) {X X' : Finset M.Cell}
    (hs : ∀ a, ¬ Disjoint (U.sup a) X → U.sup a ⊆ X') (hz : z ∉ X') (ω G) : Blind e (P.on X ω G) := by
  refine Blind.tsum fun a => ?_
  unfold PotJ.read
  split_ifs with hd
  · exact Blind.zero
  · exact h a (fun h' => hz (hs a hd h')) ω G

theorem LabBlind.choose {p : Prop} [d : Decidable p] (h : p → LabBlind e z H) (h' : ¬p → LabBlind e z H') :
    LabBlind e z (chooseJ p H H') := by
  cases d with
  | isTrue hp => exact h hp
  | isFalse hp => exact h' hp

section
variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀) (hk : OkC ok)
  (st : StartS mG ok agree c R₀ j U F) (hw : InBlind e z W) (hp : PotBlind e z P)
local notation "R" => c.Rj R₀ j

include hM hc th st hw hp in
theorem inside_blind {Q : M.Cb} {b : M.Pt} (hQ : TC M b R Q) (hz : z ∉ M.B b (4*R)) (G ω) :
    Blind e (insideJ W P Q G ω) :=
  (hw Q ω fun h => hz (FH.R6.CN.cells_in hM hc th hQ h)).mul
    (hp.on (fun a ha => FH.R6.CN.sup_in hM hc th st hQ a ha) hz ω G).exp

variable (hE : FH.R6.CN.El mG ok agree c R₀ j L)

include hM hc th st hw hp hE in
theorem trial_blind (hh : LabBlind e z H) {n : ℕ} {q : Tr M n} (hq : TCl L.anchor R q) (i : Fin n)
    (hz : z ∉ M.B L.anchor (4*R)) (ω G) : Blind e (trialJ W P H q i ω G) := by
  have hS : z ∉ L.S := fun h => hz (FH.R6.CN.S_in4 hM hc th hE.S h)
  have hg := FH.R6.Gd_ae hE.o (hh hS)
  refine Blind.ratio _ (Blind.int (hg.mono fun θ hθ => Blind.int (ae_of_all _ fun ω' => ?_)))
    (Blind.int (ae_of_all _ fun ω' => inside_blind hM hc th st hw hp (hq i) hz _ ω'))
  exact ((inside_blind hM hc th st hw hp (hq i) hz _ ω').mul (hθ.1 θ.2 hθ.2 ω' _)).mul (Blind.base _)

include hM hc th st hw hp hE in
theorem correction_blind (hh : LabBlind e z H) (hz : z ∉ M.B L.anchor (4*R)) (ω G) :
    Blind e (correctionJ W P H R ω G) := by
  unfold correctionJ excludeJ
  refine Blind.ite (fun _ => Blind.zero) fun _ => Blind.int ?_
  exact (FH.R6.CN.tr_ok hM hc th st _ _).2.mono fun q hq =>
    Blind.sum fun i _ => trial_blind hM hc th st hw hp hE hh hq i hz ω G

variable (hf : ∀ a, LabBlind e z (f.lab a))
include hM hc th st hw hp hf

theorem newPot_blind : PotBlind e z (newPotJ W P f R (2^j) j) := fun a hz ω G =>
  correction_blind hM hc th st hw hp (FH.R6.CN.El.of hM hc th st a.1 a.2) (hf a.1) hz ω G

theorem resJ_blind {b : M.Pt} {Q : M.Cb} (hQ : TC M b R Q) (hz : z ∉ M.B b (32*R)) (ω G) :
    Blind e (resJ W P f R (2^j) j Q ω G) := by
  have r1 := FH.R6.Rj1 hc th.h1 j
  refine Blind.one.sub (((newPot_blind hM hc th st hw hp hf).on (X' := M.B b (32*R)) (fun a ha y hy => ?_) hz ω G).neg.exp)
  obtain ⟨w, h1, h2⟩ := Finset.not_disjoint_iff.1 ha
  have d := FH.R6.dist_ball hM (show 0 ≤ 4 * R by linarith) h1 hy
  exact hM.bgeo.mono _ _ _ (by linarith) (hM.gx.col b _ _ w y (by linarith) (by linarith) (hQ.sub h2) d)

theorem part_blind (p : Particle F (2^j)) : LabBlind e z (particleJ W P f R (2^j) c.c₀ p) := by
  have R0 := FH.R6.Rj0 hc th.h1 j
  cases p with
  | inl a => exact hf a
  | inr a =>
    intro hz
    refine ae_of_all _ fun θ s _ ω G => ?_
    exact (correction_blind hM hc th st hw hp (FH.R6.CN.El.of hM hc th st a.1 a.2) (hf a.1)
      (fun h => hz (hM.bgeo.mono _ _ _ (by linarith) h)) ω G).neg

include hk in
theorem clus_blind (cl : CIx F R (2^j)) : LabBlind e z (clusterJ W P f R (2^j) c.c₀ cl) := by
  let p := cl.1.2
  let L := fun i => (p i).asLabel U F R (2^j) c.c₀
  have hP : ∀ i, Ok5 mG agree c.κ _ (L i) := fun i => FH.R6.CN.part_ok hM hc th hk st (p i)
  haveI := fun i => (hP i).prob
  have sub : ∀ i, (L i).S ⊆ (cluster U F R (2^j) c.c₀ cl).S := fun i => by
    refine subset_trans ?_ (Finset.subset_biUnion_of_mem (fun i => tS R (2^j) (cl.1.2 i).lab) (Finset.mem_univ i))
    show ((p i).asLabel U F R (2^j) c.c₀).S ⊆ tS R (2^j) (p i).lab
    rcases p i with a | a
    · show (F.lab a).S ⊆ tS R (2^j) (F.lab a)
      unfold tS; split
      · next e => exact FH.R6.CN.S32 hM hc th hk st e
      · exact Finset.Subset.refl _
    · show M.B (F.lab a.1).anchor (32*R) ⊆ tS R (2^j) (F.lab a.1)
      unfold tS; rw [if_pos a.2]
  intro hz
  have g := fun i => part_blind hM hc th st hw hp hf (p i) fun h => hz (sub i h)
  have g' : ∀ᵐ θ ∂(Measure.pi fun i => (L i).π₀), ∀ i, ∀ s : (L i).Smp, (∀ k, TCl ((L i).x k) ((L i).r k) (s k)) →
      ∀ ω G, Blind e ((particleJ W P f R (2^j) c.c₀ (p i)).val ω G (θ i) s) :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => (L i).π₀) i).ae (g i)
  refine g'.mono fun θ hθ s hs ω G => ?_
  exact (Blind.base _).mul (Blind.prod fun i _ => hθ i _ (fun k => hs ⟨i,k⟩) ω G)

omit hf in
include hk in
theorem failed_blind {a : F.ι} (ha : Elig (2^j) (F.lab a)) {K : LabelJ α (F.lab a)} (hK : LabBlind e z K) :
    LabBlind e z (failedJ R (2^j) K) := by
  have o := (st.lab a).1
  intro hz
  refine (FH.R6.Gd_ae o (hK fun h => hz (FH.R6.CN.S32 hM hc th hk st ha h))).mono fun θ hθ s hs ω G => ?_
  exact (hθ.1 θ.2 hθ.2 ω G).mul (Blind.base _)

include hk in
theorem trueRes_blind {a : F.ι} (ha : Elig (2^j) (F.lab a)) (e' : ℝ) :
    LabBlind e z (trueResJ W P f R (2^j) j e' (f.lab a)) := by
  have o := (st.lab a).1
  haveI := o.prob
  have T := FH.R6.CN.tr_ok hM hc th st (F.lab a).anchor (M.nT 0 R)
  haveI := T.1
  intro hz
  have h1 := hf a fun h => hz (FH.R6.CN.S32 hM hc th hk st ha h)
  refine ((Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae T.2)).mono
    fun θ hθ s hs ω G => ?_
  exact (hθ.1 s hs ω G).mul (Blind.sum fun i _ =>
    (Blind.base _).mul (resJ_blind hM hc th st hw hp hf (hθ.2 i) hz ω G))

theorem dumRes_blind {a : F.ι} (ha : Elig (2^j) (F.lab a)) (e' : ℝ) :
    LabBlind e z (dumResJ W P f R (2^j) j c.c₀ e' (f.lab a)) := by
  have R0 := FH.R6.Rj0 hc th.h1 j
  have hE := FH.R6.CN.El.of hM hc th st a ha
  have T := FH.R6.CN.tr_ok hM hc th st (F.lab a).anchor (M.nT 0 R)
  intro hz
  refine T.2.mono fun q hq s hs ω G => ?_
  change Blind e (excludeJ (F.lab a) R G _)
  unfold excludeJ
  refine Blind.ite (fun _ => Blind.zero) fun _ => (Blind.sum fun i _ => ?_).neg
  exact (trial_blind hM hc th st hw hp hE (hf a) hq i (fun h => hz (hM.bgeo.mono _ _ _ (by linarith) h)) ω G).mul
    (resJ_blind hM hc th st hw hp hf (hq i) hz ω G)

include hk in
theorem newFam_blind (e' : ℝ) : ∀ a, LabBlind e z ((newFamJ W P f R (2^j) j c.c₀ e').lab a) := by
  rintro (cl | a | ⟨k,a⟩)
  · exact clus_blind hM hc th hk st hw hp hf cl
  · exact hf a.1
  · exact LabBlind.choose (fun _ => failed_blind hM hc th hk st hw hp a.2 (hf a.1)) fun _ =>
      LabBlind.choose (fun _ => trueRes_blind hM hc th hk st hw hp hf a.2 e') fun _ =>
        dumRes_blind hM hc th st hw hp hf a.2 e'
end

/-- **all stages** -/
theorem stage_blind {F₀ : Fam M 0} {H₀ : FamJ α F₀} {N : ℕ}
    (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀) (hk : OkC ok)
    (st : ∀ j < N, StartS mG ok agree c R₀ j (stage c R₀ F₀ j).1 (stage c R₀ F₀ j).2)
    (hw : InBlind e z W) (h0 : ∀ a, LabBlind e z (H₀.lab a)) :
    ∀ j ≤ N, PotBlind e z (stageJ W c R₀ H₀ j).pot ∧ ∀ a, LabBlind e z ((stageJ W c R₀ H₀ j).fam.lab a) := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨fun a => Empty.elim a, h0⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1,h2⟩ := ih (by omega)
    have s := st j hj
    exact ⟨h1.add (newPot_blind hM hc th s hw h1 h2), newFam_blind hM hc th hk s hw h1 h2 _⟩

#print axioms stage_blind
end FH.C86Q
