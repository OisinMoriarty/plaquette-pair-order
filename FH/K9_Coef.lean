/-
K9_Coef. Coefficients of one function of the potential in the cut families.
* `ext`   for any density times uu k of the bins and one slot v k per bin with
          an event of the bin k in some fixed leg, the coefficients sum over
          the bins to at most the bound F a of the local (H8);
* `on_lab` the whole potential is the finite sum over the labels of the book;
* `blk3`  the contraction of three slots.
-/
import FH.K9_EvLoc
import FH.V84K_Clauses
import FH.K8_Wire
import FH.RQ_Need

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S
open FH.V84K (LDom Tz KK two)
open FH.Q84.Need (cutO cutV)
open FH.W13.L.Phys (LProbes slice)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ} {T E T' : Type} [Fintype T] [Fintype E] [Fintype T']
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

variable (b ε P hor c R₀ N ρ τ) in
/-- the coefficient of the function a in the family cut into m² bins, density times u -/
def cf (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (a : (Interface.scalN b ε P hor d J c R₀ N).ι) (γ : HB d J)
    (v : Slot (C86Z.Coord T (Pl d) (Fin (m^2) × E))) : ℂ :=
  (Interface.potN b ε P hor d J c R₀ (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val a γ ∅ v

theorem cut_pr {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8) (hT : (Fintype.card T : ℝ) ≤ 8) (m : ℕ) (u : T → ℝ)
    (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) :
    Interface.Probes b ε hor d J (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8 :=
  RQ.probes_up (max_le le_rfl hT) (FH.W13.Phys.cut_probes hp (bins (J := J) (m^2)).meas (bins (J := J) (m^2)).disj u hu)

/-- **one bin, one density time, no loss in the number of bins** -/
theorem ext {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8) (hT : (Fintype.card T : ℝ) ≤ 8) (m : ℕ)
    (uu : Fin (m^2) → T → ℝ) (hu : ∀ k t, 0 ≤ uu k t ∧ uu k t ≤ J) (a) {γ : HB d J} (hγ : γ ∈ Tz d J)
    (v : Fin (m^2) → Slot (C86Z.Coord T (Pl d) (Fin (m^2) × E))) (i : Fin 4) (hv : ∀ k, ∃ l, v k i = some (.inr (k,l))) :
    ∑ k, ‖cf b ε P hor c R₀ N ρ τ m (uu k) (hu k) a γ (v k)‖ ≤ F a := by
  rcases Nat.eq_zero_or_pos (m^2) with h0 | h0
  · haveI : IsEmpty (Fin (m^2)) := by rw [h0]; infer_instance
    simpa using hF a
  haveI : Nonempty (Fin (m^2)) := ⟨⟨0,h0⟩⟩
  let R : Readout J (Fin (m^2) × T) := Readout.sample (fun t => uu t.1 t.2) fun t => hu t.1 t.2
  have hL : LProbes b ε hor d J R (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8 :=
    ⟨by norm_num, fun k => cut_pr hp hT m (uu k) (hu k)⟩
  refine le_trans ?_ (h8.1 R _ _ hL a γ hγ ∅)
  let bn : Pat (Fin (m^2) × E) → Fin (m^2) := fun p => match p i with
    | some (some e) => e.1
    | _ => Classical.arbitrary _
  refine le_trans (le_of_eq ?_) (extract _ id (fun k w => w = v k) bn ?_)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ (v k) (fun w => ‖Jet.pick (id k) _ w‖), if_pos (Finset.mem_univ _)]
    congr 1
    have hs : FH.V84R.Sub (b := b) (ε := ε) (hor := hor) (d := d) (Readout.sample (uu k) (hu k)) (cutO d ρ (bin J (m^2)))
        (cutV b ε hor d τ (bin J (m^2))) R (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) (fun t => (k,t)) id :=
      ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    have e := FH.V84S.Sw.re_pot (π := 1) (P := P) (c := c) (R₀ := R₀) hs N a γ ∅ (v k)
    refine e.symm.trans ?_
    unfold Jet.pick
    congr 1
    funext j
    change (v k j).map _ = (v k j).map _
    congr 1
    funext x
    rcases x with ⟨t,x⟩ | e <;> rfl
  · rintro k w rfl
    obtain ⟨l,hl⟩ := hv k
    have : pats (v k) i = some (some (k,l)) := by unfold pats; rw [hl]
    simp only [bn, this]

/-- one coefficient -/
theorem cf_le {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (h8 : LDom b ε P hor d J c R₀ N 8 F)
    {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8) (hT : (Fintype.card T : ℝ) ≤ 8) (m : ℕ)
    (u : T → ℝ) (hu) (a) {γ : HB d J} (hγ : γ ∈ Tz d J) (v) : ‖cf b ε P hor c R₀ N ρ τ m u hu a γ v‖ ≤ F a :=
  (Finset.single_le_sum (f := fun v => ‖cf b ε P hor c R₀ N ρ τ m u hu a γ v‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ v)).trans
    (h8.dom _ _ _ (cut_pr hp hT m u hu) a γ hγ ∅)

instance lab_fin : Finite (Lab' b ε P hor d J c R₀ N) :=
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  inferInstance

/-- the whole potential over the labels -/
theorem on_lab [Fintype (Lab' b ε P hor d J c R₀ N)] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (γ : HB d J)
    (v : Slot (C86Z.Coord T (Pl d) E)) : (Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅ v =
      ∑ a : Lab' b ε P hor d J c R₀ N, (Interface.potN b ε P hor d J c R₀ r ρ τ N).val a.1 γ ∅ v := by
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  set Y := Interface.potN b ε P hor d J c R₀ r ρ τ N with hY
  have e : Y.on Finset.univ γ ∅ v = ∑ a, Y.read Finset.univ γ ∅ a v := tsum_fintype _
  rw [e]
  have e2 (a) : Y.read Finset.univ γ ∅ a v =
      if ((Interface.scalN b ε P hor d J c R₀ N).sup a).Nonempty then Y.val a γ ∅ v else 0 := by
    unfold PotJ.read
    by_cases h : ((Interface.scalN b ε P hor d J c R₀ N).sup a).Nonempty
    · rw [if_pos h, if_neg]
      obtain ⟨w, hw⟩ := h
      exact fun hd => Finset.disjoint_left.1 hd hw (Finset.mem_univ w)
    · rw [if_neg h, if_pos]
      · rfl
      · rw [Finset.not_nonempty_iff_eq_empty.1 h]; exact Finset.disjoint_empty_left _
  simp only [e2]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun a => by simp) fun a => Y.val a γ ∅ v)

/-- contraction of the slots 0, 1, 3 -/
theorem blk3 {α : Type} [Fintype α] (p : Fin 4 → α → ℂ) (X : Jet α) :
    V84Z.blk p X {0,1,3} = ∑ a, p 0 a * ∑ a', p 1 a' * ∑ a'', p 3 a'' *
      X (update (update (update vacant 0 (some a)) 1 (some a')) 3 (some a'')) := by
  unfold V84Z.blk
  rw [show (List.finRange 4).filter (· ∈ ({0,1,3} : Finset (Fin 4))) = [0,1,3] by decide]
  change probe (p 0) 0 (probe (p 1) 1 (probe (p 3) 3 X)) vacant = _
  unfold probe
  rw [if_pos (show (vacant : Slot α) 0 = none from rfl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos (by simp [vacant])]
  congr 1

/-- contraction with the test function of one bin -/
theorem ptest_sum {M : ℕ} (k : Fin M) (i : E) (G : C86Z.Coord Bool (Pl d) (Fin M × E) → ℂ) :
    ∑ a, ptest k i a * G a = G (.inr (k,i)) := by
  rw [Fintype.sum_sum_type]
  simp [ptest]

/-- contraction with a row of densities -/
theorem row_c {E : Type} [Fintype E] (g : HI.Site d → ℝ) (t : T) (G : C86Z.Coord T (Pl d) E → ℂ) :
    ∑ a, V84Z.row g t a * G a = ∑ x, (g x : ℂ) * G (.inl (t,vP d x)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [V84Z.row, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
  rw [Finset.sum_eq_single t (fun t'' _ h => by simp [h]) (by simp), ← Equiv.sum_comp (vP d)]
  simp
end FH.K9
#print axioms FH.K9.ext
#print axioms FH.K9.cf_le
#print axioms FH.K9.on_lab
#print axioms FH.K9.blk3
#print axioms FH.K9.ptest_sum
#print axioms FH.K9.row_c
