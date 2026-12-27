/-
V84K_Adm. The clause `adm` of `Kernels` for group B of H.13 (modules C86*)'s book: the contracted
second density block is ONE sample, with both legs in the unit cell itself.
From LDom (local H8, open), DenLoc and ZeroT (both proved from EarlierT).
-/
import FH.V84K_Zero
import FH.V84S_Close
import FH.RQ_Off

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.V84K
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {T E : Type} [Fintype T] [Fintype E]

/-- two density slots -/
def two (i j : Fin 4) (p q : Coord T (Pl d) E) : Slot (Coord T (Pl d) E) := update (update vacant i (some p)) j (some q)

theorem cl_units {S : Finset (RC d J)} {x : HI.Site d} {k : Fin J} (h : cl (vP d x) k ∈ S) : (x,k) ∈ units S := by
  have := unit_mem h
  simpa [unit, cl] using this

variable (b ε P hor c R₀ N) in
/-- the second density coefficients of the function a at two density coordinates -/
def KK (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (i j : Fin 4) (t t' : T) (γ : HB d J)
    (a : Lab' b ε P hor d J c R₀ N) : FH.J86.E.Density d ℂ := fun x y =>
  (Interface.potN b ε P hor d J c R₀ r ρ τ N).val a.1 γ ∅ (two i j (.inl (t,vP d x)) (.inl (t',vP d y)))

/-- **Admissibility of the density kernels of one function.** -/
theorem kk_vv {f : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hf : ∀ a, 0 ≤ f a)
    {u : T → ℝ} {hu : ∀ t, 0 ≤ u t ∧ u t ≤ J} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    {γ : HB d J} (hγ : γ ∈ Tz d J)
    (hm : ∀ a, ((Interface.potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).val a γ ∅).mass ≤ f a)
    (hl : DenLoc b ε P hor d J c R₀ N) (hz : ZeroT b ε P hor d J c R₀ N (Readout.sample u hu) ρ τ)
    {i j : Fin 4} (hij : i ≠ j) {t t' : T} {k l : Fin J} (h0 : (k:ℝ) ≤ u t) (h1 : u t ≤ k + 1) (g0 : (l:ℝ) ≤ u t') (g1 : u t' ≤ l + 1)
    {A : ℝ} (hA : 1 ≤ A) (a : Lab' b ε P hor d J c R₀ N) :
    FH.J86.E.VV (book f hf) A a k l (KK b ε P hor c R₀ N (Readout.sample u hu) ρ τ i j t t' γ a) := by
  set Y := (Interface.potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).val a.1 γ ∅ with hY
  have z (s : T) := zeroSum_iff.1 (hz a.1 γ hγ ∅ s)
  refine FH.J86.E.VV.of_legs (fun y => ?_) (fun x => ?_) (fun x y h => ?_) (fun x y => ?_)
  · have h := congrFun (z t i) (update vacant j (some (.inl (t',vP d y))))
    rw [hit_apply, if_pos (by rw [Function.update_of_ne hij]; rfl)] at h
    change ∑ x, Y (two i j (.inl (t,vP d x)) (.inl (t',vP d y))) = 0
    refine Eq.trans ?_ h
    rw [← Equiv.sum_comp (vP d)]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact update_comm hij _ _ _
  · have h := congrFun (z t' j) (update vacant i (some (.inl (t,vP d x))))
    rw [hit_apply, if_pos (by rw [Function.update_of_ne hij.symm]; rfl)] at h
    change ∑ y, Y (two i j (.inl (t,vP d x)) (.inl (t',vP d y))) = 0
    refine Eq.trans ?_ h
    rw [← Equiv.sum_comp (vP d)]
    rfl
  · constructor
    · by_contra hc
      exact h (hl u hu ρ τ t (vP d x) k h0 h1 a.1 (fun h' => hc (cl_units h')) γ hγ ∅ _ ⟨i, by simp [two, hij]⟩)
    · by_contra hc
      exact h (hl u hu ρ τ t' (vP d y) l g0 g1 a.1 (fun h' => hc (cl_units h')) γ hγ ∅ _ ⟨j, by simp [two]⟩)
  · have h1 : ‖Y (two i j (.inl (t,vP d x)) (.inl (t',vP d y)))‖ ≤ Y.mass :=
      Finset.single_le_sum (f := fun v => ‖Y v‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    exact (h1.trans (hm a.1)).trans (le_mul_of_one_le_left (hf a.1) hA)

/-- a density block of the whole potential is the sum over the functions -/
theorem blk_sum (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (γ : HB d J)
    {i j : Fin 4} (hij : i < j) (t t' : T) (p : Fin 4 → Coord T (Pl d) E → ℂ) (g g' : HI.Site d → ℝ)
    (hi : p i = V84Z.row g t) (hj : p j = V84Z.row g' t') :
    V84Z.blk p ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) {i,j} =
      ∑' a : Lab' b ε P hor d J c R₀ N, ∑ x, ∑ y, g x • g' y • KK b ε P hor c R₀ N r ρ τ i j t t' γ a x y := by
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  set Y := Interface.potN b ε P hor d J c R₀ r ρ τ N with hY
  have hon (v : Slot (Coord T (Pl d) E)) : Y.on Finset.univ γ ∅ v = ∑ a : Lab' b ε P hor d J c R₀ N, Y.val a.1 γ ∅ v := by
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
  rw [Sw.blk_two _ hij, hi, hj, tsum_fintype]
  have rs (g : HI.Site d → ℝ) (t : T) (F : Coord T (Pl d) E → ℂ) :
      ∑ a, V84Z.row g t a * F a = ∑ x, (g x : ℂ) * F (.inl (t,vP d x)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [V84Z.row, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
    rw [Finset.sum_eq_single t (fun t'' _ h => by simp [h]) (by simp), ← Equiv.sum_comp (vP d)]
    simp
  rw [rs]
  simp only [rs, hon]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum, Complex.real_smul]
  rfl

theorem packet_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ok : V → Prop} {z : V} (h : ok z) :
    FH.J86.E.Packet ok 1 z := by
  have := FH.J86.E.Packet.finite (ok := ok) (𝕜 := ℝ) {()} (fun _ => 1) (fun _ => z) (fun _ _ => h)
  simpa using this

/-- **Clause `adm` of `Kernels`.** -/
theorem adm {f : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hf : ∀ a, 0 ≤ f a) (h8 : LDom b ε P hor d J c R₀ N 8 f)
    {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (hp : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu) ρ τ 8)
    (hl : DenLoc b ε P hor d J c R₀ N)
    (hz : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), ZeroT b ε P hor d J c R₀ N (Readout.sample u hu) ρ τ)
    {U : FH.J86.E.Shifts J} (hU : ∀ k, FH.J86.E.Included U k k) {A : ℝ} (hA : 1 ≤ A)
    (g : Link d → HI.Site d → ℝ) (i : Link d) (k : Fin J) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N,
      FH.J86.E.Packet (FH.J86.E.Sample (book f hf) g A U k k i i) 1 (vvB b ε P hor c R₀ ρ τ N (g i) k s hs γ) := by
  filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
  have hu := uv_mem (J := J) k.isLt hs
  refine packet_one ⟨k, k, KK b ε P hor c R₀ N (Readout.sample (uv k s) hu) ρ τ 1 3 false false γ, hU k, hU k, fun a => ?_, ?_⟩
  · exact kk_vv hf hγ (fun a => h8.dom _ ρ τ (hp _ hu) a γ hγ ∅) hl (hz _ hu) (by decide)
      (le_add_of_nonneg_right hs.1) (add_le_add_left hs.2 _) (le_add_of_nonneg_right hs.1) (add_le_add_left hs.2 _) hA a
  · exact blk_sum (Readout.sample (uv k s) hu) ρ τ γ (i := 1) (j := 3) (by decide) false false _ (g i) (g i) rfl rfl
end FH.V84K
#print axioms FH.V84K.adm
