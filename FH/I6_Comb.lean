/-
I6_Comb. One coefficient per event bin, with an arbitrary readout family for
each bin (`ext_read`; `K9.ext` is the case of samples), and the bound of the
connected triples u{0,1,3} contracted with real weights on the bins of the
second density: `tri_bound`, the bound is F α times the largest partial sum of
the weights over an interval of sample times.
-/
import FH.I1_Comb
import FH.K9_Coef

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.I6
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S
open FH.V84K (LDom Tz)
open FH.V84R (nm Sub)
open FH.Q84.Need (cutO cutV)
open FH.W13.L.Phys (LProbes slice)
open FH.I1 (Side Relates cf comb1 comb_eq comb1_side one_side rsum)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ} {T E : Type} [Fintype T] [Fintype E]
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

/-- readout families for the values of k side by side -/
def glue {K : Type} (R : K → Readout J T) : Readout J (K × T) where
  read t := (R t.1).read t.2
  congr t := (R t.1).congr t.2
  zero t := (R t.1).zero t.2
  add t := (R t.1).add t.2

variable (b ε P hor c R₀ N ρ τ) in
/-- the coefficient of the function a in the family cut into m² bins -/
def cr (m : ℕ) (r : Readout J T) (a : (Interface.scalN b ε P hor d J c R₀ N).ι) (γ : HB d J)
    (v : Slot (Coord T (Pl d) (Fin (m^2) × E))) : ℂ :=
  (Interface.potN b ε P hor d J c R₀ r (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val a γ ∅ v

theorem ext_read {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F) (m : ℕ)
    (R : Fin (m^2) → Readout J T)
    (hp : ∀ k, Interface.Probes b ε hor d J (R k) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8) (a) {γ : HB d J} (hγ : γ ∈ Tz d J)
    (v : Fin (m^2) → Slot (Coord T (Pl d) (Fin (m^2) × E))) (i : Fin 4) (hv : ∀ k, ∃ l, v k i = some (.inr (k,l))) :
    ∑ k, ‖cr b ε P hor c R₀ N ρ τ m (R k) a γ (v k)‖ ≤ F a := by
  rcases Nat.eq_zero_or_pos (m^2) with h0 | h0
  · haveI : IsEmpty (Fin (m^2)) := by rw [h0]; infer_instance
    simpa using hF a
  haveI : Nonempty (Fin (m^2)) := ⟨⟨0,h0⟩⟩
  have hL : LProbes b ε hor d J (glue R) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8 := ⟨by norm_num, hp⟩
  refine le_trans ?_ (h8.1 (glue R) _ _ hL a γ hγ ∅)
  let bn : Pat (Fin (m^2) × E) → Fin (m^2) := fun p => match p i with
    | some (some e) => e.1
    | _ => Classical.arbitrary _
  refine le_trans (le_of_eq ?_) (extract _ id (fun k w => w = v k) bn ?_)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ (v k) (fun w => ‖Jet.pick (id k) _ w‖), if_pos (Finset.mem_univ _)]
    congr 1
    have hs : Sub (b := b) (ε := ε) (hor := hor) (d := d) (R k) (cutO d ρ (bin J (m^2)))
        (cutV b ε hor d τ (bin J (m^2))) (glue R) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) (fun t => (k,t)) id :=
      ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    have e := Sw.re_pot (π := 1) (P := P) (c := c) (R₀ := R₀) hs N a γ ∅ (v k)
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

/-- the slots of a connected triple u{0,1,3} -/
def sl3 {M : ℕ} (k : Fin M) (i : E) (x y : Pl d) : Slot (Coord Bool (Pl d) (Fin M × E)) :=
  ![some (.inr (k,i)), some (.inl (false,x)), none, some (.inl (true,y))]

variable (b ε P hor c R₀ N ρ τ) in
/-- the coefficient of a connected triple -/
def tri (m : ℕ) (s s' : Bool) (k l : Fin (m^2)) (α : (Interface.scalN b ε P hor d J c R₀ N).ι) (i : E) (x y : Pl d) (γ : HB d J) : ℂ :=
  cr b ε P hor c R₀ N ρ τ m (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) α γ (sl3 k i x y)

/-- the first two slots alone -/
def sl2 {M : ℕ} (k : Fin M) (i : E) (x : Pl d) : Slot (Coord Unit (Pl d) (Fin M × E)) :=
  ![some (.inr (k,i)), some (.inl ((),x)), none, none]

theorem tri_cf (m : ℕ) (s s' : Bool) (k l : Fin (m^2)) (α) (i : E) (x y : Pl d) (γ : HB d J) :
    tri b ε P hor c R₀ N ρ τ m s s' k l α i x y γ =
      cf b ε P hor c R₀ N (FH.I1.one (FH.V84S.pt J m 1 s k) (u4_mem J m s s' k l false)) (FH.I1.one (FH.V84S.pt J m 1 s' l) (u4_mem J m s s' k l true))
        (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) α γ ∅ (sl2 k i x) 3 y := by
  have hs : Sub (b := b) (ε := ε) (hor := hor) (d := d)
      (rsum (FH.I1.one (J := J) (FH.V84S.pt J m 1 s k) (u4_mem J m s s' k l false)) (FH.I1.one (FH.V84S.pt J m 1 s' l) (u4_mem J m s s' k l true)))
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))
      (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))
      (Sum.elim (fun _ => false) (fun _ => true)) id := by
    refine ⟨fun t f => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    rcases t with t | t <;> rfl
  have e := Sw.re_pot (π := 1) (P := P) (c := c) (R₀ := R₀) hs N α γ ∅ (update (FH.I1.ren (nm Sum.inl id) (sl2 k i x)) 3 (some (.inl (.inr (), y))))
  refine Eq.trans ?_ e
  unfold tri cr
  congr 1
  funext j
  fin_cases j <;> rfl

/-- **the triples against weights on the second density bin** -/
theorem tri_bound {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    (hr : Relates 8 b ε P hor d J c R₀ N) {m : ℕ}
    (hev : Interface.Probes b ε hor d J (Readout.sample (fun e : Empty => e.elim) (fun e => e.elim)) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8)
    (s s' : Bool) (w : Fin (m^2) → ℝ) {C : ℝ}
    (hw : ∀ I : Set ℝ, I.OrdConnected → |∑ l : Fin (m^2), if FH.V84S.pt J m 1 s' l ∈ I then w l else 0| ≤ C)
    (α) (i : E) (x y : Pl d) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    ∑ k, ‖∑ l, (w l : ℂ) * tri b ε P hor c R₀ N ρ τ m s s' k l α i x y γ‖ ≤ F α * C := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hw ∅ Set.ordConnected_empty)
  have key (δ : ℝ) (h0 : 0 < δ) : ∑ k, ‖∑ l, (w l : ℂ) * tri b ε P hor c R₀ N ρ τ m s s' k l α i x y γ‖ ≤ F α * (C + δ) := by
    have c0 : 0 < C + δ := by linarith
    let g : Fin (m^2) → ℝ := fun l => w l / (C + δ)
    have mm (k l : Fin (m^2)) (t : Bool) := u4_mem J m s s' k l t
    have gs : ∀ I : Set ℝ, I.OrdConnected → |∑ l : Fin (m^2), if FH.V84S.pt J m 1 s' l ∈ I then g l else 0| ≤ 1 := fun I hI => by
      have : ∑ l : Fin (m^2), (if FH.V84S.pt J m 1 s' l ∈ I then g l else 0) = (∑ l : Fin (m^2), if FH.V84S.pt J m 1 s' l ∈ I then w l else 0) / (C + δ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [g]
      rw [this, abs_div, abs_of_pos c0, div_le_one c0]
      exact (hw I hI).trans (by linarith)
    let r (k : Fin (m^2)) := FH.I1.one (J := J) (FH.V84S.pt J m 1 s k) (mm k k false)
    have s1 (k : Fin (m^2)) : Side b ε hor d J (r k) _ _ 1 := one_side hev _ (mm k k false)
    have s2 := comb1_side hev (hu := fun l => mm l l true) gs
    have eq (k : Fin (m^2)) : ∑ l, (w l : ℂ) * tri b ε P hor c R₀ N ρ τ m s s' k l α i x y γ =
        ((C + δ : ℝ) : ℂ) * cf b ε P hor c R₀ N (r k) (comb1 g (fun l : Fin (m^2) => FH.V84S.pt J m 1 s' l) fun l => mm l l true) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))
          α γ ∅ (sl2 k i x) 3 y := by
      rw [← comb_eq hr (s1 k) (by norm_num) g _ _ α hγ ∅ (sl2 k i x) 3 rfl y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [tri_cf, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      simp only [g]; field_simp
    have e2 := ext_read (T := Unit ⊕ Unit) hF h8 m (fun k => rsum (r k) (comb1 g (fun l : Fin (m^2) => FH.V84S.pt J m 1 s' l) fun l => mm l l true))
      (fun k => ((s1 k).sum s2).probes (by norm_num)) α hγ
      (fun k => update (FH.I1.ren (nm Sum.inl id) (sl2 k i x)) 3 (some (.inl (.inr (), y)))) 0 (fun k => ⟨i, rfl⟩)
    calc _ = ∑ k, (C + δ) * ‖cf b ε P hor c R₀ N (r k) (comb1 g (fun l : Fin (m^2) => FH.V84S.pt J m 1 s' l) fun l => mm l l true) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))
          α γ ∅ (sl2 k i x) 3 y‖ := Finset.sum_congr rfl fun k _ => by
            rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0]
      _ = (C + δ) * _ := (Finset.mul_sum _ _ _).symm
      _ ≤ (C + δ) * F α := mul_le_mul_of_nonneg_left e2 c0.le
      _ = _ := mul_comm _ _
  refine le_of_forall_pos_le_add fun η hη => ?_
  have f1 : 0 < F α + 1 := by linarith [hF α]
  refine (key (η / (F α + 1)) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [mul_div_assoc', div_le_iff₀ f1]
  nlinarith [hF α]
end FH.I6
#print axioms FH.I6.ext_read
#print axioms FH.I6.tri_bound
