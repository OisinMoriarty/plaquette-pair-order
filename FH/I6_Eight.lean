/-
I6_Eight. The term u{0,1,3} A' of (H22) at one retained history.
* `i4_eight`  the term as a sum over the functions: triple times current increment;
* `V8`        the coefficient of one label (bond, density, singleton density);
* `eight_eq`  sum of all bins = Σ_α avvValue (V8 α) + `Er`, Er = the edge bins;
* `V8_rep`    the bound |V8| ≤ F α c for every bound c of the centred column;
* `Er_le`     |Er| ≤ `Wt8` times the bound of the edge currents.
-/
import FH.I6_Read
import FH.I6_Comb
import FH.I1_Curr
import FH.I7_Item

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.I6
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S
open FH.V84K (LDom Tz DenLoc ZeroT cl_units)
open FH.Q84.Need (cutO cutV)
open FH.I1 (Relates gz loc part Part)
open FH.K8 (dc dc_mem)
open FH.K9 (ucell)
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)

/-! ### finite sums -/
section fin
variable {A E X K Z : Type} [Fintype A] [Fintype E] [Fintype X] [Fintype K] [Fintype Z]

theorem reo (g h : E → X → ℂ) (t : A → E → K → K → X → X → ℂ) (cc : E → K → ℂ) :
    ∑ e, ∑ e', ∑ k, ∑ l, (∑ α, ∑ x, ∑ y, g e x * (h e' y * t α e k l x y)) * cc e' l =
      ∑ α, ∑ e, ∑ x, ∑ y, g e x * ∑ k, ∑ l, (∑ e', h e' y * cc e' l) * t α e k l x y := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  have q := Fintype.sum_equiv (⟨fun p => (p.2.2.2.2.1,p.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2,p.2.2.1,p.2.2.2.1,p.2.1),
    fun p => (p.2.1,p.2.2.2.2.2.2,p.2.2.2.2.1,p.2.2.2.2.2.1,p.1,p.2.2.1,p.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ :
      E × E × K × K × A × X × X ≃ A × E × X × X × K × K × E)
    (fun p => g p.1 p.2.2.2.2.2.1 * (h p.2.1 p.2.2.2.2.2.2 * t p.2.2.2.2.1 p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) * cc p.2.1 p.2.2.2.1)
    (fun p => g p.2.1 p.2.2.1 * (h p.2.2.2.2.2.2 p.2.2.2.1 * cc p.2.2.2.2.2.2 p.2.2.2.2.2.1 * t p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.1 p.2.2.2.1))
    fun p => by dsimp only [Equiv.coe_fn_mk]; ring
  simpa only [Fintype.sum_prod_type] using q

theorem avB_sum (F : Z → Bool → Bool → ℂ) : ∑ i, avB (F i) = avB fun s s' => ∑ i, F i s s' := by
  unfold avB
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
theorem avB_mul (a : ℂ) (F : Bool → Bool → ℂ) : a * avB F = avB fun s s' => a * F s s' := by
  unfold avB; simp only [Finset.mul_sum, mul_div_assoc']
theorem avB_add (F G : Bool → Bool → ℂ) : avB (fun s s' => F s s' + G s s') = avB F + avB G := by
  unfold avB; simp only [Finset.sum_add_distrib, add_div]

/-- a label in every coordinate is hit exactly once -/
theorem once {κ : Type} [Fintype κ] [DecidableEq κ] (p q : κ) (z : ℂ) : ∑ i, ∑ j, (if p = i ∧ q = j then z else 0) = z := by
  simp [ite_and]
end fin

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}

theorem jp : 0 < J := Nat.pos_of_ne_zero (NeZero.ne J)

/-- the time in the cell -/
theorem loc_cell {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (l : Fin (m^2)) : 0 ≤ loc J m (ucell J m l) l := by
  have := (FH.K9.bin_cell jp hm hd (l:ℕ)).1
  unfold loc; linarith

variable (b ε P hor c R₀ N) in
/-- the triple coefficient of the a family -/
def tr (h₂ : 2 ≤ d) (m : ℕ) (s s' : Bool) (k l : Fin (m^2)) (α : (Interface.scalN b ε P hor d J c R₀ N).ι) (e : Link d) (x y : HI.Site d) (γ : HB d J) : ℂ :=
  tri b ε P hor c R₀ N (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) m s s' k l α (0,e) (vP d x) (vP d y) γ

/-- the reading hypotheses at the couplings of the a legs -/
structure Reg (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ A : ℝ) (N : ℕ) (h₂ : 2 ≤ d) (Cs δ₀ : ℝ) : Prop where
  good : D.Good
  early : EarlierT b ε P hor d J c R₀ A N
  mom : AllMom b ε P hor d J c R₀ N
  loc : LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N
  h9 : H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀
  ν : 0 < c.ν
  δ : 0 ≤ δ₀
  C : 0 ≤ Cs

variable {h₂ : 2 ≤ d} {Cs δ₀ : ℝ}
local notation "𝐐" => path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂
local notation "ρ₃" => FH.W17.ro3 b ε hor d h₂
local notation "τ₃" => FH.W17.ve3 b ε hor d h₂

/-- **one joining term** -/
theorem i4_eight [Fintype (Lab' b ε P hor d J c R₀ N)] (H : Reg b ε P hor d J c R₀ A N h₂ Cs δ₀) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (s s' : Bool) (e e' : Link d) (k l : Fin (m^2)) (γ : HB d J) (hγ : γ ∈ Tz d J) :
    I4 b ε P hor (J := J) c R₀ ρ₃ τ₃ N f o (fun e => (0,e)) m s s' e e' k l 8 γ =
      Complex.I * ((∑ α : Lab' b ε P hor d J c R₀ N, ∑ x, ∑ y, (f e x : ℂ) * ((f e' y : ℂ) * tr b ε P hor c R₀ N h₂ m s s' k l α.1 e x y γ)) *
        ((𝐐).inc (𝐐).A e' (ucell J m l) (loc J m (ucell J m l) l) (loc J m (ucell J m l) (l+1)) γ : ℂ)) := by
  let r := Readout.sample (J := J) (u4 J m s s' k l) (u4_mem J m s s' k l)
  let p := p4 (d := d) (f e) (f e') ((0 : Fin 3),e) ((0 : Fin 3),e') k l
  have rd := read_A h₂ H.good H.early H.mom H.loc H.h9 H.ν H.δ H.C l (ucell J m l) (loc_cell hm hd l)
    (show ((ucell J m l : ℕ) : ℝ) + loc J m (ucell J m l) l = lft J (m^2) l by unfold loc; ring)
    (show ((ucell J m l : ℕ) : ℝ) + loc J m (ucell J m l) (l+1) = lft J (m^2) (l+1) by unfold loc; ring) r p 2 e' rfl γ hγ
  change V84Z.blk p ((Interface.potN b ε P hor d J c R₀ r (cutO d ρ₃ (bin J (m^2))) (cutV b ε hor d τ₃ (bin J (m^2))) N).on Finset.univ γ ∅) {0,1,3} * _ = _
  refine (congrArg _ rd).trans ?_
  rw [FH.K9.blk3]
  have q : (∑ z, p 0 z * ∑ z1, p 1 z1 * ∑ z2, p 3 z2 * ((Interface.potN b ε P hor d J c R₀ r (cutO d ρ₃ (bin J (m^2))) (cutV b ε hor d τ₃ (bin J (m^2))) N).on Finset.univ γ ∅)
      (update (update (update vacant 0 (some z)) 1 (some z1)) 3 (some z2))) =
      ∑ α : Lab' b ε P hor d J c R₀ N, ∑ x, ∑ y, (f e x : ℂ) * ((f e' y : ℂ) * tr b ε P hor c R₀ N h₂ m s s' k l α.1 e x y γ) := by
    refine (FH.K9.ptest_sum k ((0 : Fin 3),e) _).trans ?_
    refine (FH.K9.row_c (f e) false _).trans ?_
    have e1 (x : HI.Site d) := FH.K9.row_c (E := Fin (m^2) × FH.W17.Ev3 d) (f e') true fun z2 => ((Interface.potN b ε P hor d J c R₀ r (cutO d ρ₃ (bin J (m^2))) (cutV b ε hor d τ₃ (bin J (m^2))) N).on Finset.univ γ ∅)
      (update (update (update vacant 0 (some (.inr (k,((0 : Fin 3),e))))) 1 (some (.inl (false,vP d x)))) 3 (some z2))
    refine (Finset.sum_congr rfl fun x _ => congrArg _ ((e1 x).trans (Finset.sum_congr rfl fun y _ => congrArg _ (FH.K9.on_lab r _ _ γ _)))).trans ?_
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun α _ => ?_
    congr 2
    unfold tr tri cr
    congr 1
    funext j; fin_cases j <;> rfl
  refine (congrArg (· * _) q).trans ?_
  ring
end FH.I6
#print axioms FH.I6.i4_eight
