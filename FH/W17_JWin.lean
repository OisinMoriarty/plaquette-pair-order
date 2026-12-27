/-
W17_JWin. The open operator side `W13.L.Phys.JWin` and `C86Q.Exact` for the family of W17_Family, from `JetExact`.
One set of responses `XR` serves all partitions of the cell, all channels and all cells. It is the heat response
divided by Zeff (factor pf/Zeff). PROVED here: the coefficient identities, `ExactBounds` with a constant that depends
on D.τ only, `Data`, `PinFree` and the probe norm of the windows. NOT proved here: `JetExact` (hypothesis `JetCh`).
-/
import FH.W17_Win
import FH.W17_Pin
import FH.W13L_Final
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W17
open Classical FH.PC FH.PD FH.C86Q FH.W14 FH.W14.Chan FH.W14.Reduce FH.W13 FH.C86Z FH.V84Z FH.AR

variable {D : Local} (b : SBas D) (ε μ : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]

/-- slopes and operators of one channel in the windows of a partition of the cell k -/
def roc (h₂ : 2 ≤ d) (ch : Fin 3) (k n : ℕ) (x : ℕ → ℝ) : ℝ → Ac d → Fin n × Link d → ℂ :=
  FH.Q84.Need.cutO d (fun s a i => ro3 b ε hor d h₂ s a (ch,i)) (wbin k x n)
def vec (h₂ : 2 ≤ d) (ch : Fin 3) (k n : ℕ) (x : ℕ → ℝ) : ℝ → (Ysy b ε hor d).V → Fin n × Link d → ℂ :=
  FH.Q84.Need.cutV b ε hor d (fun s v i => ve3 b ε hor d h₂ s v (ch,i)) (wbin k x n)
def opc (h₂ : 2 ≤ d) (ch : Fin 3) (k n : ℕ) (x : ℕ → ℝ) : ℝ → Fin n × Link d → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ :=
  FH.Q84.Need.cutM d (fun _ i => op3 b ε P hor d h₂ (ch,i)) D (wbin k x n)

/-- the responses, divided by Z -/
def XR (h₂ : 2 ≤ d) (Z : ℝ) : D84P.Responses d :=
  D84P.heatResponses (D.τ*J) D.τ (pf (D.τ*J) (two (Hmu D d ε μ)) / Z) (two (Hmu D d ε μ)) (D84G.rate D)
    (D84G.currents D fun e => zOp b ε P hor d h₂ e)

/-- **The only input**: `JetExact` for each single channel cut to the windows of the cell k. INPUT (group W14). -/
def JetCh (c : FH.C.Cst) (R₀ : ℝ) (N : ℕ) (h₂ : 2 ≤ d) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ) (δ : ℝ), HR.Path.Part n x δ → ∀ (ch : Fin 3) (S : Type) [Fintype S] (w : S → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ J),
    Junction.JetExact b ε μ P hor d J c R₀ (roc b ε hor d h₂ ch k n x) (vec b ε hor d h₂ ch k n x) N w hw (opc b ε P hor d h₂ ch k n x)

variable {b ε μ P hor d J}

theorem part_O (h₂ : 2 ≤ d) (ch : Fin 3) (k n : ℕ) (x : ℕ → ℝ) : (Wins.part n x ch).O (coupA b ε hor d h₂) h₂ k = roc b ε hor d h₂ ch k n x := by
  funext s a e
  unfold roc wbin Wins.O Wins.part FH.Q84.Need.cutO ro3
  simp only [FH.C86Q.win, Set.mem_Ioc]
  split_ifs <;> simp

theorem part_V (h₂ : 2 ≤ d) (ch : Fin 3) (k n : ℕ) (x : ℕ → ℝ) : (Wins.part n x ch).V (coupA b ε hor d h₂) h₂ k = vec b ε hor d h₂ ch k n x := by
  funext s v e
  unfold vec wbin Wins.V Wins.part FH.Q84.Need.cutV ve3
  simp only [FH.C86Q.win, Set.mem_Ioc]
  split_ifs <;> simp

theorem sum3' (f : Ev3 d → ℝ) : ∑ e, f e = ∑ c, ∑ i, f (c,i) := Fintype.sum_prod_type f

/-- one term of a family sum -/
theorem one_ch (f : Ev3 d → ℂ) (ch : Fin 3) : ∑ i, ‖f (ch,i)‖ ≤ ∑ e, ‖f e‖ := by
  rw [sum3' fun e => ‖f e‖]
  exact Finset.single_le_sum (f := fun c => ∑ i, ‖f (c,i)‖) (fun c _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ ch)

/-- one channel -/
theorem data_one (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ) (h₂ : 2 ≤ d) (ch : Fin 3) :
    Data b ε μ P hor d (fun s a i => ro3 b ε hor d h₂ s a (ch,i)) (fun s v i => ve3 b ε hor d h₂ s v (ch,i)) (fun _ i => op3 b ε P hor d h₂ (ch,i)) 4 :=
  ⟨hD, h0, ev, h4, hτ, hμ, fun s i => tied3 hD hτ h₂ s (ch,i), fun s a => (one_ch _ ch).trans (ord3 h₂ s a), fun _ _ => measurable_const,
    fun s v => (one_ch _ ch).trans (vert3 hD h₂ s v), fun _ _ => measurable_const, fun _ _ _ => ⟨measurable_const, _, fun _ => le_rfl⟩⟩

/-- **the windows satisfy `Data`** with the constant 4, for every partition -/
theorem data_win (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ) (h₂ : 2 ≤ d) (ch : Fin 3)
    {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (h : HR.Path.Part n x δ) {k : ℕ} (hk : k < J) :
    Data b ε μ P hor d (roc b ε hor d h₂ ch k n x) (vec b ε hor d h₂ ch k n x) (opc b ε P hor d h₂ ch k n x) 4 :=
  data_cut (data_one hD h0 ev h4 hτ hμ h₂ ch) (wbins (J := J) h hk)

theorem pin_win (hD : D.Good) (h₂ : 2 ≤ d) (ch : Fin 3) (k n : ℕ) (x : ℕ → ℝ) : PinFree (b := b) (ε := ε) (hor := hor) (d := d) (vec b ε hor d h₂ ch k n x) := by
  intro s v e h
  unfold vec FH.Q84.Need.cutV
  change (if _ then ve3 b ε hor d h₂ s v (ch,e.2) else 0) = 0
  rw [pin3 hD h₂ s v (ch,e.2) h, ite_self]

/-- `JetCh` from `JetExact` for all data without pin slopes -/
theorem jetCh_of {c : FH.C.Cst} {R₀ : ℝ} {N : ℕ} (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ) (h₂ : 2 ≤ d)
    {k : ℕ} (hk : k < J)
    (H : ∀ (S E : Type) [Fintype S] [Fintype E] (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
      (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ), Data b ε μ P hor d ρ τ O 4 → PinFree τ →
      ∀ (w : S → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ J), Junction.JetExact b ε μ P hor d J c R₀ ρ τ N w hw O) :
    JetCh b ε μ P hor d J c R₀ N h₂ k := fun n x δ h ch S _ w hw =>
  H S (Fin n × Link d) _ _ _ (data_win hD h0 ev h4 hτ hμ h₂ ch h hk) (pin_win hD h₂ ch k n x) w hw

theorem probes_win (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (h₂ : 2 ≤ d) (ch : Fin 3)
    {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (h : HR.Path.Part n x δ) {k : ℕ} (hk : k < J) :
    Interface.Probes b ε hor d J (noRead J) ((Wins.part n x ch).O (coupA b ε hor d h₂) h₂ k) ((Wins.part n x ch).V (coupA b ε hor d h₂) h₂ k) 8 := by
  have q := data_win (b := b) (μ := P.μ) (hor := hor) hD h0 ev h4 hτ rfl h₂ ch h hk
  rw [part_O, part_V]
  exact probes_of (fun s a => (q.ord s a).trans (by norm_num)) q.ordm
    (fun s v => (q.vert s v).trans (by have : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _; linarith)) q.vertm

/-- **both coefficient clauses of `C86Q.Exact`**, unconditional up to Z ≠ 0 -/
theorem coeffs (hD : D.Good) (h₂ : 2 ≤ d) {Z : ℝ} (hZ : Z ≠ 0) {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (h : HR.Path.Part n x δ) {k : ℕ} (hk : k < J) (ch : Fin 3) :
    let A := zex (model D ε μ d J (fun t : Empty => t.elim) (opc b ε P hor d h₂ ch k n x))
    let X := XR b ε μ P hor d J h₂ Z
    (ch = 2 → ∀ i, ∑ m, A (one (m,i)) = (Z * X.one i : ℝ)) ∧
    ∀ (w : Link d → ℝ) (m : Fin n), ∑ i, ∑ j, (w i * w j : ℝ) * A (duo (m,i) (m,j)) =
      (Z * (if ch = 2 then X.count w (x m) (x (m+1)) else X.signed (decide (ch = 0)) w (x m) (x (m+1))) : ℝ) := by
  intro A X
  have hO : ∀ i, Herm (op3 b ε P hor d h₂ (ch,i)) := fun i => herm3 hD h₂ (ch,i)
  refine ⟨fun hc i => ?_, fun w m => ?_⟩
  · subst hc
    refine (zw_one_sum (ε := ε) (μ := μ) (J := J) hD hO h hk i).trans ?_
    congr 1
    change _ = Z * (pf (D.τ*J) (two (Hmu D d ε μ)) / Z * D.τ * (HI.gib (D.τ*J) (two (Hmu D d ε μ)) (D84G.rate D i)).re)
    rw [op_l]; field_simp
  · refine (zw_two (ε := ε) (μ := μ) (J := J) hD hO h hk w m).trans ?_
    congr 1
    fin_cases ch
    · change _ = Z * (pf (D.τ*J) (two (Hmu D d ε μ)) / Z * D.τ^2 * D84P.rectangle (D.τ*J) D.τ (two (Hmu D d ε μ)) (D84P.weighted (Je D.bF) w) (x m) (x (m+1)))
      change _ * (_ * D84P.rectangle _ _ _ (D84P.weighted (Je D.bF) w) _ _) = _
      field_simp
    · change _ = Z * (pf (D.τ*J) (two (Hmu D d ε μ)) / Z * D.τ^2 * D84P.rectangle (D.τ*J) D.τ (two (Hmu D d ε μ)) (D84P.weighted (fun e => zOp b ε P hor d h₂ e) w) (x m) (x (m+1)))
      change _ * (_ * D84P.rectangle _ _ _ (D84P.weighted (fun e => zOp b ε P hor d h₂ e) w) _ _) = _
      field_simp
    · change _ = Z * (pf (D.τ*J) (two (Hmu D d ε μ)) / Z * D.τ^2 * D84P.rectangle (D.τ*J) D.τ (two (Hmu D d ε μ)) (D84P.weighted (D84G.rate D) w) (x m) (x (m+1)))
      change _ * (_ * D84P.rectangle _ _ _ (D84P.weighted (D84G.rate D) w) _ _) = _
      field_simp

/-- the constant of the bounds: it depends on D.τ only -/
def MX (D : Local) : ℝ := D84P.heatBudget 1 D.τ 2

/-- **`ExactBounds` for the same responses**, from the ratio of the partition functions with an error at most 1 -/
theorem XR_bounds (hD : D.Good) (h₂ : 2 ≤ d) {Z M : ℝ} (hZ : 0 < Z) (hr : |pf (D.τ*J) (two (Hmu D d ε μ)) / Z - 1| ≤ 1) (hM : MX D ≤ M) :
    D84P.ExactBounds (XR b ε μ P hor d J h₂ Z) M := by
  have hY := two_herm (Hmu_herm D d ε μ)
  have j1 : (1:ℝ) ≤ J := by exact_mod_cast NeZero.one_le
  have t := hD.τpos
  exact bounds3 (b := b) (ε := ε) (P := P) (hor := hor) hD h₂ hY (H := 1) (η := 1) (B := D.τ) (by positivity) t.le (by nlinarith) le_rfl
    (div_nonneg (pf_pos hY _).le hZ.le) zero_le_one le_rfl (by simpa using hr) hM

/-- **`JWin` from `JetExact`** -/
theorem jwin {c : FH.C.Cst} {R₀ : ℝ} {N : ℕ} (hD : D.Good) (h₂ : 2 ≤ d) {k : ℕ} (hk : k < J) (hZ : 0 < Interface.Zeff b ε P hor d J c R₀ N)
    (H : JetCh b ε μ P hor d J c R₀ N h₂ k) :
    L.Phys.JWin b ε μ hor P d J c R₀ N (coupA b ε hor d h₂) h₂ k (XR b ε μ P hor d J h₂ (Interface.Zeff b ε P hor d J c R₀ N)) := by
  intro n x δ h ch
  refine ⟨opc b ε P hor d h₂ ch k n x, fun S _ w hw => ?_, coeffs hD h₂ hZ.ne' h hk ch⟩
  rw [part_O, part_V]
  exact H n x δ h ch S w hw

/-- **`C86Q.Exact` for all cells, from `JetExact`** and the inputs of `W13.L.Phys.exact_b`; one X for all cells -/
theorem exact_all (hD : D.Good) (c : FH.C.Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ V₀ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε μ : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J],
      0 < ε → 3 * P.σ ≤ 1 → P.τ = D.τ → |P.μ| ≤ 1 → Even d → 4 ≤ d → ∀ N, 0 < N → L.Phys.Inputs b ε hor P d J c A R₀ N → L.Phys.Deep c R₀ V₀ d J N →
      0 < Interface.Zeff b ε P hor d J c R₀ N → MeasureTheory.IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N) →
      ∀ (h₂ : 2 ≤ d) (k : ℕ), k < J → JetCh b ε μ P hor d J c R₀ N h₂ k →
      FH.C86Q.Exact b ε hor d (coupA b ε hor d h₂) h₂ P J c R₀ N k (Nn d ^ 40)⁻¹ (XR b ε μ P hor d J h₂ (Interface.Zeff b ε P hor d J c R₀ N)) := by
  obtain ⟨R₁, V₀, h1, H⟩ := L.Phys.exact_b hD c hc A hA
  refine ⟨R₁, V₀, h1, ?_⟩
  intro R₀ hR ε μ b P hor d J _ _ e0 hσ hτ hμ hd h4 N hN i dp z pl h₂ k hk hj
  exact H R₀ hR ε μ b P hor d J e0 hσ hτ hμ hd h4 N hN i dp z pl _ h₂ k _ (fun n x δ h ch => probes_win hD e0 hd h4 hτ h₂ ch h hk) (jwin hD h₂ hk z hj)

#print axioms data_win
#print axioms pin_win
#print axioms jetCh_of
#print axioms coeffs
#print axioms XR_bounds
#print axioms jwin
#print axioms exact_all
end FH.W17
