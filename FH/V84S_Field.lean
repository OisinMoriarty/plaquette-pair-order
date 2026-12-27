/-
V84S_Field. `Q84.Field` on group B of H.13 (modules C86*)'s path, from group A of H.13 (modules W13_*, W13L_*)'s `Request` and one
named matching statement `Match` about the effective law.

`Match` IS INPUT AND NOT PROVED HERE. It contains no matrix, no trace and no
residual of H.7: only kernels, one-sided limits and integrability under the
effective law. All of (H19), (H22) and the density moment on the exact side,
the residuals and the square S*S are discharged.
-/
import FH.V84S_Square
import FH.V84Z_Path
import FH.Q84_Probe
import FH.C86Q_Path

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84S
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z FH.Q84.Need FH.V84J
open FH.V84R (nm Sub)
open FH.C86F.Physical (times ordSlope verSlope Aux)

variable {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  {c : Cst} {R₀ : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {Op : E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {N : ℕ} {η : ℝ}

/-- the density block at one time does not depend on the family around it -/
theorem row_nat {r : Readout J T} {v : ℝ} {hv : ∀ _ : Unit, 0 ≤ v ∧ v ≤ J} (t : T)
    (h : ∀ F, r.read t F = (Readout.sample (J := J) (fun _ : Unit => v) hv).read () F)
    (f : HI.Site d → ℝ) (i : Fin 4) (p : Fin 4 → Coord T (Pl d) E → ℂ) (hp : p i = V84Z.row f t) (γ : HB d J) :
    blk p ((potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) {i} =
      blk (fun _ => V84Z.row f ()) ((potN b ε P hor d J c R₀ (Readout.sample (J := J) (fun _ : Unit => v) hv)
        (fun _ _ (e : Empty) => e.elim) (fun _ _ e => e.elim) N).on Finset.univ γ ∅) {i} := by
  have hs : Sub (b := b) (ε := ε) (hor := hor) (d := d) (Readout.sample (J := J) (fun _ : Unit => v) hv)
      (fun _ _ (e : Empty) => e.elim) (fun _ _ e => e.elim) r ρ τ (fun _ => t) (fun e => e.elim) :=
    ⟨fun _ F => h F, fun _ _ e => e.elim, fun _ _ e => e.elim⟩
  refine ((Sw.re_pot (π := 1) (P := P) (c := c) (R₀ := R₀) hs N).on Finset.univ γ ∅).blk1 ?_ rfl ?_ ?_
  · rintro (⟨⟨⟩,x⟩ | e) (⟨⟨⟩,y⟩ | e') h
    · have : x = y := by simpa [nm] using h
      rw [this]
    · exact e'.elim
    · exact e.elim
    · exact e.elim
  · rw [hp]
    rintro (⟨⟨⟩,x⟩ | e)
    · change V84Z.row (E := E) f t (.inl (t,x)) = V84Z.row (E := Empty) f () (.inl ((),x))
      simp [V84Z.row]
    · exact e.elim
  · rw [hp]
    rintro (⟨t',x⟩ | e) h
    · have : t' ≠ t := fun e => h ⟨.inl ((),x), by simp [nm, e]⟩
      simp [V84Z.row, this]
    · rfl

/-- **The density factor is the primitive B of the path**, for any family. -/
theorem B_read (hD : D.Good) (h₂ : 2 ≤ d) {k : ℕ} (hk : k < J) {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1)
    {u : T → ℝ} (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (t : T) (ht : u t = k + s)
    (f : HI.Site d → ℝ) (i : Fin 4) (p : Fin 4 → Coord T (Pl d) E → ℂ) (hp : p i = V84Z.row f t) (γ : HB d J) :
    rd (p i) (dens d J (Readout.sample u hu) γ) +
      blk p ((potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).on Finset.univ γ ∅) {i} =
      ((∑ x, f x * (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s : ℝ) : ℂ) := by
  have hv : ∀ _ : Unit, 0 ≤ (k:ℝ) + s ∧ (k:ℝ) + s ≤ J := fun _ => ht ▸ hu t
  have h1 := blk_row (b := b) (ε := ε) (hor := hor) (P := P) (c := c) (R₀ := R₀) (N := N) (E := Empty) (T := Unit) hD h₂ hk
    (s := fun _ => s) (fun _ => hs) (fun _ _ e => e.elim) (fun _ _ e => e.elim) γ () f (fun _ => V84Z.row f ()) i rfl
  have n1 := row_nat (P := P) (c := c) (R₀ := R₀) (N := N) (r := times k hk (fun _ : Unit => s) fun _ => hs)
    (ρ := ordSlope k (fun _ : Unit => s) fun _ _ (e : Empty) => e.elim)
    (τ := verSlope b ε hor h₂ k (fun _ : Unit => s) fun _ _ (e : Empty) => e.elim)
    (v := (k:ℝ)+s) (hv := hv) () (fun F => rfl) f i (fun _ => V84Z.row f ()) rfl γ
  rw [n1] at h1
  rw [row_nat (v := (k:ℝ)+s) (hv := hv) t (fun F => by
    change ((F (u t) : ℝ) : ℂ) = ((F (k+s) : ℝ) : ℂ); rw [ht]) f i p hp γ, ← h1]
  congr 1
  rw [hp, rd_row]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  change (((vl γ.1 (vP d x) (u t)).n : ℝ) : ℂ) = _
  rw [ht]

/-! ## the density moment -/
variable (q : FH.C86Q.Couplings b ε hor d) (h₂ : 2 ≤ d)

/-- both density slots at the time k + s -/
def uv (k : ℕ) (s : ℝ) : Bool → ℝ := fun _ => k + s
theorem uv_mem {k : ℕ} (hk : k < J) {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (t : Bool) : 0 ≤ uv k s t ∧ uv k s t ≤ J :=
  ⟨add_nonneg (Nat.cast_nonneg k) hs.1, (add_le_add_left hs.2 _).trans (by exact_mod_cast hk)⟩

variable (b ε P hor c R₀ ρ τ N) in
/-- the second density block, contracted with the row f in both slots -/
def vvB (f : HI.Site d → ℝ) (k : Fin J) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (γ : HB d J) : ℂ :=
  blk (![0, V84Z.row f false, 0, V84Z.row f false] : Fin 4 → Coord Bool (Pl d) E → ℂ)
    ((potN b ε P hor d J c R₀ (Readout.sample (uv k s) (uv_mem k.isLt hs)) ρ τ N).on Finset.univ γ ∅) {1,3}

def dErr (d : ℕ) [NeZero d] (K η : ℝ) : ℝ := (K^2 + (K * (6 * Nn d + 1))^2) * η

/-- **`J86S.DensityMoment` on the path**, from `Request`. -/
def densityMoment (hD : D.Good) (h : Request b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    (hB : ∀ (k : Fin J) s x, 0 ≤ s → s ≤ 1 → AEStronglyMeasurable
      (fun γ => (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s) (law b ε P hor d J c R₀ N))
    (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {K : ℝ} (hK : 1 ≤ K) (hf : ∀ e x, |f e x| ≤ K)
    (ho : ∀ e, |o e| ≤ K) (r₀ : ℝ) {C : ℝ} (hC : 2 * dErr d K η ≤ C)
    (t : Link d × Fin J → ℝ) (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1) :
    J86S.DensityMoment (FH.C86Q.path b ε P hor d J c R₀ N q h₂) f o
      (J86S.exactMoment D ⟨r₀, ε, d, D.τ*J, μ⟩ f o) C := by
  have key (z : Link d × Fin J) :
      let Q := FH.C86Q.path b ε P hor d J c R₀ N q h₂
      Integrable (fun γ => ((HR.Rt Q f o z.1 z.2 (t z) γ ^ 2 : ℝ) : ℂ) + vvB b ε P hor c R₀ ρ τ N (f z.1) z.2 (t z) (ht z) γ) Q.ℙ ∧
      ‖(∫ γ, ((HR.Rt Q f o z.1 z.2 (t z) γ ^ 2 : ℝ) : ℂ) + vvB b ε P hor c R₀ ρ τ N (f z.1) z.2 (t z) (ht z) γ ∂Q.ℙ) -
        HI.gib (D.τ * J) (two (Hmu D d ε μ)) (Wfld f o z.1 * Wfld f o z.1)‖ ≤ dErr d K η := by
    intro Q
    have hu := uv_mem (J := J) z.2.isLt (ht z)
    have hZ : (model D ε μ d J (uv z.2 (t z)) (fun _ => Op)).Ok :=
      model_ok hD hu fun e i j => ⟨measurable_const, _, fun _ => le_rfl⟩
    have h7 := h.sharp _ hu
    have g := density_gibbs hD h₂ hZ h7 (h.intw _ hu) h.meas false hK (hf z.1) (ho z.1)
    rw [rowop_field] at g
    let p : Fin 4 → Coord Bool (Pl d) E → ℂ := ![0, V84Z.row (f z.1) false, 0, V84Z.row (f z.1) false]
    have hp : Shape p := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have i2 := (con_law b ε P hor d J c R₀ _ _ _ hD h₂ N (h.intw _ hu) h7.1 h.meas p ![1,-(o z.1:ℂ),1,-(o z.1:ℂ)]).2
    have B1 (γ : HB d J) := B_read (b := b) (ε := ε) (P := P) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) hD h₂
      z.2.isLt (ht z) hu false rfl (f z.1) 1 p rfl γ
    have B3 (γ : HB d J) := B_read (b := b) (ε := ε) (P := P) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) hD h₂
      z.2.isLt (ht z) hu false rfl (f z.1) 3 p rfl γ
    have sqr (γ : HB d J) : ((HR.Rt Q f o z.1 z.2 (t z) γ ^ 2 : ℝ) : ℂ) =
        (((∑ x, f z.1 x * (FH.C86.core b ε P hor d J c R₀ N h₂ z.2 γ).1 x (t z) : ℝ) : ℂ) - o z.1) *
        (((∑ x, f z.1 x * (FH.C86.core b ε P hor d J c R₀ N h₂ z.2 γ).1 x (t z) : ℝ) : ℂ) - o z.1) := by
      change (((∑ x, f z.1 x * (FH.C86.core b ε P hor d J c R₀ N h₂ z.2 γ).1 x (t z) - o z.1)^2 : ℝ) : ℂ) = _
      push_cast; ring
    constructor
    · refine i2.congr (ae_of_all _ fun γ => ?_)
      have e := second_terms hp (dens d J (Readout.sample (uv z.2 (t z)) hu) γ) (V84Z.slope d J ρ γ)
        ((potN b ε P hor d J c R₀ (Readout.sample (uv z.2 (t z)) hu) ρ τ N).on Finset.univ γ ∅) rfl rfl
        (-(o z.1:ℂ)) (-(o z.1:ℂ))
      rw [B1, B3] at e
      refine e.trans ?_
      beta_reduce
      rw [sqr]; rfl
    · refine le_trans (le_of_eq ?_) g
      congr 2
      refine integral_congr_ae (ae_of_all _ fun γ => ?_)
      beta_reduce
      rw [sqr, ← B1 γ]
      have r1 : rd (p 1) (dens d J (Readout.sample (uv z.2 (t z)) hu) γ) =
        ∑ x, (f z.1 x : ℂ) * ((vl γ.1 (vP d x) (uv z.2 (t z) false)).n : ℝ) := rd_row _ _ _
      have b3 := (B1 γ).trans (B3 γ).symm
      have r3 : rd (p 3) (dens d J (Readout.sample (uv z.2 (t z)) hu) γ) =
        ∑ x, (f z.1 x : ℂ) * ((vl γ.1 (vP d x) (uv z.2 (t z) false)).n : ℝ) := rd_row _ _ _
      refine congrArg₂ (· + ·) (congrArg₂ (· * ·) ?_ ?_) rfl
      · rw [r1]
      · rw [b3, r3]
  refine {
    t := t
    ht := ht
    vv := fun z => vvB b ε P hor c R₀ ρ τ N (f z.1) z.2 (t z) (ht z)
    e := fun _ => dErr d K η
    residual := ?_
    meas := fun z => ?_
    int := fun z => ?_
    moment := fun z => ?_ }
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (J86S.Index (FH.C86Q.path b ε P hor d J c R₀ N q h₂)) : ℝ) = 2 * Nn d * J := by
      change (Fintype.card (Link d × Fin J) : ℝ) = _
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [V84.cardL]
    rw [this]
    have hn : 0 ≤ Nn d * (J:ℝ) := by unfold Nn; positivity
    calc 2 * Nn d * J * dErr d K η = 2 * dErr d K η * (Nn d * J) := by ring
      _ ≤ C * (Nn d * J) := mul_le_mul_of_nonneg_right hC hn
  · refine AEStronglyMeasurable.pow (AEStronglyMeasurable.sub ?_ aestronglyMeasurable_const) 2
    exact Finset.aestronglyMeasurable_fun_sum _ fun x _ => (hB z.2 (t z) x (ht z).1 (ht z).2).const_mul _
  · refine (key z).1.re.congr (ae_of_all _ fun γ => ?_)
    exact (Complex.add_re _ _).trans (congrArg (· + _) (Complex.ofReal_re _))
  · have k2 := (Complex.abs_re_le_norm _).trans (key z).2
    rw [Complex.sub_re, ← reCLM_int (key z).1] at k2
    simp only [Complex.add_re, Complex.ofReal_re] at k2
    exact (abs_le.mp k2).2

/-! ## the field -/

/-- INPUT. What is left at one field after `Request`: statements about the
effective law alone.
* `adm`: (H20), the second density block is a packet of kernels;
* `third`: for arbitrarily fine bins the binned third derivative dominates,
  up to γ, the bare square A (with R^mid at the events) plus corrections
  given by valid kernels;
* `int4`, `fourth`: integrability of the eleven joining terms, and their
  representation by `J86D.Join.Parts`. -/
structure Match (hs : (Link d × Fin J → ℝ)) (ht : ∀ z, 0 ≤ hs z ∧ hs z ≤ 1)
    {α ι : Type} [Countable α] (B : J86.Book d J α) (U : J86.E.Shifts J)
    (ev : J86S.Events (FH.C86Q.path b ε P hor d J c R₀ N q h₂) ι) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    (l a : Link d → E) (cs : J86D.Join.Costs) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop where
  adm : ∀ z : Link d × Fin J, ∀ᵐ γ ∂law b ε P hor d J c R₀ N,
    J86.E.Packet (J86.E.Sample B f cs.density U z.2 z.2 z.1 z.1) 1 (vvB b ε P hor c R₀ ρ τ N (f z.1) z.2 (hs z) (ht z) γ)
  third : ∀ γ : ℝ, 0 < γ → ∃ᶠ m : ℕ in atTop,
    ∃ (Y : J86S.Third (FH.C86Q.path b ε P hor d J c R₀ N q h₂) α) (R : J86S.Rates (FH.C86Q.path b ε P hor d J c R₀ N q h₂) α),
      Y.Valid (.series inferInstance) B B f cs.density cs.current U ∧ R.Valid B f o cs.linked ∧
      ev.A f o + R.one B (.series inferInstance) + R.two B (.series inferInstance) f +
        Y.mean (.series inferInstance) + R.four B (.series inferInstance) f ≤
        (disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m).re + γ
  int4 : ∀ m s s' e e' k k' n, Integrable (I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k k' n) (law b ε P hor d J c R₀ N)
  fourth : ∀ γ : ℝ, 0 < γ → ∃ᶠ m : ℕ in atTop, ∃ X : Fin 11 → ℝ,
    J86D.Join.Parts (FH.C86Q.path b ε P hor d J c R₀ N q h₂) B U ev f o cs X ∧
      ∑ n, T4 b ε P hor (J := J) c R₀ ρ τ N f o a m n ≤ ∑ n, X n + γ

/-- **`Q84.Field` on the path.** CONDITIONAL on `Request` (open, group A of H.13 (modules W13_*, W13L_*)) and
`Match` (open), and on measurability hB of B at fixed times. -/
theorem field_of (hD : D.Good) (h : Request b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    (hB : ∀ (k : Fin J) s x, 0 ≤ s → s ≤ 1 → AEStronglyMeasurable
      (fun γ => (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s) (law b ε P hor d J c R₀ N))
    {z : E → ℂ} (hρ : ∀ s x e, starRingEnd ℂ (ρ s x e) = z e * ρ s x e)
    (hτ : ∀ s v e, starRingEnd ℂ (τ s v e) = z e * τ s v e)
    {l a : Link d → E} (hl : ∀ e, Op (l e) = FH.HR.D84G.rate D e) (ha : ∀ e, Op (a e) = Je D.bF e)
    (hz : ∀ e, z (a e) = -1)
    {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {K : ℝ} (hK : 1 ≤ K) (hf : ∀ e x, |f e x| ≤ K) (ho : ∀ e, |o e| ≤ K)
    {hs : Link d × Fin J → ℝ} {ht : ∀ z, 0 ≤ hs z ∧ hs z ≤ 1} {α ι : Type} [Countable α]
    {B : J86.Book d J α} {U : J86.E.Shifts J} {ev : J86S.Events (FH.C86Q.path b ε P hor d J c R₀ N q h₂) ι}
    {cs : J86D.Join.Costs} (hM : Match (J := J) (P := P) (c := c) (R₀ := R₀) (N := N) q h₂ hs ht B U ev f o l a cs ρ τ)
    (r₀ : ℝ) (e1 : 2 * dErr d K η ≤ cs.sample)
    (e3 : 2 * Nn d * (K^2 * η) < Nn d * (D.τ*J)) (e4 : (2 * Nn d)^2 * (K^2 * η) < Nn d * (D.τ*J)) :
    FH.Q84.Field D ⟨r₀, ε, d, D.τ*J, μ⟩ (FH.C86Q.path b ε P hor d J c R₀ N q h₂) B U ev f o cs
      (pf (D.τ*J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N) := by
  refine ⟨⟨densityMoment q h₂ hD h hB f o hK hf ho r₀ e1 hs ht, fun z => hM.adm z⟩, ?_, ?_⟩
  · set g := (Nn d * (D.τ*J) - 2 * Nn d * (K^2 * η)) / 2 with hg
    have g0 : 0 < g := by rw [hg]; linarith
    obtain ⟨m, ⟨Y, R, hY, hR, hm⟩, hc⟩ := ((hM.third g g0).and_eventually (close3 hD h hK hf ho hl g0 r₀)).exists
    refine ⟨Y, R, hY, hR, ?_⟩
    have := (abs_le.mp hc).2
    linarith
  · set g := (Nn d * (D.τ*J) - (2 * Nn d)^2 * (K^2 * η)) / 2 with hg
    have g0 : 0 < g := by rw [hg]; linarith
    obtain ⟨m, ⟨X, hX, hm⟩, hc⟩ := ((hM.fourth g g0).and_eventually (close4 hD h hK hf ho ha g0)).exists
    obtain ⟨s0, s1⟩ := split4 hD h₂ h hρ hτ f o hz m (hM.int4 m)
    refine ⟨S4 b ε P hor c R₀ ρ τ N f o a m, X, ae_of_all _ s0, hX, ?_⟩
    have := (abs_le.mp hc).1
    rw [s1] at this
    change _ - ((∫ γ, _ ∂law b ε P hor d J c R₀ N) + _) ≤ Nn d * (D.τ*J)
    linarith
end FH.V84S
#print axioms FH.V84S.B_read
#print axioms FH.V84S.densityMoment
#print axioms FH.V84S.field_of
