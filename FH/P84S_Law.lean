/-
The probability law of a primitive label is carried to that of the
moved label. All clocks are first given their translation-invariant
measure, so the inversion of time preserves it exactly.
-/
import FH.P84S_Interior
import FH.CT_Labels
open FH.HI FH.HR FH.P FH.PA FH.PB FH.AR FH.R6 FH.CT FH.CY.GT MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84S
namespace Motion
variable (m : Motion) {n : ℕ} [NeZero n] {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
    {ω : (Ysy b ε hor n).Ω} {Z : Finset (Sl n × Fin n)}
local notation "𝐘" => Ysy b ε hor n

def raw (b : SBas D) (ε : ℝ) (hor : Bool) (n : ℕ) [NeZero n] : Measure (Ysy b ε hor n).Ω :=
  Measure.sum fun c => (volume : Measure (Fin c.1 → ℝ)).map
    (Sigma.mk (β:=fun c : (Ysy b ε hor n).Disc => Fin c.1 → ℝ) c)

theorem raw_apply {s : Set (Ysy b ε hor n).Ω} (hs : MeasurableSet s) :
    raw b ε hor n s = ∑' c : (𝐘).Disc,
      volume (Sigma.mk (β:=fun c : (Ysy b ε hor n).Disc => Fin c.1 → ℝ) c ⁻¹' s) := by
  unfold raw
  rw [Measure.sum_apply _ hs]
  exact tsum_congr fun c => Measure.map_apply (PC.mk_me _ c) hs

def spins (b : SBas D) (ε : ℝ) (hor : Bool) (n : ℕ) [NeZero n] :
    (Ysy b ε hor n).Disc ≃ (Ysy b ε hor n).Disc := ⟨m.spin,m.spin,m.spin_twice,m.spin_twice⟩

theorem raw_moved : MeasurePreserving (m.config (b:=b) (ε:=ε) (hor:=hor) (n:=n))
    (raw b ε hor n) (raw b ε hor n) := by
  refine ⟨m.config_meas,?_⟩
  ext s hs
  rw [Measure.map_apply m.config_meas hs,raw_apply hs,raw_apply (m.config_meas hs)]
  refine Eq.trans (tsum_congr fun c => ?_) ((m.spins b ε hor n).tsum_eq fun c =>
    volume (Sigma.mk (β:=fun c : (Ysy b ε hor n).Disc => Fin c.1 → ℝ) c ⁻¹' s))
  exact (m.clock_volume c.1).measure_preimage (PC.mk_me _ (m.spin c) hs).nullMeasurableSet

variable (b ε hor) in
def clean (Z : Finset (Sl n × Fin n)) : Set (Ysy b ε hor n).Ω :=
  Gate.area b ε hor n n Z ∩ {ω | NoTicks ω}

theorem clean_meas : MeasurableSet (clean b ε hor Z) :=
  Gate.area_m.inter (noTicks_meas _)

theorem raw_ticks : ∀ᵐ ω ∂(raw b ε hor n), NoTicks ω := by
  have h := (noTicks_meas (Ysy b ε hor n)).compl
  rw [ae_iff]
  change raw b ε hor n {ω | NoTicks ω}ᶜ = 0
  rw [raw_apply h]
  refine ENNReal.tsum_eq_zero.mpr fun c => ?_
  have e : (Sigma.mk (β:=fun c : (Ysy b ε hor n).Disc => Fin c.1 → ℝ) c ⁻¹' {ω | NoTicks ω}ᶜ) ⊆
      ⋃ i : Fin c.1, ⋃ k : ℕ, Function.eval i ⁻¹' {(k:ℝ)} := by
    intro u hu
    simp only [Set.mem_preimage,Set.mem_compl_iff,Set.mem_setOf_eq,NoTicks] at hu
    push_neg at hu
    obtain ⟨i,k,hk⟩ := hu
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨k,hk⟩⟩
  refine measure_mono_null e (measure_iUnion_null fun i => measure_iUnion_null fun k => ?_)
  exact (Measure.quasiMeasurePreserving_eval (μ:=fun _ : Fin c.1 => (volume : Measure ℝ)) i).preimage_null
    (measure_singleton _)

theorem ref_raw : (𝐘).ref n = (raw b ε hor n).restrict {ω | ω.2 ∈ Simp ω.1.1 n} := by
  have h : MeasurableSet {ω : (Ysy b ε hor n).Ω | ω.2 ∈ Simp ω.1.1 n} :=
    MeasurableSpace.measurableSet_iInf.2 fun c => simp_meas c.1 n
  ext s hs
  rw [PC.ref_ap _ _ _ hs,Measure.restrict_apply hs,raw_apply (hs.inter h)]
  refine tsum_congr fun c => ?_
  rw [Measure.restrict_apply (PC.mk_me _ c hs)]
  rfl

theorem refZ_raw : PC.refZ b ε hor n n Z = (raw b ε hor n).restrict (clean b ε hor Z) := by
  have h : MeasurableSet {ω : (Ysy b ε hor n).Ω | ω.2 ∈ Simp ω.1.1 n} :=
    MeasurableSpace.measurableSet_iInf.2 fun c => simp_meas c.1 n
  rw [Gate.area_ref,ref_raw,Measure.restrict_restrict Gate.area_m]
  apply Measure.restrict_congr_set
  filter_upwards [raw_ticks (b:=b) (ε:=ε) (hor:=hor) (n:=n)] with ω hw
  exact propext ⟨fun a => ⟨a.1,hw⟩,fun a => ⟨a.1,a.1.2⟩⟩

def Fits (Z : Finset (Sl n × Fin n)) : Prop := ∀ z ∈ Z, ((z,none) : RC n n) ∈ m.frame n

variable {m}
theorem Fits.moved (h : m.Fits Z) : m.Fits (Z.image m.mb) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  change ((m.base (d:=n) (J:=n) w,none) : RC n n) ∈ _
  rw [← m.rc_none,← m.frame_image]
  exact Finset.mem_image_of_mem _ (h _ hw)

theorem image_back (Z : Finset (Sl n × Fin n)) : (Z.image m.mb).image m.mb = Z := by
  rw [Finset.image_image,show m.mb ∘ m.mb = (id : Sl n × Fin n → _) from funext mb_mb,
    Finset.image_id]

variable (hn : 16 ≤ n) (hD : D.Good) (hz : m.Fits Z)
include hn hD hz

theorem inner_of (h : ω ∈ clean b ε hor Z) : m.Inner ω :=
  ⟨hn,hD,h.1.1.1,h.1.2,h.2,fun z k => hz z (h.1.1.2 ▸ k)⟩

theorem clean_step (h : ω ∈ clean b ε hor Z) : m.config ω ∈ clean b ε hor (Z.image m.mb) := by
  have i := inner_of hn hD hz h
  exact ⟨⟨⟨i.moved.v,by rw [i.foot_image,h.1.1.2]⟩,i.simplex⟩,i.ticks⟩

theorem clean_iff : m.config ω ∈ clean b ε hor (Z.image m.mb) ↔ ω ∈ clean b ε hor Z := by
  refine ⟨fun h => ?_,clean_step hn hD hz⟩
  have k := clean_step hn hD hz.moved h
  rwa [config_twice,image_back] at k

theorem map_ref : (PC.refZ b ε hor n n Z).map m.config = PC.refZ b ε hor n n (Z.image m.mb) := by
  rw [refZ_raw,refZ_raw]
  have e : (m.config (b:=b) (ε:=ε) (hor:=hor) (n:=n)) ⁻¹' clean b ε hor (Z.image m.mb) =
      clean b ε hor Z := Set.ext fun ω => clean_iff hn hD hz
  rw [← e]
  exact ((raw_moved m).restrict_preimage clean_meas).map_eq

omit hn hD hz in
theorem clean_ae : ∀ᵐ ω ∂(PC.refZ b ε hor n n Z), ω ∈ clean b ε hor Z := by
  rw [refZ_raw]; exact ae_restrict_mem clean_meas

theorem map_nu (μ : ℝ) : (nu (𝐘) μ 1 n Z).map m.config = nu (𝐘) μ 1 n (Z.image m.mb) := by
  refine map_density m.config_meas ((jet_meas μ (by positivity)).ennreal_ofReal)
    (map_ref hn hD hz) ?_
  filter_upwards [clean_ae] with ω hw
  exact congrArg ENNReal.ofReal ((inner_of hn hD hz hw).jets μ)

theorem gamma (P : Params) (κ : ℝ) :
    GZ b ε P hor n n κ (Z.image m.mb) = GZ b ε P hor n n κ Z := by
  unfold GZ GamZ
  rw [← map_nu (b:=b) (ε:=ε) (hor:=hor) hn hD hz,
    lintegral_map (tilt_meas zero_le_one).ennreal_ofReal m.config_meas]
  apply lintegral_congr_ae
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [clean_ae] with ω hw
  exact congrArg ENNReal.ofReal ((inner_of hn hD hz hw).tilts _ _ _)

theorem map_law (P : Params) (κ : ℝ) :
    (Gate.law b ε P hor n n κ Z).map m.config = Gate.law b ε P hor n n κ (Z.image m.mb) := by
  unfold Gate.law
  rw [PC.piZ_eq,PC.piZ_eq]
  refine map_density m.config_meas (PC.rho_meas ..) (map_ref hn hD hz) ?_
  filter_upwards [clean_ae] with ω hw
  have h := inner_of hn hD hz hw
  rw [PC.rhoZ,PC.rhoZ,h.jets,h.tilts,gamma hn hD hz]

omit hn hD hz in
theorem coin_turn (r : Bool) : CN.TrC Gate.coin Gate.coin (fun χ χ' => χ' = xor r χ) := by
  have mc : ∀ f : Bool → Bool, Measurable f := fun f => measurable_from_top
  have me : CN.ME (fun χ : Bool => xor r χ) := by
    refine ⟨mc _,Set.to_countable _ |>.measurableSet,fun χ => xor r χ,mc _,fun c => ?_⟩
    cases r <;> cases c <;> rfl
  refine ⟨Bool,inferInstance,Gate.coin,PC.half_prob,id,fun χ => xor r χ,CN.ME.id,me,
    Measure.map_id,?_,Filter.Eventually.of_forall fun _ => rfl⟩
  unfold Gate.coin
  rw [Measure.map_smul]
  congr 1
  let e : Bool ≃ᵐ Bool := ⟨⟨fun χ => xor r χ,fun χ => xor r χ,
    fun c => by cases r <;> cases c <;> rfl,fun c => by cases r <;> cases c <;> rfl⟩,mc _,mc _⟩
  ext s hs
  rw [Measure.map_apply (mc _) hs,show (fun χ => xor r χ) ⁻¹' s = (fun χ => xor r χ) '' s from
    (congrFun (Set.image_eq_preimage_of_inverse e.left_inv e.right_inv) s).symm]
  exact Measure.count_injective_image e.injective s

/-- The linked auxiliary variables. The bit is flipped by time reversal. -/
def Link (m : Motion) (Z : Finset (Sl n × Fin n))
    (θ θ' : (Ysy b ε hor n).Ω × Bool) : Prop :=
  (θ.1 ∈ clean b ε hor Z ∧ θ'.1 = m.config θ.1) ∧ θ'.2 = xor m.t.rev θ.2

theorem law_link (P : Params) (κ : ℝ)
    (h₀ : GZ b ε P hor n n κ Z ≠ 0) (h₁ : GZ b ε P hor n n κ Z ≠ ⊤) :
    CN.TrC ((Gate.law b ε P hor n n κ Z).prod Gate.coin)
      ((Gate.law b ε P hor n n κ (Z.image m.mb)).prod Gate.coin) (m.Link Z) := by
  haveI : IsProbabilityMeasure (Gate.law b ε P hor n n κ Z) := ⟨piZ_prob h₀ h₁⟩
  have a : ∀ᵐ x ∂(Gate.law b ε P hor n n κ Z), x ∈ clean b ε hor Z := by
    unfold Gate.law
    rw [PC.piZ_eq]
    exact (withDensity_absolutelyContinuous _ _).ae_le (clean_ae)
  have im : m.config '' clean b ε hor Z = clean b ε hor (Z.image m.mb) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact clean_step hn hD hz hy
    · intro hx
      exact ⟨m.config x,(clean_iff hn hD hz).mp (by rwa [config_twice]),config_twice _ _⟩
  have t := bridge (r:=fun x y => x ∈ clean b ε hor Z ∧ y = m.config x)
    clean_meas a m.config_meas m.config_meas (by rw [im]; exact clean_meas)
    (fun x _ => m.config_twice x) (map_law hn hD hz P κ) (a.mono fun x hx => ⟨hx,rfl⟩)
  exact t.prod (coin_turn m.t.rev)
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.gamma
#print axioms FH.P84S.Motion.law_link
