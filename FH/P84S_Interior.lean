/-
Configurations with footprint in the common window. A motion maps the
footprint and all time integrals. Integer event times are excluded, since
half-open cells and reversal disagree there; this set is null.
-/
import FH.P84S_Vertex
open FH.HI FH.HR FH.P FH.PA FH.PB FH.AR FH.R6 FH.CT FH.CY.GT MeasureTheory
noncomputable section
namespace FH.P84S
namespace Motion
variable {m : Motion} {n : ℕ} [NeZero n] {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
    {ω : (Ysy b ε hor n).Ω}
local notation "𝐘" => Ysy b ε hor n

def mb (m : Motion) (z : Sl n × Fin n) : Sl n × Fin n := m.base (d:=n) (J:=n) z
@[simp] theorem mb_mb (z : Sl n × Fin n) : m.mb (m.mb z) = z := m.base_base z
theorem mb_inj : Function.Injective (m.mb (n:=n)) := Function.Involutive.injective mb_mb

structure Inner (m : Motion) (ω : (Ysy b ε hor n).Ω) : Prop where
  hn : 16 ≤ n
  hd : D.Good
  v : Valid true ω
  s : ω.2 ∈ Simp ω.1.1 n
  q : NoTicks ω
  f : ∀ z ∈ foot 1 n ω, ((z,none) : RC n n) ∈ m.frame n

theorem frac {u : ℝ} (h0 : 0 < u) (h : ∀ k : ℕ, u ≠ k) : Int.fract u ≠ 0 := by
  intro e
  have hu := sub_eq_zero.mp (show u - (⌊u⌋:ℝ) = 0 from e)
  have p : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr h0.le
  apply h ⌊u⌋.toNat
  have : ((⌊u⌋.toNat : ℤ) : ℝ) = (⌊u⌋ : ℝ) := by rw [Int.toNat_of_nonneg p]
  rw [hu]; push_cast at this ⊢; simpa using this.symm

theorem base_at (x : Sl n) {u : ℝ} (h : Int.fract u ≠ 0) :
    m.mb (x,tj n ⌊u⌋) = (m.mv x,tj n ⌊m.t.real u⌋) := by
  have e := m.rc_cellR (J:=n) x u
  unfold cellR at e
  rw [if_neg h,if_neg (show Int.fract (m.t.real u) ≠ 0 from fun k => h ((m.t.int_iff u).mp k)),
    rc_none] at e
  exact congrArg Prod.fst e

theorem clock_in (hn : 16 ≤ n) {x : Sl n} {u : ℝ} (h0 : 0 < u) (h1 : u < n)
    (h : Int.fract u ≠ 0) (k : (((x,tj n ⌊u⌋),none) : RC n n) ∈ m.frame n) :
    0 < m.t.real u ∧ m.t.real u < n := by
  refine m.clock hn (x:=x) h0 h1 ?_
  unfold cellR
  rwa [if_neg h]

namespace Inner
variable (h : m.Inner ω)
include h

theorem initial (x : Sl n) : ω.1.2.2 x = none := by
  have e : Nt ω.2 0 = 0 := Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.2 fun i _ => (h.s.1 i).1.not_ge)
  by_contra ne
  have g : stt ω 0 x ≠ none := by rwa [stt,e,stk]
  have hp := h.f _ (foot_of b ε hor (J:=n) (le_refl 0) (Nat.cast_pos.mpr (NeZero.pos n)) g)
  have k := (m.mem_frame.mp hp).2.1.2.2.1
  have z : ((tj n ⌊(0:ℝ)⌋).val : ℝ) = 0 := by rw [Int.floor_zero]; norm_num [PA.tj]
  have hn : (16:ℝ) ≤ n := by exact_mod_cast h.hn
  simp only [pos,z] at k
  have z2 : (if (none : Option (Fin 3)) = some 2 then (1:ℝ)/2 else 0) = 0 := if_neg (by simp)
  rw [z2] at k
  linarith

theorem alive {u : ℝ} {x : Sl n} (hu : stt ω u x ≠ none) :
    0 < u ∧ u < n ∧ (x,tj n ⌊u⌋) ∈ foot 1 n ω := by
  have p : 0 < u := by
    by_contra! h0
    have e : Nt ω.2 u = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.2 fun i _ =>
      (h0.trans_lt (h.s.1 i).1).not_ge)
    exact hu (by rw [stt,e,stk]; exact h.initial _)
  have q : u < n := by
    by_contra! hJ
    have e : Nt ω.2 u = ω.1.1 := by
      unfold Nt
      rw [Finset.filter_true_of_mem (fun i _ => ((h.s.1 i).2.trans_le hJ).le),
        Finset.card_univ,Fintype.card_fin]
    have g := h.v.seam
    rw [if_pos rfl] at g
    exact hu (by rw [stt,e,g]; exact h.initial _)
  exact ⟨p,q,foot_of b ε hor p.le q hu⟩

theorem at_foot (i : Fin ω.1.1) {x : Sl n} (hx : x ∈ (𝐘).X (ω.1.2.1 i).1) :
    (x,tj n ⌊ω.2 i⌋) ∈ foot 1 n ω :=
  Gate.footprint.2 (.inl ⟨i,hx,Gate.cut_slab (h.s.1 i).1.le (h.s.1 i).2⟩)

theorem open_time (i : Fin ω.1.1) : Int.fract (ω.2 i) ≠ 0 := frac (h.s.1 i).1 (h.q i)

theorem time (i : Fin ω.1.1) : 0 < m.t.real (ω.2 i) ∧ m.t.real (ω.2 i) < n := by
  obtain ⟨x,hx⟩ := Gate.nonempty D (ω.1.2.1 i).1
  exact clock_in h.hn (h.s.1 i).1 (h.s.1 i).2 (h.open_time i) (h.f _ (h.at_foot i hx))

theorem simplex : (m.config ω).2 ∈ Simp (m.config ω).1.1 n :=
  ⟨fun k => h.time (m.turnFin _ k),turnClock_mono h.s.2⟩

theorem ticks : NoTicks (m.config ω) := by
  intro k j e
  apply h.open_time (m.turnFin _ k)
  apply (m.t.int_iff _).mp
  have e' : m.t.real (ω.2 (m.turnFin _ k)) = j := e
  rw [e']
  exact Int.fract_natCast j

theorem lands : foot 1 n (m.config ω) ⊆ (foot 1 n ω).image m.mb := by
  classical
  rintro ⟨y,j⟩ hj
  obtain ⟨x,rfl⟩ : ∃ x, m.mv x = y := ⟨m.mv y,m.mv_mv y⟩
  rcases (Finset.mem_filter.1 hj).2 with ⟨k,hk,hs⟩|hs
  · have hk' := (support' (m:=m) (ω.1.2.1 (m.turnFin _ k)) x).mp hk
    refine Finset.mem_image.mpr ⟨_,h.at_foot _ hk',?_⟩
    rw [base_at x (h.open_time _)]
    exact Prod.ext rfl (Gate.cut_back hs)
  · let E : Set ℝ := Set.range (fun i => (m.config ω).2 i) ∪ Set.range (fun z : ℤ => (z:ℝ))
    have hE : volume E = 0 :=
      ((Set.finite_range _).countable.union (Set.countable_range _)).measure_zero _
    have hp : 0 < volume (Fset 1 (m.config ω) (m.mv x) j \ E) := by
      rwa [measure_diff_null hE]
    obtain ⟨u,⟨hu,hx⟩,ne⟩ := nonempty_of_measure_ne_zero hp.ne'
    have hu1 : ∀ i, (m.config ω).2 i ≠ u := fun i e => ne (.inl ⟨i,e⟩)
    have hu2 : Int.fract u ≠ 0 := fun e => ne (.inr ⟨⌊u⌋,(sub_eq_zero.mp e).symm⟩)
    have q := state (m:=m) (valid h.v) hu1 (m.mv x)
    rw [config_twice,mv_mv] at q
    have a := h.alive (u:=m.t.real u) (x:=x) (by rw [q]; exact hx)
    refine Finset.mem_image.mpr ⟨_,a.2.2,?_⟩
    rw [base_at x (fun k => hu2 ((m.t.int_iff u).mp k)),Sign.real_real]
    exact Prod.ext rfl (Gate.cut_back hu)

theorem moved : m.Inner (m.config ω) := by
  refine ⟨h.hn,h.hd,valid h.v,h.simplex,h.ticks,fun z hz => ?_⟩
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (h.lands hz)
  change ((m.base (d:=n) (J:=n) w,none) : RC n n) ∈ _
  rw [← m.rc_none,← m.frame_image]
  exact Finset.mem_image_of_mem _ (h.f _ hw)

theorem foot_image : foot 1 n (m.config ω) = (foot 1 n ω).image m.mb := by
  refine Finset.Subset.antisymm h.lands ?_
  have u := h.moved.lands
  rw [config_twice] at u
  refine Finset.image_subset_iff.2 fun x hx => ?_
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 (u hx)
  rwa [mb_mb]

theorem line (f : Option b.Λ → ℝ) (h0 : f none = 0) :
    (∫ t in (0:ℝ)..n, ∑ x, f (stt ω t x)) = ∫ t, ∑ x, f (stt ω t x) := by
  rw [intervalIntegral.integral_of_le (by positivity)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  refine Finset.sum_eq_zero fun x _ => ?_
  have e : stt ω t x = none := by
    by_contra hn
    have g := h.alive hn
    exact ht ⟨g.1,g.2.1.le⟩
  rwa [e]

theorem integral (f : Option b.Λ → ℝ) (h0 : f none = 0) :
    (∫ t in (0:ℝ)..n, ∑ x, f (stt (m.config ω) t x)) =
      ∫ t in (0:ℝ)..n, ∑ x, f (stt ω t x) := by
  rw [h.line f h0,h.moved.line f h0]
  have em : MeasurableEmbedding m.t.real :=
    (MeasurableEquiv.mk ⟨m.t.real,m.t.real,m.t.real_real,m.t.real_real⟩
      m.t.preserving.measurable m.t.preserving.measurable).measurableEmbedding
  rw [← m.t.preserving.integral_comp em]
  have fin : ∀ᵐ t : ℝ, t ∉ Set.range ω.2 :=
    measure_eq_zero_iff_ae_notMem.mp ((Set.finite_range _).measure_zero _)
  refine integral_congr_ae ?_
  filter_upwards [fin] with t ht
  let e : Sl n ≃ Sl n := ⟨m.mv,m.mv,m.mv_mv,m.mv_mv⟩
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun x _ => congrArg f
    (state h.v (fun i q => ht ⟨i,q⟩) x)

theorem failing : Tfail (n*1) (m.config ω) = Tfail (n*1) ω := by
  classical
  simp only [Tfail,mul_one,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact h.integral (fun c => if c ≠ none then 1 else 0) (if_neg (not_not.mpr rfl))

theorem decays (μ : ℝ) : decay μ (n*1) (m.config ω) = decay μ (n*1) ω := by
  simp only [decay,mul_one]
  exact congrArg (fun r : ℝ => Real.exp (-r))
    (h.integral (fun c => c.elim 0 (fun l => (𝐘).en l - μ * (𝐘).q l)) rfl)

theorem jets (μ : ℝ) : jet μ (n*1) (m.config ω) = jet μ (n*1) ω := by
  unfold jet
  rw [h.decays]
  exact congrArg (· * _) (prices_turn h.hd)

theorem weight (P : Params) : swF b ε P hor n n 0 (m.config ω) = swF b ε P hor n n 0 ω := by
  have i := h.integral (fun c => c.elim 0 fun l => (𝐘).en l + 6 * ysF - P.τ * P.μ * b.q l) rfl
  have j := h.integral (fun c => c.elim 0 fun l => b.q l) rfl
  unfold swF qin
  refine congrArg₂ (· * ·) (product_turn h.hd h.v) (congrArg Complex.exp ?_)
  refine congrArg₂ (· + ·) (congrArg (fun r : ℝ => -(r:ℂ)) ?_)
    (congrArg (fun r : ℝ => (0:C.Fld) 2 * (r:ℂ)) ?_)
  · exact i
  · exact j

theorem tilts {Z : Finset (Sl n × Fin n)} (κ Cs gt : ℝ) :
    AR.tilt κ Cs 1 gt n (Z.image m.mb) (m.config ω) =
      AR.tilt κ Cs 1 gt n Z ω := by
  unfold AR.tilt AR.kZ
  rw [h.failing,degree_turn,Finset.card_image_of_injective _ mb_inj]
end Inner
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.Inner.foot_image
#print axioms FH.P84S.Motion.Inner.jets
#print axioms FH.P84S.Motion.Inner.weight
#print axioms FH.P84S.Motion.Inner.tilts
