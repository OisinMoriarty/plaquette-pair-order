/-
FH.CN_KP2: copy of FH.R6_KP2 for the corrected condition `LCrS` (FH.CN_Sep: marks separated from the flags) and the class `StartS`; only the statement of (C12) and the invariant `LokS` differ. No axioms, no `sorry`.
-/
import FH.R5_KP1
import FH.CN_Lab
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6.CN
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical
/-! ## numbers -/
section num
variable {c : Cst} (hc : c.Ok) {R₀ : ℝ} (h1 : 1 ≤ R₀)
include hc h1
theorem log2 (i k : ℕ) : Real.log (2 * c.Rj R₀ (i + k)) = Real.log (2 * c.Rj R₀ i) + k * Real.log c.ϱ := by
  have h4 := rh4 hc h1
  have : 2 * c.Rj R₀ (i + k) = 2 * c.Rj R₀ i * c.ϱ ^ k := by unfold Cst.Rj; rw [pow_add]; ring
  rw [this, Real.log_mul (by have := Rj0 hc h1 i; positivity) (by positivity), Real.log_pow]
theorem lam_tail (i : ℕ) : HasSum (fun k : ℕ => c.CP * Real.log (2 * c.Rj R₀ (i + k)) / 2 ^ (i + k)) (c.CP * (2 * Real.log (2 * c.Rj R₀ i) + 2 * Real.log c.ϱ) / 2 ^ i) := by
  have g0 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := hasSum_geometric_two
  have g1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2) ^ n) 2 := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    norm_num at this ⊢; exact this
  have g2 := ((g0.mul_left (c.CP * Real.log (2 * c.Rj R₀ i) / 2 ^ i)).add (g1.mul_left (c.CP * Real.log c.ϱ / 2 ^ i)))
  convert g2 using 1
  · funext k; rw [log2 hc h1, pow_add, one_div, inv_pow]; field_simp
  · ring
theorem lam_eq (i : ℕ) : c.lam R₀ i = 1 + R₀ ^ c.ν + c.CP * (2 * Real.log (2 * c.Rj R₀ i) + 2 * Real.log c.ϱ) / 2 ^ i := by unfold Cst.lam; rw [(lam_tail hc h1 i).tsum_eq]
theorem lam_succ (i : ℕ) : c.lam R₀ (i + 1) = c.lam R₀ i - c.CP * Real.log (2 * c.Rj R₀ i) / 2 ^ i := by
  rw [lam_eq hc h1, lam_eq hc h1, log2 hc h1 i 1, pow_succ]; push_cast; field_simp; ring
/-- `λ' W ≤ (c₀/2) R^{3/2}` -/
theorem lam_up (h5 : 2 * (2 + c.CP * (3 + 2 * c.ϱ)) ≤ c.c₀ * R₀) (i : ℕ) : c.lam R₀ (i + 1) * 2 ^ i ≤ c.c₀ / 2 * c.Rj R₀ i ^ (3 / 2 : ℝ) := by
  have r4 := rh4 hc h1
  have R1 := Rj1 hc h1 i
  have R0 := Rj0 hc h1 i
  have cp := hc.P
  have c0 := hc.c0.1
  set R := c.Rj R₀ i with hR
  have sq : R ^ (3 / 2 : ℝ) = R * Real.sqrt R := by rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' R0.le (by norm_num)]; norm_num
  have s1 : 1 ≤ Real.sqrt R := by rw [Real.one_le_sqrt]; exact R1
  have nu : c.ν ≤ 1 / 2 := by
    by_contra h; push_neg at h
    have h2 : (4:ℝ) ^ (1 / 2 : ℝ) ≤ c.ϱ ^ c.ν := (Real.rpow_le_rpow_of_exponent_le (by norm_num) h.le).trans (Real.rpow_le_rpow (by norm_num) r4 (by linarith))
    have h3 : (4:ℝ) ^ (1 / 2 : ℝ) = 2 := by rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith [hc.n.2.1]
  have a1 : (1 + R₀ ^ c.ν) * 2 ^ i ≤ 2 * Real.sqrt R := by
    have b1 : R₀ ^ c.ν ≤ Real.sqrt R₀ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1 nu
    have b2 : (2:ℝ) ^ i ≤ Real.sqrt (c.ϱ ^ i) := by
      rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by linarith) i
    have b3 : Real.sqrt R = Real.sqrt R₀ * Real.sqrt (c.ϱ ^ i) := by rw [hR]; exact Real.sqrt_mul (by linarith) _
    have b4 : 1 ≤ Real.sqrt R₀ := by rw [Real.one_le_sqrt]; exact h1
    rw [b3, ← mul_assoc]
    exact mul_le_mul (by linarith) b2 (by positivity) (by positivity)
  have a2 : Real.log (2 * R) ≤ 3 * Real.sqrt R := by
    have : Real.log (2 * R) = Real.log 2 + 2 * Real.log (Real.sqrt R) := by
      rw [Real.log_mul (by norm_num) R0.ne', Real.log_sqrt R0.le]; ring
    have b1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    have b2 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt R by linarith)
    linarith
  have a3 : Real.log c.ϱ ≤ c.ϱ := by linarith [Real.log_le_sub_one_of_pos (show 0 < c.ϱ by linarith)]
  have a4 : 2 * Real.log c.ϱ ≤ 2 * c.ϱ * Real.sqrt R := by nlinarith
  have e : c.lam R₀ (i + 1) * 2 ^ i = (1 + R₀ ^ c.ν) * 2 ^ i + c.CP * (Real.log (2 * R) + 2 * Real.log c.ϱ) := by
    rw [lam_succ hc h1, lam_eq hc h1]; field_simp; ring
  rw [e, sq]
  have R3 : R₀ ≤ R := Rj_ge0 hc h1 i
  calc _ ≤ 2 * Real.sqrt R + c.CP * (3 * Real.sqrt R + 2 * c.ϱ * Real.sqrt R) := by gcongr
    _ = (2 + c.CP * (3 + 2 * c.ϱ)) * Real.sqrt R := by ring
    _ ≤ (c.c₀ / 2 * R) * Real.sqrt R := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have : c.c₀ * R₀ ≤ c.c₀ * R := by gcongr
        linarith
    _ = _ := by ring
/-- the sup in (C19) -/
def E19 (c : Cst) (R₀ : ℝ) (j : ℕ) : ℝ := (1 + (1 + 6 * c.Rj R₀ j ^ 6) * (c.Cv * (65 * c.Rj R₀ j) ^ 3)) * (1 / (2 * c.Rj R₀ j) ^ 100)
theorem half (i : ℕ) : Real.exp (-(c.CP * Real.log (2 * c.Rj R₀ i) / 2)) ≤ 1 / (2 * c.Rj R₀ i) ^ 100 := by
  have r := Rj1 hc h1 i
  have l0 := Real.log_nonneg (show 1 ≤ 2 * c.Rj R₀ i by linarith)
  have cp := hc.P
  calc _ ≤ Real.exp (-(100 * Real.log (2 * c.Rj R₀ i))) := Real.exp_le_exp.2 (by nlinarith)
    _ = _ := by rw [Real.exp_neg, show (100:ℝ) = ((100:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
theorem E19_le (h4 : 48 * c.Cv ≤ R₀) (i : ℕ) : 65536 * c.Cv * c.Rj R₀ i ^ 3 * E19 c R₀ i ≤ 1 / c.Rj R₀ i ^ 50 := by
  have r := Rj1 hc h1 i
  have cv := hc.v
  have h2 : c.Cv ≤ c.Rj R₀ i := by linarith [Rj_ge0 hc h1 i]
  unfold E19
  set R := c.Rj R₀ i
  have R0 : 0 < R := by linarith
  have b1 : 1 + (1 + 6 * R ^ 6) * (c.Cv * (65 * R) ^ 3) ≤ 2 ^ 22 * R ^ 10 := by
    have p6 : 1 ≤ R ^ 6 := one_le_pow₀ r
    have p10 : 1 ≤ R ^ 10 := one_le_pow₀ r
    calc _ ≤ R ^ 10 + (R ^ 6 + 6 * R ^ 6) * (R * (65 * R) ^ 3) := by gcongr
      _ = (1 + 7 * 65 ^ 3) * R ^ 10 := by ring
      _ ≤ _ := by gcongr; norm_num
  calc _ ≤ 65536 * R * R ^ 3 * (2 ^ 22 * R ^ 10 * (1 / (2 * R) ^ 100)) := by gcongr
    _ = 1 / R ^ 50 * (2 ^ 38 / 2 ^ 100 * (1 / R ^ 36)) := by rw [mul_pow]; field_simp; norm_num
    _ ≤ 1 / R ^ 50 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 1 / R ^ 36 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ r
        have h0 : 0 ≤ 1 / R ^ 36 := by positivity
        have : (2:ℝ) ^ 38 / 2 ^ 100 ≤ 1 := by norm_num
        nlinarith
    _ = _ := mul_one _
theorem E19_pos (i : ℕ) : 0 ≤ E19 c R₀ i := by have := Rj0 hc h1 i; have := hc.v; unfold E19; positivity
theorem E19_le' (h4 : 48 * c.Cv ≤ R₀) (i : ℕ) : 65536 * E19 c R₀ i ≤ 1 / c.Rj R₀ i ^ 50 := by
  refine le_trans ?_ (E19_le hc h1 h4 i)
  have := one_le_mul_of_one_le_of_one_le hc.v (one_le_pow₀ (n := 3) (Rj1 hc h1 i))
  have := E19_pos hc h1 i
  nlinarith
theorem R50 (i : ℕ) : 1 / c.Rj R₀ i ^ 50 ≤ 1 := by rw [div_le_one (by have := Rj0 hc h1 i; positivity)]; exact one_le_pow₀ (Rj1 hc h1 i)
end num

variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀) (hk : OkC ok) (st : StartS mG ok agree c R₀ j U F)
local notation "RR" => c.Rj R₀ j
local notation "𝐖" => (2:ℕ) ^ j
/-- `Δ` -/
def Dl (c : Cst) (R₀ : ℝ) (j : ℕ) : ℝ := c.CP * Real.log (2 * c.Rj R₀ j) / 2 ^ j
def dp (U : Pot M) (c : Cst) (R₀ : ℝ) (j : ℕ) (p : Particle F (2 ^ j)) : ℝ := (p.asLabel U F (c.Rj R₀ j) (2 ^ j) c.c₀).book c.c₀
def ze (U : Pot M) (c : Cst) (R₀ : ℝ) (j : ℕ) (p : Particle F (2 ^ j)) : ℝ := dp U c R₀ j p * Real.exp (c.lam R₀ (j + 1) * p.lab.m)
def al (c : Cst) (R₀ : ℝ) (j : ℕ) (p : Particle F (2 ^ j)) : ℝ := Dl c R₀ j * p.lab.m / 2
include hM hc th hk st
theorem Dl0 : 0 ≤ Dl c R₀ j := by
  have := Real.log_nonneg (show 1 ≤ 2 * RR by linarith [Rj1 hc th.h1 j]); have := hc.P; unfold Dl; positivity
theorem elig_near {z : M.Cell} (T : Finset {a : F.ι // Elig 𝐖 (F.lab a)}) (hT : ∀ a ∈ T, z ∈ M.B (F.lab a.1).anchor (32 * RR)) : ∑ a ∈ T, (F.lab a.1).book c.c₀ * Real.exp (c.lam R₀ j * (F.lab a.1).m) ≤ c.Cv * (65 * RR) ^ 3 := by
  have r1 := Rj1 hc th.h1 j
  have h1 := near_sum hM.gx (fun a => (st.lab a).1.A0) st.B z (ρ := 65 * RR) (by linarith) (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨z', h1, h2⟩ := el_near hM hc th hk st b.2 (ρ := 32 * RR) (by linarith) (hT b hb)
    exact ⟨z', h1, h2.trans (by linarith)⟩)
  rw [Finset.sum_map] at h1; exact h1
theorem dp0 (p : Particle F 𝐖) : 0 ≤ dp U c R₀ j p := book0 (part_ok hM hc th hk st p).A0 _
theorem dp_inr (a) : dp U c R₀ j (.inr a : Particle F 𝐖) = 6 * RR ^ 6 * (F.lab a.1).book c.c₀ := by
  show dA RR c.c₀ (F.lab a.1) * Real.exp (-(c.c₀ * ∑ i : Empty, _)) = _
  simp [dA]
theorem lamW (m : ℕ) (hm : 𝐖 ≤ m) : Real.exp (c.lam R₀ (j + 1) * m) * Real.exp (Dl c R₀ j * m / 2) ≤ Real.exp (c.lam R₀ j * m) * (1 / (2 * RR) ^ 100) := by
  have h := half hc th.h1 j
  have d0 := Dl0 hM hc th hk st
  have hm' : (2:ℝ) ^ j ≤ m := by exact_mod_cast hm
  calc _ = Real.exp (c.lam R₀ j * m) * Real.exp (-(Dl c R₀ j * m / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, lam_succ hc th.h1]; congr 1; unfold Dl; ring
    _ ≤ Real.exp (c.lam R₀ j * m) * Real.exp (-(c.CP * Real.log (2 * RR) / 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
        have : c.CP * Real.log (2 * RR) = Dl c R₀ j * 2 ^ j := by unfold Dl; field_simp
        rw [this]
        have : Dl c R₀ j * 2 ^ j ≤ Dl c R₀ j * m := mul_le_mul_of_nonneg_left hm' d0
        linarith
    _ ≤ _ := by gcongr
/-- **(C19)** -/
theorem c19 (z : M.Cell) (T : Finset (Particle F 𝐖)) (hT : ∀ p ∈ T, z ∈ tS RR 𝐖 p.lab) : ∑ p ∈ T, ze U c R₀ j p * Real.exp (al c R₀ j p) ≤ E19 c R₀ j := by
  have R0 := Rj0 hc th.h1 j
  have mW : ∀ p : Particle F 𝐖, 𝐖 ≤ p.lab.m := fun p => by rcases p with a | a; exacts [(st.lab a).2.1, (st.lab a.1).2.1]
  let v : Particle F 𝐖 → ℝ := fun p => dp U c R₀ j p * Real.exp (c.lam R₀ j * p.lab.m)
  let s : F.ι → ℝ := fun a => (F.lab a).book c.c₀ * Real.exp (c.lam R₀ j * (F.lab a).m)
  have s0 : ∀ a, 0 ≤ s a := fun a => mul_nonneg (book0 (st.lab a).1.A0 _) (Real.exp_pos _).le
  have h1 : ∑ p ∈ T, ze U c R₀ j p * Real.exp (al c R₀ j p) ≤ (∑ p ∈ T, v p) * (1 / (2 * RR) ^ 100) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    unfold ze al
    rw [mul_assoc]; simp only [v]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lamW hM hc th hk st _ (mW p)) (dp0 hM hc th hk st p)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have e : ∑ p ∈ T, v p = ∑ a ∈ T.toLeft, s a + ∑ a ∈ T.toRight, 6 * RR ^ 6 * s a.1 := by
    have h := Finset.sum_disjSum T.toLeft T.toRight v
    rw [Finset.toLeft_disjSum_toRight] at h
    refine h.trans (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => ?_))
    show dp U c R₀ j (.inr a : Particle F 𝐖) * _ = _
    rw [dp_inr hM hc th hk st, mul_assoc]; rfl
  have e2 : ∑ a ∈ T.toLeft, s a = ∑ a ∈ T.toLeft.filter (fun a => ¬ Elig 𝐖 (F.lab a)), s a + ∑ a ∈ T.toLeft.subtype (fun a => Elig 𝐖 (F.lab a)), s a.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not T.toLeft (fun a => Elig 𝐖 (F.lab a)), add_comm, Finset.sum_subtype_eq_sum_filter]
  have b1 : ∑ a ∈ T.toLeft.filter (fun a => ¬ Elig 𝐖 (F.lab a)), s a ≤ 1 := st.B z _ fun a ha => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    have := hT _ (Finset.mem_toLeft.1 h1)
    change z ∈ tS RR 𝐖 (F.lab a) at this
    unfold tS at this; rwa [if_neg h2] at this
  have b2 : ∑ a ∈ T.toLeft.subtype (fun a => Elig 𝐖 (F.lab a)), s a.1 ≤ c.Cv * (65 * RR) ^ 3 := elig_near hM hc th hk st _ fun a ha => by
    have := hT _ (Finset.mem_toLeft.1 (Finset.mem_subtype.1 ha))
    change z ∈ tS RR 𝐖 (F.lab a.1) at this
    unfold tS at this; rwa [if_pos a.2] at this
  have b3 : ∑ a ∈ T.toRight, s a.1 ≤ c.Cv * (65 * RR) ^ 3 := elig_near hM hc th hk st _ fun a ha => by
    have := hT _ (Finset.mem_toRight.1 ha)
    change z ∈ tS RR 𝐖 (F.lab a.1) at this
    unfold tS at this; rwa [if_pos a.2] at this
  rw [e, e2, ← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left b3 (show 0 ≤ 6 * RR ^ 6 by positivity)
  linarith
theorem tS_card (p : Particle F 𝐖) : ((tS RR 𝐖 p.lab).card : ℝ) ≤ 32768 * c.Cv * RR ^ 3 * (p.lab.m / 2 ^ j) := by
  have r1 := Rj1 hc th.h1 j
  have cv := hc.v
  have c10 : C10 c R₀ j p.lab := by rcases p with a | a; exacts [(st.lab a).2, (st.lab a.1).2]
  have hm : (1:ℝ) ≤ p.lab.m / 2 ^ j := by rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast c10.1
  unfold tS; split
  · refine (hM.geo.ball_card _ (32 * RR) (by linarith)).trans ?_
    calc _ = 32768 * c.Cv * RR ^ 3 * 1 := by ring
      _ ≤ _ := by gcongr
  · refine c10.2.2.1.trans ?_
    calc _ = 1 * RR ^ 3 * (p.lab.m / 2 ^ j) := by ring
      _ ≤ _ := by gcongr; linarith
theorem tS_ne (p : Particle F 𝐖) : (tS RR 𝐖 p.lab).Nonempty := by
  unfold tS; split
  · exact (conn32 hM hc th hk st _).1
  · rcases p with a | a; exacts [(st.lab a).1.conn.1, (st.lab a.1).1.conn.1]
theorem ze0 (p : Particle F 𝐖) : 0 ≤ ze U c R₀ j p := mul_nonneg (dp0 hM hc th hk st p) (Real.exp_pos _).le
theorem al0 (p : Particle F 𝐖) : 0 ≤ al c R₀ j p := by have := Dl0 hM hc th hk st; unfold al; positivity
theorem Cv48 : 48 * c.Cv ≤ R₀ := by
  have h := th.h4 hc
  have : 0 ≤ 8 * |C₅| * (Csh c + 1) * c.cs := by have := hc.s.1; have := hc.pos.1; have := hc.pos.2.1; have := hc.v; unfold Csh; positivity
  linarith
theorem u_le (p : Particle F 𝐖) : (Real.exp (ze U c R₀ j p) - 1) * Real.exp (al c R₀ j p) ≤ 2 * (ze U c R₀ j p * Real.exp (al c R₀ j p)) := by
  obtain ⟨z, hz⟩ := tS_ne hM hc th hk st p
  have h0 := ze0 hM hc th hk st p
  have h1 := c19 hM hc th hk st z {p} fun q hq => by rw [Finset.mem_singleton.1 hq]; exact hz
  rw [Finset.sum_singleton] at h1
  have h2 := Real.one_le_exp (al0 hM hc th hk st p)
  have h3 := E19_le' hc th.h1 (Cv48 hM hc th hk st) j
  have h4 := R50 hc th.h1 j
  have h5 := E19_pos hc th.h1 j
  have h6 : ze U c R₀ j p ≤ 1 := by nlinarith
  have := Real.abs_exp_sub_one_le (x := ze U c R₀ j p) (by rw [abs_of_nonneg h0]; exact h6)
  rw [abs_of_nonneg h0] at this
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans this) (Real.exp_pos _).le
/-- **(C20)** -/
theorem c20 (p : Particle F 𝐖) (T : Finset (Particle F 𝐖)) (hT : ∀ q ∈ T, ¬ Disjoint (tS RR 𝐖 p.lab) (tS RR 𝐖 q.lab)) :
    ∑ q ∈ T, (Real.exp (ze U c R₀ j q) - 1) * Real.exp (al c R₀ j q) ≤ al c R₀ j p := by
  have E0 := E19_pos hc th.h1 j
  have r1 := Rj1 hc th.h1 j
  let v : Particle F 𝐖 → ℝ := fun q => ze U c R₀ j q * Real.exp (al c R₀ j q)
  have v0 : ∀ q, 0 ≤ v q := fun q => mul_nonneg (ze0 hM hc th hk st q) (Real.exp_pos _).le
  have h1 : ∑ q ∈ T, v q ≤ (tS RR 𝐖 p.lab).card * E19 c R₀ j := by
    calc ∑ q ∈ T, v q ≤ ∑ q ∈ T, ∑ z ∈ tS RR 𝐖 p.lab, (if z ∈ tS RR 𝐖 q.lab then v q else 0) := Finset.sum_le_sum fun q hq => by
          obtain ⟨z, h1, h2⟩ := Finset.not_disjoint_iff.1 (hT q hq)
          refine le_trans (le_of_eq (if_pos h2).symm) (Finset.single_le_sum (f := fun z => if z ∈ tS RR 𝐖 q.lab then v q else 0) (fun z _ => ite_nonneg (v0 q) le_rfl) h1)
      _ = ∑ z ∈ tS RR 𝐖 p.lab, ∑ q ∈ T, (if z ∈ tS RR 𝐖 q.lab then v q else 0) := Finset.sum_comm
      _ ≤ ∑ z ∈ tS RR 𝐖 p.lab, E19 c R₀ j := Finset.sum_le_sum fun z _ => by rw [← Finset.sum_filter]; exact c19 hM hc th hk st z _ fun q hq => (Finset.mem_filter.1 hq).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 := tS_card hM hc th hk st p
  have h3 := (E19_le hc th.h1 (Cv48 hM hc th hk st) j).trans (R50 hc th.h1 j)
  have m0 : 0 ≤ (p.lab.m : ℝ) / 2 ^ j := by positivity
  have l1 : 1 ≤ Real.log (2 * RR) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 1) (by norm_num)
    norm_num at this
    linarith [Rj_ge0 hc th.h1 j, Cv48 hM hc th hk st, hc.v]
  have cp := hc.P
  calc _ ≤ ∑ q ∈ T, 2 * v q := Finset.sum_le_sum fun q _ => u_le hM hc th hk st q
    _ = 2 * ∑ q ∈ T, v q := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (32768 * c.Cv * RR ^ 3 * (p.lab.m / 2 ^ j) * E19 c R₀ j) := by gcongr; exact h1.trans (by gcongr)
    _ = (65536 * c.Cv * RR ^ 3 * E19 c R₀ j) * (p.lab.m / 2 ^ j) := by ring
    _ ≤ 1 * (p.lab.m / 2 ^ j) := by gcongr
    _ ≤ (c.CP * Real.log (2 * RR) / 2) * (p.lab.m / 2 ^ j) := by gcongr; nlinarith
    _ = _ := by unfold al Dl; ring
omit hM hc th hk st in
/-- the weighted value of a cluster -/
theorem clus_val (cl : CIx F RR 𝐖) : (cluster U F RR 𝐖 c.c₀ cl).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (cluster U F RR 𝐖 c.c₀ cl).m) = ((cl.1.1.factorial : ℝ)⁻¹) * ∏ i, ze U c R₀ j (cl.1.2 i) := by
  let P : Fin cl.1.1 → Label M g := fun i => (cl.1.2 i).asLabel U F RR 𝐖 c.c₀
  show ((cl.1.1.factorial : ℝ)⁻¹) * (∏ i, (P i).A) * Real.exp (-(c.c₀ * ∑ a : Σ i, (P i).nF, (P a.1).r a.2 ^ (3 / 2 : ℝ))) * Real.exp (c.lam R₀ (j + 1) * ((∑ i, (P i).m : ℕ) : ℝ)) = _
  have em : ∀ i, (P i).m = (cl.1.2 i).lab.m := fun i => by
    have aux : ∀ q : Particle F 𝐖, (q.asLabel U F RR 𝐖 c.c₀).m = q.lab.m := by rintro (a | a) <;> rfl
    exact aux _
  have e : ∏ i, ze U c R₀ j (cl.1.2 i) = ∏ i, ((P i).A * Real.exp (-(c.c₀ * ∑ a, (P i).r a ^ (3 / 2 : ℝ))) * Real.exp (c.lam R₀ (j + 1) * (P i).m)) := Finset.prod_congr rfl fun i _ => by rw [em]; rfl
  rw [e, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, Fintype.sum_sigma, Finset.mul_sum, Finset.sum_neg_distrib]
  push_cast; rw [Finset.mul_sum]; ring
/-- **clusters** -/
theorem B1 (z : M.Cell) (T : Finset (CIx F RR 𝐖)) (hT : ∀ cl ∈ T, z ∈ (cluster U F RR 𝐖 c.c₀ cl).S) :
    ∑ cl ∈ T, (cluster U F RR 𝐖 c.c₀ cl).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (cluster U F RR 𝐖 c.c₀ cl).m) ≤ 1 / RR ^ 50 := by
  have e : ∑ cl ∈ T, (cluster U F RR 𝐖 c.c₀ cl).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (cluster U F RR 𝐖 c.c₀ cl).m) = ∑ x ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, ((x.1.factorial : ℝ)⁻¹) * ∏ i, ze U c R₀ j (x.2 i) := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun cl _ => clus_val cl
  rw [e]
  refine lists_fin (fun a b : Particle F 𝐖 => ¬ Disjoint (tS RR 𝐖 a.lab) (tS RR 𝐖 b.lab)) (fun p h => ?_) (ζ := ze U c R₀ j) (α := al c R₀ j) (ze0 hM hc th hk st) (al0 hM hc th hk st) (c20 hM hc th hk st) (fun p => z ∈ tS RR 𝐖 p.lab) (fun T' h => ?_) _ fun x hx => ?_
  · obtain ⟨w, hw⟩ := tS_ne hM hc th hk st p; exact Finset.disjoint_left.1 h hw hw
  · have h1 := c19 hM hc th hk st z T' h
    have h2 := E19_le' hc th.h1 (Cv48 hM hc th hk st) j
    have h3 := E19_pos hc th.h1 j
    refine (Finset.sum_le_sum fun p _ => u_le hM hc th hk st p).trans ?_
    rw [← Finset.mul_sum]; linarith
  · obtain ⟨cl, hcl, rfl⟩ := Finset.mem_map.1 hx
    refine ⟨cl.2.2.1, ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hT cl hcl); exact ⟨i, hi⟩
omit hk in
/-- one eligible singleton with `m + 𝐖` -/
theorem single_le (h5 : 2 * (2 + c.CP * (3 + 2 * c.ϱ)) ≤ c.c₀ * R₀) {a : F.ι} (ha : Elig 𝐖 (F.lab a)) : 
    (failed RR 𝐖 (F.lab a)).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (failed RR 𝐖 (F.lab a)).m) ≤ (F.lab a).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (F.lab a).m) ∧
    (trueRes U F RR 𝐖 j (c.eps R₀ j) (F.lab a)).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (trueRes U F RR 𝐖 j (c.eps R₀ j) (F.lab a)).m) ≤ (F.lab a).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (F.lab a).m) ∧
    (dumRes U F RR 𝐖 j c.c₀ (c.eps R₀ j) (F.lab a)).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (dumRes U F RR 𝐖 j c.c₀ (c.eps R₀ j) (F.lab a)).m) ≤ 6 * RR ^ 6 * ((F.lab a).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (F.lab a).m)) := by
  set L := F.lab a
  have R0 := Rj0 hc th.h1 j
  have A0 : 0 ≤ L.A := (st.lab a).1.A0
  have b0 : 0 ≤ L.book c.c₀ := book0 A0 _
  have ex : ∀ m : ℕ, Real.exp (c.lam R₀ (j + 1) * ((m + 𝐖 : ℕ) : ℝ)) = Real.exp (c.lam R₀ (j + 1) * 2 ^ j) * Real.exp (c.lam R₀ (j + 1) * m) := fun m => by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have pay : c.eps R₀ j * Real.exp (c.lam R₀ (j + 1) * 2 ^ j) ≤ 1 := by
    have := residual_pay (C := c.C4) (R := RR) (W := (2:ℝ) ^ j) (lamb := c.lam R₀ j) (CP := c.CP) (Rj1 hc th.h1 j) (by linarith [th.h2, Rj_ge0 hc th.h1 j, hc.pos.2.2.2.2]) (by linarith [hc.P]) (by positivity)
    rw [lam_succ hc th.h1]; exact this
  refine ⟨?_, ?_, ?_⟩
  · have hf : L.fsum ≤ RR ^ (3 / 2 : ℝ) / 4 := by
      have h := (st.lab a).2.2.2.2.1
      have h2 : (L.m : ℝ) / 2 ^ j ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; have : L.m < 2 * 2 ^ j := ha
        exact_mod_cast this.le
      have h3 : 0 ≤ RR ^ (3 / 2 : ℝ) := Real.rpow_nonneg R0.le _
      calc _ ≤ 1 / 8 * RR ^ (3 / 2 : ℝ) * (L.m / 2 ^ j) := h
        _ ≤ 1 / 8 * RR ^ (3 / 2 : ℝ) * 2 := by gcongr
        _ = _ := by ring
    have := failed_pay (c₀ := c.c₀) (A := L.A) (F := L.fsum) (X := RR ^ (3 / 2 : ℝ)) (y := c.lam R₀ (j + 1) * 2 ^ j) A0 hc.c0.1.le hf (lam_up hc th.h1 h5 j) (Real.rpow_nonneg R0.le _)
    show L.A * Real.exp (-(c.c₀ * ∑ i : Unit, RR ^ (3 / 2 : ℝ))) * Real.exp (c.lam R₀ (j + 1) * ((L.m + 𝐖 : ℕ) : ℝ)) ≤ _
    rw [Fintype.sum_unique, ex, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  · show L.A * c.eps R₀ j * Real.exp (-(c.c₀ * L.fsum)) * Real.exp (c.lam R₀ (j + 1) * ((L.m + 𝐖 : ℕ) : ℝ)) ≤ _
    rw [ex]
    calc _ = (L.book c.c₀ * Real.exp (c.lam R₀ (j + 1) * L.m)) * (c.eps R₀ j * Real.exp (c.lam R₀ (j + 1) * 2 ^ j)) := by unfold Label.book; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) pay
  · show dA RR c.c₀ L * c.eps R₀ j * Real.exp (-(c.c₀ * ∑ i : Empty, _)) * Real.exp (c.lam R₀ (j + 1) * ((L.m + 𝐖 : ℕ) : ℝ)) ≤ _
    rw [ex, Fintype.sum_empty, mul_zero, neg_zero, Real.exp_zero, mul_one]
    calc _ = (6 * RR ^ 6 * (L.book c.c₀ * Real.exp (c.lam R₀ (j + 1) * L.m))) * (c.eps R₀ j * Real.exp (c.lam R₀ (j + 1) * 2 ^ j)) := by unfold dA; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) pay
/-- **`B_{j+1} ≤ 5 R_j^{-50}`** -/
theorem new_B (h5 : 2 * (2 + c.CP * (3 + 2 * c.ϱ)) ≤ c.c₀ * R₀) : BLe c (newFam U F RR 𝐖 j c.c₀ (c.eps R₀ j)) (c.lam R₀ (j + 1)) (5 / RR ^ 50) := by
  intro z T hT
  have R0 := Rj0 hc th.h1 j
  have E0 := E19_pos hc th.h1 j
  have Es := E19_le' hc th.h1 (Cv48 hM hc th hk st) j
  let lb := (newFam U F RR 𝐖 j c.c₀ (c.eps R₀ j)).lab
  let v : (newFam U F RR 𝐖 j c.c₀ (c.eps R₀ j)).ι → ℝ := fun a => (lb a).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (lb a).m)
  let s : F.ι → ℝ := fun a => (F.lab a).book c.c₀ * Real.exp (c.lam R₀ (j + 1) * (F.lab a).m)
  let T1 : Finset (CIx F RR 𝐖 ⊕ {a : F.ι // ¬ Elig 𝐖 (F.lab a)} ⊕ (Fin 3 × {a : F.ι // Elig 𝐖 (F.lab a)})) := T
  have sp : ∑ a ∈ T, v a = ∑ a ∈ T1.toLeft, v (.inl a) + (∑ a ∈ T1.toRight.toLeft, v (.inr (.inl a)) + ∑ a ∈ T1.toRight.toRight, v (.inr (.inr a))) := by
    have h := Finset.sum_disjSum T1.toLeft T1.toRight v
    rw [Finset.toLeft_disjSum_toRight] at h
    have h2 := Finset.sum_disjSum T1.toRight.toLeft T1.toRight.toRight (fun a => v (.inr a))
    rw [Finset.toLeft_disjSum_toRight] at h2
    exact h.trans (congrArg _ h2)
  have c1 : ∑ a ∈ T1.toLeft, v (.inl a) ≤ 1 / RR ^ 50 := B1 hM hc th hk st z _ fun a ha => hT _ (Finset.mem_toLeft.1 ha)
  -- old values against particles
  have za : ∀ a, s a ≤ ze U c R₀ j (.inl a : Particle F 𝐖) * Real.exp (al c R₀ j (.inl a : Particle F 𝐖)) := fun a =>
    le_mul_of_one_le_right (ze0 hM hc th hk st (.inl a)) (Real.one_le_exp (al0 hM hc th hk st _))
  have zb : ∀ a : {a : F.ι // Elig 𝐖 (F.lab a)}, 6 * RR ^ 6 * s a.1 ≤ ze U c R₀ j (.inr a : Particle F 𝐖) * Real.exp (al c R₀ j (.inr a : Particle F 𝐖)) := fun a => by
    refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right (ze0 hM hc th hk st _) (Real.one_le_exp (al0 hM hc th hk st _)))
    unfold ze; rw [dp_inr hM hc th hk st]; exact (mul_assoc _ _ _).symm
  have c2 : ∑ a ∈ T1.toRight.toLeft, v (.inr (.inl a)) ≤ E19 c R₀ j := by
    have := c19 hM hc th hk st z (T1.toRight.toLeft.map ⟨fun a => (.inl a.1 : Particle F 𝐖), fun a b h => Subtype.ext (Sum.inl.inj h)⟩) fun p hp => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      show z ∈ tS RR 𝐖 (F.lab a.1)
      unfold tS; rw [if_neg a.2]
      exact hT _ (Finset.mem_toRight.1 (Finset.mem_toLeft.1 ha))
    rw [Finset.sum_map] at this
    exact (Finset.sum_le_sum fun a _ => za a.1).trans this
  have zS : ∀ x : Fin 3 × {a : F.ι // Elig 𝐖 (F.lab a)}, z ∈ (lb (.inr (.inr x))).S → z ∈ tS RR 𝐖 (F.lab x.2.1) := fun x h => by
    unfold tS; rw [if_pos x.2.2]
    obtain ⟨k, a⟩ := x
    change z ∈ (if k = 0 then failed RR 𝐖 (F.lab a.1) else if k = 1 then trueRes U F RR 𝐖 j (c.eps R₀ j) (F.lab a.1) else dumRes U F RR 𝐖 j c.c₀ (c.eps R₀ j) (F.lab a.1)).S at h
    split_ifs at h <;> exact h
  have v0 : ∀ a, 0 ≤ s a := fun a => mul_nonneg (book0 (st.lab a).1.A0 _) (Real.exp_pos _).le
  have c3 : ∑ a ∈ T1.toRight.toRight, v (.inr (.inr a)) ≤ 3 * E19 c R₀ j := by
    let T3 := T1.toRight.toRight
    let w : Fin 3 × {a : F.ι // Elig 𝐖 (F.lab a)} → Particle F 𝐖 := fun x => if x.1 = 2 then .inr x.2 else .inl x.2.1
    let β : Particle F 𝐖 → ℝ := fun p => ze U c R₀ j p * Real.exp (al c R₀ j p)
    have vw : ∀ x, v (.inr (.inr x)) ≤ β (w x) := by
      rintro ⟨k, a⟩
      obtain ⟨q1, q2, q3⟩ := single_le (U := U) hM hc th st h5 a.2
      fin_cases k
      · exact q1.trans (za a.1)
      · exact q2.trans (za a.1)
      · exact q3.trans (zb a)
    have wz : ∀ x ∈ T3, z ∈ tS RR 𝐖 (w x).lab := fun x hx => by
      have := zS x (hT _ (Finset.mem_toRight.1 (Finset.mem_toRight.1 hx)))
      simp only [w]; split_ifs <;> exact this
    have fk : ∀ k : Fin 3, ∑ x ∈ T3.filter (fun x => x.1 = k), β (w x) ≤ E19 c R₀ j := fun k => by
      have inj : Set.InjOn w (T3.filter fun x => x.1 = k) := by
        intro x hx y hy h
        have hx := (Finset.mem_filter.1 hx).2; have hy := (Finset.mem_filter.1 hy).2
        refine Prod.ext (hx.trans hy.symm) ?_
        simp only [w, hx, hy] at h
        split_ifs at h
        · exact Sum.inr.inj h
        · exact Subtype.ext (Sum.inl.inj h)
      rw [← Finset.sum_image (f := β) inj]
      exact c19 hM hc th hk st z _ fun p hp => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
        exact wz x (Finset.mem_filter.1 hx).1
    calc _ ≤ ∑ x ∈ T3, β (w x) := Finset.sum_le_sum fun x _ => vw x
      _ = ∑ k : Fin 3, ∑ x ∈ T3.filter (fun x => x.1 = k), β (w x) := (Finset.sum_fiberwise T3 (fun x => x.1) _).symm
      _ ≤ ∑ k : Fin 3, E19 c R₀ j := Finset.sum_le_sum fun k _ => fk k
      _ = _ := by simp
  show ∑ a ∈ T, v a ≤ _
  rw [sp]
  have : 5 / RR ^ 50 = 5 * (1 / RR ^ 50) := by ring
  linarith
end FH.R6.CN
#print axioms FH.R6.CN.new_B
