/-
FH.W13_Site. Sums over the labels of a potential in the jet norm. One hypothesis, the sum at one cell, gives
summability in every coefficient and the size of P[Q]; from it the size of the residual 1 - exp(-V[Q]).
-/
import FH.W13_Live
import FH.B86A_Prefix
import FH.B86T_Cell
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.W13
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ correctionJ newPotJ resJ sumJ)
open FH.B86A (liftA lifted fee)

variable {α : Type} [Fintype α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U V : Pot M} {F : Fam M 0}
  {W : InnerJ α M} {P : PotJ α U} {P' : PotJ α V} {f : FamJ α F}

theorem mass_sumJ {ι : Type*} (g : ι → Jet α) {B : ℝ} (h : ∀ T : Finset ι, ∑ i ∈ T, (g i).mass ≤ B) :
    (sumJ g).mass ≤ B ∧ FH.C86Z.Summ g := by
  have s := summable_of_sum_le (f := fun i => (g i).mass) (fun i => Jet.mass_nn _) h
  have su (u : Slot α) : Summable fun i => ‖g i u‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => Finset.single_le_sum (f := fun u => ‖g i u‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ u)) s
  refine ⟨?_, fun u => (su u).of_norm⟩
  calc (sumJ g).mass ≤ ∑ u, ∑' i, ‖g i u‖ := Finset.sum_le_sum fun u _ => norm_tsum_le_tsum_norm (su u)
    _ = ∑' i, ∑ u, ‖g i u‖ := (Summable.tsum_finsetSum fun u _ => su u).symm
    _ ≤ B := s.tsum_le_of_sum_le h

/-- sum of the jet norms over the functions whose support contains one cell -/
def Site (P : PotJ α U) (b : ℝ) : Prop := ∀ ω G z (T : Finset U.ι), (∀ a ∈ T, z ∈ U.sup a) →
  ∑ a ∈ T, (P.val a ω G).mass ≤ b

theorem Site.nn {b : ℝ} (h : Site P b) (ω : M.Hist) (z : M.Cell) : 0 ≤ b := by
  simpa using h ω ∅ z ∅ (by simp)

theorem Site.zero : Site (PotJ.zero M : PotJ α _) 0 := fun _ _ _ T _ => by
  rw [Finset.sum_eq_zero]; intro a; exact a.elim

theorem Site.add {b b' : ℝ} (h : Site P b) (h' : Site P' b') : Site (P.add P') (b+b') := by
  intro ω G z T hT
  have e := Finset.sum_disjSum T.toLeft T.toRight (fun a => ((P.add P').val a ω G).mass)
  rw [Finset.toLeft_disjSum_toRight] at e
  refine e.le.trans ?_
  exact add_le_add (h ω G z _ fun a ha => hT _ (Finset.mem_toLeft.1 ha))
    (h' ω G z _ fun a ha => hT _ (Finset.mem_toRight.1 ha))

theorem Site.on {b : ℝ} (h : Site P b) (X : Finset M.Cell) (ω : M.Hist) (G : ML M) :
    (P.on X ω G).mass ≤ X.card * b ∧ FH.C86Z.Summ (P.read X ω G) := by
  refine mass_sumJ _ fun T => ?_
  calc ∑ a ∈ T, (P.read X ω G a).mass
      ≤ ∑ a ∈ T, ∑ z ∈ X, (if z ∈ U.sup a then (P.val a ω G).mass else 0) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have nn : ∀ z ∈ X, 0 ≤ (if z ∈ U.sup a then (P.val a ω G).mass else 0) := fun z _ => by
          split_ifs
          exacts [Jet.mass_nn _, le_rfl]
        unfold PotJ.read
        split_ifs with hd
        · rw [Jet.mass_zero]; exact Finset.sum_nonneg nn
        · obtain ⟨z,h1,h2⟩ := Finset.not_disjoint_iff.1 hd
          refine le_trans ?_ (Finset.single_le_sum nn h2)
          rw [if_pos h1]
    _ = ∑ z ∈ X, ∑ a ∈ T, (if z ∈ U.sup a then (P.val a ω G).mass else 0) := Finset.sum_comm
    _ ≤ ∑ z ∈ X, b := Finset.sum_le_sum fun z _ => by
        rw [← Finset.sum_filter]
        exact h ω G z _ fun a ha => (Finset.mem_filter.1 ha).2
    _ = _ := by simp

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F) (hok : OkC ok)
local notation "R" => c.Rj R₀ j

/-- the corrections of the eligible labels are bounded by the enlarged allowance -/
def Corr (W : InnerJ α M) (P : PotJ α U) (f : FamJ α F) (r b s : ℝ) (D u : ℕ) : Prop :=
  ∀ a : {a // Elig u (F.lab a)}, ∀ ω G,
    (correctionJ W P (f.lab a.1) r ω G).mass ≤ r^D * (liftA s (F.lab a.1)).book b

/-- `site` constant of the new potential -/
def siteV (c : Cst) (R₀ : ℝ) (D j : ℕ) (s : ℝ) : ℝ :=
  729 * c.Cv * c.Rj R₀ j ^ (D+3) * Real.exp (-((c.lam R₀ j - s)*2^j))

include hM hc th st hok in
theorem new_site {s : ℝ} {D : ℕ} (hs : 0 ≤ c.lam R₀ j - s)
    (hB : BLe c (lifted s F) (c.lam R₀ j - s) 1)
    (h : Corr W P f R c.c₀ s D (2^j)) :
    Site (newPotJ W P f R (2^j) j) (siteV c R₀ D j s) := by
  intro ω G z T hT
  have r1 := FH.R6.Rj1 hc th.h1 j
  have A0 : ∀ a, 0 ≤ ((lifted s F).lab a).A := fun a => mul_nonneg (st.lab a).1.A0 (Real.exp_pos _).le
  have h1 := FH.R6.CN.near_sum hM.gx A0 hB z (ρ := 9*R) (by linarith) (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨z', h1, h2⟩ := FH.R6.CN.el_near hM hc th hok st b.2 (ρ := 4*R) (by linarith) (hT b hb)
    exact ⟨z', h1, h2.trans (by linarith)⟩)
  rw [Finset.sum_map] at h1
  let e := Real.exp (-((c.lam R₀ j - s)*2^j))
  calc _ ≤ ∑ a ∈ T, R^D * (e * ((liftA s (F.lab a.1)).book c.c₀ * Real.exp ((c.lam R₀ j - s) * (F.lab a.1).m))) := by
        refine Finset.sum_le_sum fun a _ => (h a ω G).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_left_comm, ← Real.exp_add]
        refine le_mul_of_one_le_right (FH.R6.CN.book0 (A0 a.1) _) (Real.one_le_exp ?_)
        have : (2:ℝ)^j ≤ (F.lab a.1).m := by exact_mod_cast (st.lab a.1).2.1
        nlinarith
    _ = R^D * (e * ∑ a ∈ T, ((liftA s (F.lab a.1)).book c.c₀ * Real.exp ((c.lam R₀ j - s) * (F.lab a.1).m))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ R^D * (e * (c.Cv * (9*R)^3)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (by positivity)
    _ = _ := by unfold siteV; rw [pow_add]; ring

/-- the numerical constant in `fee` -/
def feeC (c : Cst) : ℝ := 34992 * c.Cv^2

include hM hc th in
/-- **(C18) for jets.** -/
theorem res_mass {s : ℝ} {D : ℕ} {b : M.Pt} {Q : M.Cb} (hQ : TC M b R Q)
    (h : Site (newPotJ W P f R (2^j) j) (siteV c R₀ D j s))
    (hf : fee c R₀ (feeC c) D j s ≤ 1) (ω : M.Hist) (G : ML M) :
    (resJ W P f R (2^j) j Q ω G).mass ≤ fee c R₀ (feeC c) D j s := by
  have r1 := FH.R6.Rj1 hc th.h1 j
  have cv := hc.v
  have e0 := Real.exp_pos (-((c.lam R₀ j - s)*2^j))
  have hb : 6 * ((M.cells Q).card * siteV c R₀ D j s) ≤ fee c R₀ (feeC c) D j s := by
    calc _ ≤ 6 * ((8 * c.Cv * R^3) * siteV c R₀ D j s) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (FH.R6.CN.card_le hM hc hQ th.h1) ?_) (by norm_num)
          unfold siteV; positivity
      _ = feeC c * R^(D+6) * Real.exp (-((c.lam R₀ j - s)*2^j)) := by
          unfold siteV feeC; rw [show D+6 = 3+(D+3) by omega, pow_add _ 3]; ring
      _ ≤ _ := by
          unfold fee feeC
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by omega)) (by positivity)) e0.le
  refine (mass_resJ f W P R (2^j) j Q ω G ?_ (h.on (M.cells Q) ω G).1).trans hb
  have : 0 ≤ (M.cells Q).card * siteV c R₀ D j s := by unfold siteV; positivity
  linarith

#print axioms mass_sumJ
#print axioms new_site
#print axioms res_mass
end FH.W13
