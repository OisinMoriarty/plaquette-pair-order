/- For each level a single history majorant works simultaneously for all candidate laws. -/
import FH.I17_Due
import FH.I17_Tiny
import FH.AE_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
variable {J κ₀ A M ε : ℝ} {j₀ : ℕ} {ρ : Cnd} {ph : Phase}
open FH.BP (ratio)
namespace Reserve
variable (b : Reserve rk Y c W γ α L C Z Cb ξ κ₀ M)
include b

theorem full {g : Grid} (h : g.d = pitch c j₀) (hk : g.n = Short17.N c)
    (ht : reach g.n ≤ g.d) : ∃ f, b.Meets j₀ f := by
  refine ⟨_,b.paid h hk ht,fun _ => mul_nonneg (b.tariff_nn _) (g.red_nn),?_⟩
  intro fl live ρ hr ph hp u hu
  have hz : 256 ≤ g.d := by
    have n : 256 ≤ g.n := by rw [hk];exact b.laws.delay
    have a : (g.n:ℝ) ≤ g.ht := le_self_pow₀ (by exact_mod_cast g.hn) (by decide)
    exact_mod_cast (Nat.cast_le.mpr n).trans (a.trans (g.ht_le ht))
  have k := b.rate.k
  have x := b.lower hr hu
  have l := b.panel h x
  have y : 256 ≤ u / 2^j₀ := by linarith [show 256 ≤ (g.d:ℝ) by exact_mod_cast hz]
  have p := R12.spread_pos k b.k
  have d := b.rate.d
  rw [tariff,mul_assoc]
  refine Grid.cap_level (b.pos hr hu) b.rate.z.le (hr.2.1 u hu)
    (mul_nonneg (by positivity) g.red_nn) ?_
  intro T hT
  obtain ⟨A₀,t,s,_⟩ := R12.patch_embedding ph ρ.x u j₀ T y hT
  exact g.hazard_cap k b.k hr.2.2.2.1 d x hz ht b.ok (valid_of_live b.laws.sample live)
    (b.margin hk hr hp hu) t s l

theorem per_level (j : ℕ) : ∃ f, b.Meets j f := by
  by_cases h : reach (Short17.N c) ≤ pitch c j
  swap
  · exact b.small (lt_of_not_ge h)
  have n : 0 < Short17.N c := lt_of_lt_of_le (by decide) b.laws.delay
  have w : 0 < pitch c j := lt_of_lt_of_le (by unfold reach;positivity) h
  exact b.full (g:=⟨_,_,n,w⟩) rfl rfl h

#print axioms per_level
end Reserve
end FH.I17
