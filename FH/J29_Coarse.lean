/- The finite levels in D.17′ satisfy the desired probability bound.
   Use one dyadic thickness for all j and all offsets. -/
import FH.J29_Tests
import FH.J29_Limit
import FH.J23_Free
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J29
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J26
variable {ε δ : ℝ} {q : J23.Slot}

open FH.J23 (Frame pin line slots radius cell tile width)
open FH.J21 (levels)

open FH.J27
variable {β ρ μ : ℝ} {L : ℕ}

open FH.J28
variable {g : ℕ → V3_D → ℝ} {Y : V3_D → ℝ}


lemma coarse [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (hμ : 0 ≤ c.cμ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (sn : ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (lim : Density R g Y) (cp' : (cp:ℝ) = c.cP) (hk : 5 ≤ k)
    (hg : HasGrad Y z v) (hw : 0 < ω) :
    J23.Coarse R cp z v k hk ω := by
  intro L
  obtain ⟨U,u,unif⟩ := J23.uniform hμ h0 h16 p4 sn lim cp' hk FH.QG.SH.Avg.free_trace z
  obtain ⟨β,bp,ρ,rp,b1,b2⟩ := threshold (Nat.cast_nonneg (allSlots k L).card)
    (least_pos k L) hw
  obtain ⟨l,ch⟩ := J29.choose k L rp u
  have r := J8.rect16 h0 hμ p4 sn lim
  have c₁ := J11.concentration h0 h16 sn r lim hg
  have c₂ := tests c₁ l (show 0 < eps ρ l from mul_pos (by positivity) (scale_pos _))
  filter_upwards [unif,c₂] with j fj cj
  filter_upwards [fj,cj,tail R j k L l v rp u] with n fs cs hn
  intro S D Q a lam h o
  obtain ⟨lev,hs,big,v0,rem⟩ := hn
  exact cap (fs lam h) bp rp b1 b2 ch lev hs big v0 rem (cs lam h) o

end FH.J29
#print axioms FH.J29.coarse
