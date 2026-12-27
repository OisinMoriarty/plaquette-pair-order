import FH.G22_Average
import FH.G22_Net
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

theorem invpow : Tendsto (fun j : ℕ => (2^j:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem alphabet (h : QOk q cq Cq) {b : Vec → Vec} (g : Continuous b) (p : 0 < ε) :
    ∃ E : Finset Vec, ∀ᶠ j in atTop, ∃ a, Valid E j a ∧
      (∀ i ∈ boardN j, inside (last j) i → ∀ o, |b (corner j i) o - a i o| ≤ ε) ∧
      qAvg q j a ≤ (∫ x in FHE.Q, q (b x)) + 2*ε := by
  have t := FHE.V16.e1 h
  have e := t.cont.comp g
  obtain ⟨d,hd,m⟩ := small_ball g e p
  obtain ⟨T,z⟩ := net hd
  refine ⟨T.image b,?_⟩
  filter_upwards [invpow.eventually (gt_mem_nhds hd)] with j r
  choose y l w v using z
  let a (i : Ix) : Vec :=
    if hi : i ∈ boardN j ∧ inside (last j) i then b (y _ (corner_mem hi.1)) else 0
  have H : Valid (T.image b) j a := by
    intro i hi
    constructor
    · intro h'
      unfold a;rw [dif_pos ⟨hi,h'⟩]
      exact Finset.mem_image_of_mem _ (l ..)
    · exact fun hn => dif_neg (fun z => hn z.2)
  refine ⟨a,H,?_,avg_price e ?_⟩
  · intro i hi u
    unfold a;rw [dif_pos ⟨hi,u⟩]
    exact (m _ (corner_mem hi) _ (w _ _) (v _ _)).1
  · intro f x hx
    have d₁ := corner_mem (key_mem f)
    by_cases e : inside (last j) (key j f)
    · unfold a;rw [dif_pos ⟨key_mem f,e⟩]
      have a₁ := (m _ d₁ _ (w _ d₁) (v _ d₁)).2
      have a₂ := (m _ (Q_in (FHE.cell_Q j f hx)) _ d₁
        ((dist_comm ..).trans_lt ((key_near hx).trans_lt r))).2
      simp only [Function.comp_apply] at a₁ a₂ ⊢
      linarith only [a₁,a₂]
    · rw [(H _ (key_mem f)).2 e,qzero h]
      exact add_nonneg (t.nn _) (by positivity)

#print axioms alphabet
end FH.G22
