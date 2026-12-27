import FH.R22_Energy
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
def Represents (cs : ℕ → Case) (ws : ℕ → Wit) (U : Ultrafilter Trial) (J : Vec → Vec) :=
  FHE.L2v FHE.Q J ∧ ∀ f, Continuous f → FHE.ip FHE.Q J f = limit cs ws U f

theorem one_probe (h : Series rk cs ws es n U Z) (v : Represents cs ws U J)
    (hf : Continuous f) (e : 0 < ε) :
    ∀ᶠ j in (scales : Filter ℕ), ∀ᶠ w in (U : Filter Trial),
      |evalAt cs ws f j w - FHE.ip FHE.Q J f| ≤ ε := by
  have l := (h.approach hf)
  have p : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp l _ p] with j y
  filter_upwards [Metric.tendsto_nhds.mp (h.tend hf j) _ p] with w z
  rw [Real.dist_eq] at y z
  rw [v.2 f hf]
  exact (abs_sub_le _ _ _).trans ((add_le_add z.le y.le).trans_eq (by ring))

theorem all_probes (h : Series rk cs ws es n U Z) (v : Represents cs ws U J)
    (d : 0 < δ) (e : 0 < ε) (o : Fin 3) :
    ∃ j, 3/2^j ≤ δ ∧ ∀ᶠ w in (U : Filter Trial), ∀ R, Nested (ws w.1).Q R →
      ∃ a b, Guard (ws w.1).Q R δ a b ∧
        |evalAt cs ws (probe δ a b o) j w - FHE.ip FHE.Q J (probe δ a b o)| ≤ ε := by
  obtain ⟨T,u⟩ := G22.net d
  have a := invpow.const_mul 3
  rw [mul_zero] at a
  have b : ∀ᶠ j in (scales : Filter ℕ), ∀ q ∈ T ×ˢ T, ∀ᶠ w in (U : Filter Trial),
      |evalAt cs ws (probe δ q.1 q.2 o) j w - FHE.ip FHE.Q J (probe δ q.1 q.2 o)| ≤ ε :=
    (eventually_all_finset _).mpr fun _ _ => one_probe h v (continuous_probe ..) e
  obtain ⟨j,m,x⟩ := ((a.eventually (ge_mem_nhds d)).filter_mono toward |>.and b).exists
  refine ⟨j,by rwa [div_eq_mul_inv],?_⟩
  filter_upwards [(eventually_all_finset _).mpr x,
    h.selected.top.eventually (h.data.top.eventually_ge_atTop 256)] with w y z R r
  have hq : H22.Thick (ws w.1).Q :=
    ⟨(h.cube w.1).1,by rw [(h.cube w.1).2];exact z⟩
  obtain ⟨a1,a2⟩ := r.zone hq
  obtain ⟨a,ma,_,ha⟩ := u _ a1
  obtain ⟨b,mb,_,hb⟩ := u _ a2
  exact ⟨a,b,⟨d,ha,hb⟩,y (a,b) (Finset.mem_product.mpr ⟨ma,mb⟩)⟩

#print axioms all_probes
end FH.R22
