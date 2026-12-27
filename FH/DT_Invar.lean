/-
The unnormalized torus law has a uniform multiplicative bound under a change in ordered move times. Only changed labels are charged.
-/
import FH.DT_ShiftPot
import FH.DT_Flux
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

open Classical FHG
variable {m n : ℕ} {w : Word} {ts us : Fin n → ℝ} {ev : Fin n → FreeEvent} {T : Finset (Fin n)}

theorem occ_conserved (hd : b₀ ∣ m) (hm : 0 < m) (ht : StrictMono ts)
    (mv : ∀ i, Mv m (ev i)) (hr : run (bT m ts ev) w = some w) :
    occupation (cubeBox (m / b₀)) w ((tH w ts ev).timed m) = m * (count (bxS m (0,0)) w : ℝ) := by
  have hm2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd hm hd)
  let L := bT m ts ev
  have iR : ∀ a ∈ L, ∀ u ∈ a.us, u.x ∈ bxS m (0,0) := fun a ha u hu => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.1 hu
    exact red_bx hm _
  have one : ∀ x, One L x := fun x a ha => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 ha
    exact unit_one hm2 _ _ (fun u v h => h) x
  have dst : ∀ x, Dst L x := fun x => List.pairwise_ofFn.2 fun i j h _ _ => (ht h).ne
  have eT : chron L = L := chron_bT ht
  have cn : ∀ t, count (bxS m (0,0)) (wordAt w L t) = count (bxS m (0,0)) w := by
    intro t
    have ws := fun x => wordAt_site one dst (fun x => by rw [eT]; exact ⟨_, (run_iff _ _ _).1 hr x⟩) t x
    rw [eT] at ws
    unfold count; rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have a1 := TV_sum (fun _ => 1) (L.filter fun a => decide (a.t ≤ t))
      fun a ha => iR a (List.mem_of_mem_filter ha)
    rw [show ∑ x ∈ bxS m (0,0), ((wordAt w L t x).n - (w x).n) =
        ∑ x ∈ bxS m (0,0), 1 * ((TV (L.filter fun a => decide (a.t ≤ t)) x).map
          fun q => q.2.2.1.n - q.2.1.n).sum from Finset.sum_congr rfl fun x _ => by
      rw [one_mul, TV_filter L (fun r => decide (r ≤ t)) x]; exact (chain_net _ _ _ (ws x).symm).symm, a1]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_filter ha)
    obtain ⟨x,o,a,b,a',b',hi,_,ho⟩ := mv i
    have := ord_cons ho
    dsimp only; rw [hi]
    simp only [tunits, FreeEvent.units, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linarith
  unfold occupation; rw [cube_sites hd hm,(cube_len hd hm).1,(cube_len hd hm).2,timed_bT ht mv]
  change (∫ t in (0:ℝ)..m, (count (bxS m (0,0)) (wordAt w L t):ℝ)) = _
  simp only [cn]; rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]

theorem w_shift {ε : ℝ} {Φp : State → ℕ → MPot} {S : State}
    (pf : FHG.PotOkM ε (Φp S m)) (hd : b₀ ∣ m) (hm : 0 < m)
    (P : Params) (b : V3_D) (x : Word) (ev : Fin n → FreeEvent)
    (hs : ts ∈ simplex (cubeBox (m / b₀)) n) (r : Retime m ts us T) :
    wT P (tor Φp S) m b x ev ts ≤ er (Real.exp (costTime * T.card)) * wT P (tor Φp S) m b x ev us := by
  have hm2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd hm hd)
  obtain ⟨mono,rng⟩ := hs
  rw [(cube_len hd hm).1,(cube_len hd hm).2] at rng
  unfold wT
  split
  next h =>
    have mv : ∀ i, Mv m (ev i) := fun i => by
      obtain ⟨x,o,a,b,a',b',e,u,t⟩ := h.1 i
      rw [cube_sites hd hm] at u
      exact ⟨x,o,a,b,a',b',e,u,t⟩
    have hx := h.2
    rw [timed_bT mono mv] at hx
    have hy := (run_bT_time x us ts ev m).trans hx
    have D := dt_of hm mono rng mv hx
    have z := tor_diff pf hm2 r D (r.dt hm mv hx) mv
    rw [if_pos ⟨h.1,by rw [timed_bT r.mono mv]; exact hy⟩,
      occ_conserved hd hm mono mv hx,occ_conserved hd hm r.mono mv hy,
      ← ENNReal.ofReal_mul (by positivity),mul_left_comm (Real.exp _),← Real.exp_add]
    have τ := P.hτ
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity))
  · exact zero_le _

end FH.DT
#print axioms FH.DT.w_shift
