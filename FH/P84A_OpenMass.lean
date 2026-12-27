/-
The torus integral of a graph with tests, opened at the time a+δ: at most the
diagonal of the loaded window of full period.
-/
import FH.P84A_MarkOpen
import FH.P84T_Wrap
import FH.P84T_Kernel
import FH.Proof_Arc
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
open P84T (Loose)
open FH.RiskH.Bridge (liftClock clock_pi_mp)
local notation "er" => ENNReal.ofReal
variable {d J n : ℕ} {a : ℤ} {δ ε : ℝ} {G : FHG.Graph} {i j k : PA.KT d}
  {P : Params} {Φ : FHG.MPot} {L ℓ : List Ev} {N : List Timed} {V : Box}

theorem lift_cycle (hJ : 0 < J) (V : Box) (t : ℝ) : liftClock V J t = cycleTime J V.t0 t := by
  have e : FH.PA.md J V.t0 = reduceTime J V.t0 := by
    have j : (J:ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
    unfold FH.PA.md reduceTime Int.fract
    field_simp
  unfold liftClock cycleTime
  rw [e]
  have := epoch_eq J V.t0
  congr 1
  linarith

/-- Turning the whole circle, for any symmetric integrand. -/
theorem turn_all [NeZero J] (V : Box) {U : Multiset Ev → ℝ≥0∞} (h : MM U) :
    FH.HX.Sh.J 0 J (fun M => U (M.map fun y => (cycleTime J V.t0 y.1,y.2))) =
      FH.HX.Sh.J V.t0 (V.t0+J) U := by
  have e (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
      (ms ts ev).map (fun y => (cycleTime J V.t0 y.1,y.2)) = ms (liftClock V J ∘ ts) ev := by
    unfold ms
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => by simp [lift_cycle (NeZero.pos J)]
  have m (n : ℕ) (ev : Fin n → FreeEvent) :
      (∫⁻ ts in Cb 0 J (Fin n), U ((ms ts ev).map fun y => (cycleTime J V.t0 y.1,y.2))) =
        ∫⁻ ts in Cb V.t0 (V.t0+J) (Fin n), U (ms ts ev) := by
    simp only [e]
    exact (clock_pi_mp (J:=J) V n).lintegral_comp (h n ev)
  have k : MM fun M => U (M.map fun y => (cycleTime J V.t0 y.1,y.2)) := by
    intro n ev
    simp only [e]
    exact (h n ev).comp (measurable_pi_lambda _ fun i =>
      (FH.RiskH.Bridge.clock_mp (J:=J) V).measurable.comp (measurable_pi_apply i))
  refine tsum_congr fun n => ?_
  have ef : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (ENNReal.mul_right_inj ef (ENNReal.natCast_ne_top _)).mp
  have o1 := ord (E:=FreeEvent) (fun M => U (M.map fun y : Ev => (cycleTime J V.t0 y.1,y.2)))
    k 0 (J:ℝ) n
  have o2 := ord U h V.t0 (V.t0+J) n
  exact o1.symm.trans ((tsum_congr fun ev => m n ev).trans o2)

/-- The nodes in the chart which opens at the seam. -/
def openNodes (d J : ℕ) (a : ℤ) (δ : ℝ) (G : FHG.Graph) : List Timed :=
  (physical G).map (alignTimed d J (seamBox a δ))

def turned (J : ℕ) (t : ℝ) (ℓ : List Ev) : List Ev := ℓ.map fun y => (cycleTime J t y.1,y.2)

theorem turned_sorted (hJ : 0 < J) (t : ℝ) (s : Srt ℓ) (r : ∀ y ∈ ℓ, 0 < y.1 ∧ y.1 < J) :
    ∃ L, Srt L ∧ L.Perm (turned J t ℓ) := by
  refine ⟨(turned J t ℓ).mergeSort fun x y => decide (x.1 ≤ y.1),?_,List.mergeSort_perm _ _⟩
  have p := List.mergeSort_perm (turned J t ℓ) fun x y => decide (x.1 ≤ y.1)
  have w := List.sorted_mergeSort (le:=fun x y : Ev => decide (x.1 ≤ y.1))
    (fun a b c h k => by simp only [decide_eq_true_eq] at *; exact h.trans k)
    (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _)
    (turned J t ℓ)
  have d : (turned J t ℓ).Pairwise fun x y => x.1 ≠ y.1 := by
    refine List.pairwise_map.mpr (s.imp_of_mem fun hx hy h e => ?_)
    have := r _ hx
    have := r _ hy
    exact h.ne (cycleTime_inj hJ t ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ e)
  have d' := p.symm.pairwise d fun h => h.symm
  exact (w.and d').imp fun h => lt_of_le_of_ne (of_decide_eq_true h.1) h.2

theorem open_actions (p : Place d J (seamBox a δ)) (hL : Srt L)
    (q : L.Perm (turned J (offset a δ) ℓ)) :
    opening d J (seamBox a δ) (base G ℓ) = slabT d (openNodes d J a δ G) L := by
  have e : (ℓ.map FH.HX.Cu.tmE).map (alignTimed d J (seamBox a δ)) = acts d (turned J (offset a δ) ℓ) := by
    unfold acts turned
    rw [List.map_map,List.map_map]
    refine List.map_congr_left fun y _ => ?_
    change (⟨cycleTime J (offset a δ) y.1,_,_⟩ : Timed) = ⟨_,_,_⟩
    congr 1
    refine List.map_congr_left fun u _ => ?_
    exact congrArg (fun x => (⟨x,u.a,u.a'⟩ : Unit1)) (seam_site p.pos _)
  unfold opening slabT base openNodes
  rw [List.map_append,e]
  refine FH.HX.Sh.chron_fib fun t => ?_
  rw [fib_append,fib_append]
  refine congrArg _ (fib_perm ((q.map _).symm) ?_ t)
  refine (q.map _).symm.pairwise_iff (fun h => h.symm) |>.mpr ?_
  exact List.pairwise_map.mpr (hL.imp fun h => h.ne)

theorem factor_perm (P : Params) (q : L.Perm (turned J δ ℓ)) : factor P L = factor P ℓ := by
  unfold factor
  rw [(q.map _).prod_eq,turned,List.map_map]
  congr 1

theorem heat_zero (P : Params) (ℓ : List Ev) : P84T.heat P 0 Fld.zero ℓ = er (factor P ℓ) := by
  have v : Fld.zero.vec = 0 := by
    funext x
    fin_cases x <;> rfl
  have t : P84T.twist Fld.zero ℓ = 1 := by
    unfold P84T.twist
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    simp [Fld.zero]
  unfold P84T.heat factor
  rw [t,mul_one,v]

theorem open_occ (p : Place d J (seamBox a δ)) {T : List Timed} (g : Regular d J T)
    (h : Indexed d J (seamBox a δ) T i j) :
    occupied d J T i = occOffset d a (a+J) δ (canonicalWord j) (opening d J (seamBox a δ) T) := by
  have n0 : R4.Nice ⟨perW j,opening d J (seamBox a δ) T⟩ := (g.opened p).nice (h.forward p g)
  have n1 : R4.Nice ⟨canonicalWord j,opening d J (seamBox a δ) T⟩ :=
    (g.opened p).nice (chain_canonical p.pos (opening_region p T) (h.forward p g))
  rw [← h.occ p g]
  unfold occupation occOffset
  have e : p.frame.t1 = offset (a+J) δ := by
    change a+δ+(J:ℝ) = ((a+J:ℤ):ℝ)+δ
    push_cast; ring
  rw [e]
  change ∫ t in offset a δ.._, _ = _
  refine intervalIntegral.integral_congr fun t _ => ?_
  have s : p.frame.sites = sites d := by
    ext x
    change x ∈ bxS d (0,0) ↔ _
    rw [mem_bxS,PA.mem_dom]
    simp
  rw [s]
  congr 1
  unfold FH.count
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [word_canonical n0 n1 t hx]

/-- The value of one history, against the window that starts at the seam. -/
theorem open_value (hΦ : FHGR.U.PotOkM ε Φ) (loose : Loose Φ) (even : Even d)
    (hd : 8 ≤ d) (dJ : d ≤ J) (lo : -(d:ℤ) < a) (hi : a < d) (δ0 : 0 < δ) (δ1 : δ < 1)
    (b : Based d J G) (P : Params)
    (q : L.Perm (turned J (offset a δ) ℓ)) (hL : Srt L)
    {ω : Word → List Timed → ℝ≥0∞} {c : ℝ≥0∞}
    (g : Regular d J (base G ℓ)) (ok : legal d ℓ)
    (h : Indexed d J (seamBox a δ) (base G ℓ) i j)
    (load : c ≤ ω (canonicalWord j) (opening d J (seamBox a δ) (base G ℓ))) :
    FHG.weightT P 0 Fld.zero Φ (P84T.path d J G i ℓ) * c ≤ er (Real.exp (18*(d:ℝ)^2)) *
      loaded P (marked Φ fun _ => liftM d J G.marks) d a (a+J) δ
        (openNodes d J a δ G) ω j j L := by
  have p := seam_place hd dJ lo hi δ0 δ1
  have e := open_energy hΦ loose even hd dJ lo hi δ0 δ1 b g h
  have oc := h.occ p g
  have run' := chain_canonical p.pos (opening_region p (base G ℓ)) (h.forward p g)
  have okL : legal d L := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (q.mem_iff.mp hy)
    exact ok z hz
  rw [P84T.weight_path le_rfl p.pos b,if_pos ⟨ok,h.closed⟩,loaded,
    ← open_actions p hL q,if_pos ⟨okL,run'⟩,factor_perm P q,heat_zero]
  have key : P84T.torusE P Fld.zero Φ d J G i ℓ ≤ 18*(d:ℝ)^2 +
      priceOffset P (marked Φ fun _ => liftM d J G.marks) d a (a+J) δ (canonicalWord j)
        (opening d J (seamBox a δ) (base G ℓ)) := by
    unfold P84T.torusE priceOffset
    rw [open_occ p g h,show Fld.zero.vec 2 = 0 from rfl,zero_mul,add_zero]
    linarith only [(abs_le.mp e).2]
  have x : FH.RiskF.expE (P84T.torusE P Fld.zero Φ d J G i ℓ) ≤ er (Real.exp (18*(d:ℝ)^2)) *
      er (Real.exp (priceOffset P (marked Φ fun _ => liftM d J G.marks) d a (a+J) δ
        (canonicalWord j) (opening d J (seamBox a δ) (base G ℓ)))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr key)
  refine (mul_le_mul' (mul_le_mul_left' x _) load).trans_eq ?_
  ac_rfl

theorem sum_int {ι X : Type} [MeasurableSpace X] (m : Measure X) (s : Finset ι)
    (f : ι → X → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ x, f i x ∂m ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (add_le_add_left ih _).trans (le_lintegral_add _ _)

theorem sum_J (f : PA.KT d → ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞) (x y : ℝ) :
    ∑ i, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx x y n, f i n ts ev ≤
      FH.HX.Sh.J x y (FH.HX.Sh.up fun n ts ev => ∑ i, f i n ts ev) := by
  rw [J_up,← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact ENNReal.tsum_le_tsum fun ev => sum_int _ _ _

theorem zero_edge (G : FHG.Graph) : FHG.edgeXT G Fld.zero.vec = 0 := by
  have v : Fld.zero.vec = 0 := by
    funext x
    fin_cases x <;> rfl
  rw [v]
  simp [FHG.edgeXT]

/-- The torus integral is at most the diagonal of one loaded window of full period. -/
theorem open_mass (hΦ : FHGR.U.PotOkM ε Φ) (loose : Loose Φ) (even : Even d)
    (hd : 8 ≤ d) (dJ : d ≤ J) (lo : -(d:ℤ) < a) (hi : a < d) (δ0 : 0 < δ) (δ1 : δ < 1)
    (b : Based d J G) (P : Params) {f : FHG.THist → ℝ≥0∞}
    {ω : Word → List Timed → ℝ≥0∞} (mω : LM ω)
    (load : ∀ ℓ i j, Srt ℓ → Generic J (seamBox a δ) G ℓ →
      Regular d J (base G ℓ) → Indexed d J (seamBox a δ) (base G ℓ) i j →
      f (P84T.path d J G i ℓ) ≤ ω (canonicalWord j) (opening d J (seamBox a δ) (base G ℓ))) :
    FHG.ZT P 0 Fld.zero Φ d J G f ≤ er (Real.exp (18*(d:ℝ)^2)) *
      ∑ j, loadedW P (marked Φ fun _ => liftM d J G.marks) d a (a+J) δ
        (openNodes d J a δ G) ω j j := by
  have hJ : 0 < J := by omega
  haveI : NeZero J := ⟨hJ.ne'⟩
  let Ψ := marked Φ fun _ => liftM d J G.marks
  let N := openNodes d J a δ G
  let C := er (Real.exp (18*(d:ℝ)^2))
  let U : Multiset Ev → ℝ≥0∞ := fun M => ∑ j, loadedS P Ψ d a (a+J) δ N ω j j M
  have mm (j : PA.KT d) := loadedS_mm (P:=P) (a:=a) (b:=a+J) (δ:=δ) (N:=N) (i:=j) (k:=j)
    (quiet hΦ fun _ => liftM d J G.marks) mω
  have mU : MM U := fun n ev => Finset.measurable_sum _ fun j _ => mm j n ev
  have total : FH.HX.Sh.J (offset a δ) (offset a δ+J) U =
      ∑ j, loadedW P Ψ d a (a+J) δ N ω j j := by
    unfold U loadedW
    rw [FH.DT.Charge.J_sum _ mm]
    have e : offset (a+J) δ = offset a δ+J := by unfold offset; push_cast; ring
    rw [e]
  have turn := turn_all (J:=J) (seamBox a δ) mU
  change _ = FH.HX.Sh.J (offset a δ) (offset a δ+J) U at turn
  change _ ≤ C * _
  rw [← total,← turn]
  have box (n : ℕ) : simplex (FHG.tbox d J) n = Sx 0 J n := by
    have t1 : (FHG.tbox d J).t1 = J := by simp [FHG.tbox,Box.t1,hJ]
    ext t
    simp only [simplex,Sx,t1]
    rfl
  unfold FHG.ZT
  have pre : er ((0:ℝ) ^ (Finset.univ.filter fun v => (G.node v).src ≠ 0).card *
      Real.exp (FHG.edgeXT G Fld.zero.vec)) ≤ 1 := by
    rw [zero_edge,Real.exp_zero,mul_one]
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ le_rfl zero_le_one)
  refine (mul_le_of_le_one_left' pre).trans ?_
  simp only [box]
  refine (sum_J (fun i n ts ev => FHG.weightT P 0 Fld.zero Φ ⟨d,J,perW i,G,⟨n,ts,ev⟩⟩ *
    f ⟨d,J,perW i,G,⟨n,ts,ev⟩⟩) 0 J).trans ?_
  have mT : MM fun M => U (M.map fun y => (cycleTime J (seamBox a δ).t0 y.1,y.2)) := by
    intro n ev
    have e (ts : Fin n → ℝ) :
        (ms ts ev).map (fun y => (cycleTime J (seamBox a δ).t0 y.1,y.2)) =
          ms (liftClock (seamBox a δ) J ∘ ts) ev := by
      unfold ms
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ => by simp [lift_cycle hJ]
    simp only [e]
    exact (mU n ev).comp (measurable_pi_lambda _ fun i =>
      (FH.RiskH.Bridge.clock_mp (J:=J) (seamBox a δ)).measurable.comp (measurable_pi_apply i))
  rw [← J_mul mT]
  let S : Set ℝ := {reduceTime J (seamBox a δ).t1} ∪ {t | t ∈ (physical G).map Timed.t}
  have cS : S.Countable :=
    (Set.countable_singleton _).union (List.finite_toSet _).countable
  refine J_le cS fun n ts ev ht hS => ?_
  rw [up_eq _ _ ht.1]
  let ℓ := lst ts ev
  have s : Srt ℓ := srt_ofFn ev ht.1
  have gen : Generic J (seamBox a δ) G ℓ := by
    refine ⟨?_,?_,?_⟩
    · intro y hy
      obtain ⟨r,rfl⟩ := List.mem_ofFn.1 hy
      exact ht.2 r
    · intro y hy
      obtain ⟨r,rfl⟩ := List.mem_ofFn.1 hy
      exact fun h => hS r (Or.inl h)
    · intro y hy p hp
      obtain ⟨r,rfl⟩ := List.mem_ofFn.1 hy
      exact fun h => hS r (Or.inr (List.mem_map.mpr ⟨p,hp,h.symm⟩))
  obtain ⟨L,hL,q⟩ := turned_sorted hJ (offset a δ) s gen.range
  have eM : (ms ts ev).map (fun y => (cycleTime J (seamBox a δ).t0 y.1,y.2)) = (L : Multiset Ev) := by
    rw [ms_list]
    exact (Multiset.coe_eq_coe.mpr q).symm
  rw [eM]
  have eU : U L = ∑ j, loaded P Ψ d a (a+J) δ N ω j j L :=
    Finset.sum_congr rfl fun j _ => loadedS_list hL
  rw [eU]
  have pth (i : PA.KT d) : (⟨d,J,perW i,G,⟨n,ts,ev⟩⟩ : FHG.THist) = P84T.path d J G i ℓ :=
    (P84T.path_lst d J G i ts ev).symm
  simp only [pth]
  by_cases ok : legal d ℓ
  swap
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ => ?_) (zero_le _)
    rw [P84T.weight_path le_rfl (by omega) b,if_neg (fun h => ok h.1),zero_mul]
  have g := regular (by omega) b gen s ok
  let v (j : PA.KT d) := C * loaded P Ψ d a (a+J) δ N ω j j L
  have one (i : PA.KT d) : FHG.weightT P 0 Fld.zero Φ (P84T.path d J G i ℓ) *
      f (P84T.path d J G i ℓ) ≤
        ∑ j, if Indexed d J (seamBox a δ) (base G ℓ) i j then v j else 0 := by
    by_cases r : run (primary d (base G ℓ)) (perW i) = some (perW i)
    · have h : Indexed d J (seamBox a δ) (base G ℓ) i (endIndex d J (seamBox a δ) (base G ℓ) i) :=
        ⟨r,rfl⟩
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _)
        (Finset.mem_univ (endIndex d J (seamBox a δ) (base G ℓ) i)))
      rw [if_pos h]
      exact open_value hΦ loose even hd dJ lo hi δ0 δ1 b P q hL g ok h (load ℓ _ _ s gen g h)
    · rw [P84T.weight_path le_rfl (by omega) b,if_neg (fun h => r h.2),zero_mul]
      exact zero_le _
  refine (Finset.sum_le_sum fun i _ => one i).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : ∃ i, Indexed d J (seamBox a δ) (base G ℓ) i j
  · obtain ⟨i,h⟩ := h
    exact (h.sum (fun _ => v j) g).le
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ => if_neg fun k => h ⟨i,k⟩) (zero_le _)

#print axioms open_value
#print axioms open_mass
end FH.P84A
