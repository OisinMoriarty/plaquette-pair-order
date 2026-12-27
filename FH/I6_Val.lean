/-
I6_Val. Item 8 at one retained history: the joining term u{0,1,3} A' summed over
all bonds and bins is the value of the coefficients `V8`, up to the edge bins.
-/
import FH.I6_Eight

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.I6
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.J86M
open FH.V84K (LDom Tz DenLoc ZeroT cl_units)
open FH.Q84.Need (cutO cutV)
open FH.I1 (Relates gz loc part Part side W1 W1_nn)
open FH.K8 (dc dc_mem)
open FH.K9 (ucell)
open RQ (EarlierT)

theorem gz_sum {J : ℕ} [NeZero J] {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (s : Bool) (G : ℕ → ℝ → ℝ → ℝ) (l : Fin (m^2)) :
    ∑ κ : Fin J, ∑ z, gz J m s κ z (G κ) l = G (ucell J m l) (loc J m (ucell J m l) l) (loc J m (ucell J m l) (l+1)) := by
  have lt := FH.K9.ucell_lt (jp (J := J)) hm hd l.isLt
  rw [Finset.sum_eq_single (⟨ucell J m l, lt⟩ : Fin J)]
  · rw [Finset.sum_eq_single (side J m s (ucell J m l) l)]
    · unfold gz; rw [if_pos]; simp [part]
    · intro z _ hz
      unfold gz; rw [if_neg]
      intro h; exact hz (Finset.mem_filter.1 h).2.2.symm
    · simp
  · intro κ _ hκ
    refine Finset.sum_eq_zero fun z _ => ?_
    unfold gz; rw [if_neg]
    intro h; exact hκ (Fin.ext (Finset.mem_filter.1 h).2.1.symm)
  · simp

theorem lab {S T K Z : Type} [Fintype S] [Fintype T] [Fintype K] [Fintype Z] [DecidableEq T] (g : S → Z → S → ℂ) (F : S → Z → S → S → T → K → ℂ) (p q : K → T) :
    ∑ i : ((S × T) × Z) × ((S × T) × (S × T)), g i.1.1.1 i.1.2 i.2.1.1 * (∑ k, if p k = i.1.1.2 ∧ q k = i.2.1.2 then F i.1.1.1 i.1.2 i.2.1.1 i.2.2.1 i.2.2.2 k else 0) =
      ∑ e : S × Z, ∑ x, ∑ y, g e.1 e.2 x * ∑ κ, ∑ k, F e.1 e.2 x y κ k := by
  have r (e : S × Z) (x y : S) (κ : T) (k : K) : F e.1 e.2 x y κ k = ∑ i, ∑ j, if p k = i ∧ q k = j then F e.1 e.2 x y κ k else 0 := (once _ _ _).symm
  simp_rw [Finset.mul_sum]
  conv_rhs =>
    enter [2, e, 2, x, 2, y, 2, κ, 2, k]
    rw [r e x y κ k, Finset.mul_sum]
    enter [2, i]
    rw [Finset.mul_sum]
  have h := Fintype.sum_equiv (⟨fun z => ((z.1.1.1.1,z.1.1.2),z.1.2.1.1,z.1.2.2.1,z.1.2.2.2,z.2,z.1.1.1.2,z.1.2.1.2),
    fun z => ((((z.1.1,z.2.2.2.2.2.1),z.1.2),((z.2.1,z.2.2.2.2.2.2),(z.2.2.1,z.2.2.2.1))),z.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ :
      (((S × T) × Z) × ((S × T) × (S × T))) × K ≃ (S × Z) × S × S × T × K × T × T)
    (fun z => g z.1.1.1.1 z.1.1.2 z.1.2.1.1 * (if p z.2 = z.1.1.1.2 ∧ q z.2 = z.1.2.1.2 then F z.1.1.1.1 z.1.1.2 z.1.2.1.1 z.1.2.2.1 z.1.2.2.2 z.2 else 0))
    (fun z => g z.1.1 z.1.2 z.2.1 * (if p z.2.2.2.2.1 = z.2.2.2.2.2.1 ∧ q z.2.2.2.2.1 = z.2.2.2.2.2.2 then F z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 else 0))
    fun _ => rfl
  simpa only [Fintype.sum_prod_type] using h

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ} {h₂ : 2 ≤ d} {Cs δ₀ : ℝ}
local notation "𝐐" => path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂
local notation "ρ₃" => FH.W17.ro3 b ε hor d h₂
local notation "τ₃" => FH.W17.ve3 b ε hor d h₂

variable (b ε P hor c R₀ N h₂) in
/-- weights of the current w over the bins of the part z of the cell κ -/
def gw (m : ℕ) (s : Bool) (κ : ℕ) (z : Fin 3) (w : Link d → ℝ) (γ : HB d J) (l : Fin (m^2)) : ℝ :=
  gz J m s κ z (fun s t => (𝐐).X (𝐐).A w κ s t γ) l

theorem gw_sub (m : ℕ) (s : Bool) (κ : ℕ) (z : Fin 3) (w w' : Link d → ℝ) (γ : HB d J) (l : Fin (m^2)) :
    gw b ε P hor c R₀ N h₂ m s κ z (fun e => w e - w' e) γ l = gw b ε P hor c R₀ N h₂ m s κ z w γ l - gw b ε P hor c R₀ N h₂ m s κ z w' γ l := by
  unfold gw gz HR.Path.X
  split_ifs
  · rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

variable (b ε P hor c R₀ N) in
/-- the coefficient of a label -/
def V8 (h₂ : 2 ≤ d) (f : Link d → HI.Site d → ℝ) (m : ℕ) (ctr : HI.Site d) (α : (Interface.scalN b ε P hor d J c R₀ N).ι) (i : AVV d J) (γ : HB d J) : ℂ :=
  avB fun s s' => Complex.I * ∑ k : Fin (m^2), if dc J (lft J (m^2) k) = i.1.1.2 ∧ dc J (V84S.pt J m 1 s k) = i.2.1.2 then
    ∑ l, (gw b ε P hor c R₀ N h₂ m s' i.2.2.2 0 (fun e => f e i.2.2.1 - f e ctr) γ l : ℂ) *
      tr b ε P hor c R₀ N h₂ m s s' k l α (idx i.1).1 i.2.1.1 i.2.2.1 γ else 0

variable (b ε P hor c R₀ N) in
/-- one part of the bins -/
def Pz (h₂ : 2 ≤ d) (m : ℕ) (s s' : Bool) (κ : ℕ) (z : Fin 3) (w : Link d → ℝ) (α : (Interface.scalN b ε P hor d J c R₀ N).ι) (e : Link d) (x y : HI.Site d) (γ : HB d J) : ℂ :=
  ∑ k : Fin (m^2), ∑ l, (gw b ε P hor c R₀ N h₂ m s' κ z w γ l : ℂ) * tr b ε P hor c R₀ N h₂ m s s' k l α e x y γ

variable (b ε P hor c R₀ N) in
/-- the edge bins -/
def Er [Fintype (Lab' b ε P hor d J c R₀ N)] (h₂ : 2 ≤ d) (f : Link d → HI.Site d → ℝ) (m : ℕ) (γ : HB d J) : ℂ :=
  avB fun s s' => Complex.I * ∑ α : Lab' b ε P hor d J c R₀ N, ∑ e, ∑ x, ∑ y, (f e x : ℂ) * ∑ κ : Fin J,
    (Pz b ε P hor c R₀ N h₂ m s s' κ 1 (fun e => f e y) α.1 e x y γ + Pz b ε P hor c R₀ N h₂ m s s' κ 2 (fun e => f e y) α.1 e x y γ)

/-! ### zero sums and supports -/
/-- the hypotheses on the functions at the cut families -/
structure Fun (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) (h₂ : 2 ≤ d) (m : ℕ) : Prop where
  ev : FH.K9.EvLoc b ε P hor d J c R₀ N
  den : DenLoc b ε P hor d J c R₀ N
  zero : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), ZeroT b ε P hor d J c R₀ N (Readout.sample u hu) (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2)))
    (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2)))

theorem tr_zero {m : ℕ} (G : Fun b ε P hor d J c R₀ N h₂ m) (s s' : Bool) (k l : Fin (m^2)) (α) (e : Link d) (x : HI.Site d) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    ∑ y, tr b ε P hor c R₀ N h₂ m s s' k l α e x y γ = 0 := by
  have h := (C86Z.zeroSum_iff.1 (G.zero (u4 J m s s' k l) (u4_mem J m s s' k l) α γ hγ ∅ true)) 3
  have h' := congrArg (fun A : Jet _ => A ![some (.inr (k,((0 : Fin 3),e))), some (.inl (false,vP d x)), none, none]) h
  dsimp only at h'
  rw [hit_apply, if_pos (show (![some (.inr (k,((0 : Fin 3),e))), some (.inl (false,vP d x)), none, none] : Slot (Coord Bool (Pl d) (Fin (m^2) × FH.W17.Ev3 d))) 3 = none from rfl), ← Equiv.sum_comp (vP d)] at h'
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) h'
  unfold tr tri cr
  congr 1
  funext j; fin_cases j <;> rfl

theorem tr_ev {m : ℕ} (G : Fun b ε P hor d J c R₀ N h₂ m) (hm : 0 < m) (hd : J ∣ m) (s s' : Bool) (k l : Fin (m^2)) (α : Lab' b ε P hor d J c R₀ N) (e : Link d) (x y : HI.Site d)
    {γ : HB d J} (hγ : γ ∈ Tz d J) (F) (hF) (h : ((e.fst, dc J (lft J (m^2) k)) : J86.Cell d J) ∉ (book F hF).X α) :
    tr b ε P hor c R₀ N h₂ m s s' k l α.1 e x y γ = 0 := by
  have sl := FH.W17.slopes3 (b := b) (ε := ε) (hor := hor) (d := d) h₂
  exact G.ev _ _ _ _ _ _ (FH.K8.near_cut (a := fun e : Link d => ((0 : Fin 3),e)) sl.ao sl.av (FH.W14.coupA_local b ε hor d h₂) (by positivity) (dvd_pow hd two_ne_zero) k e) α.1
    (fun hc => h (cl_units hc)) γ hγ ∅ _ ⟨0, rfl⟩

theorem tr_x {m : ℕ} (G : Fun b ε P hor d J c R₀ N h₂ m) (s s' : Bool) (k l : Fin (m^2)) (α : Lab' b ε P hor d J c R₀ N) (e : Link d) (x y : HI.Site d)
    {γ : HB d J} (hγ : γ ∈ Tz d J) (F) (hF) (h : ((x, dc J (V84S.pt J m 1 s k)) : J86.Cell d J) ∉ (book F hF).X α) :
    tr b ε P hor c R₀ N h₂ m s s' k l α.1 e x y γ = 0 := by
  have um := u4_mem J m s s' k l
  have g := dc_mem (J := J) (um false).1 (um false).2
  exact G.den _ um _ _ false (vP d x) _ g.1 g.2 α.1 (fun hc => h (cl_units hc)) γ hγ ∅ _ ⟨1, rfl⟩

theorem tr_y {m : ℕ} (G : Fun b ε P hor d J c R₀ N h₂ m) (s s' : Bool) (k l : Fin (m^2)) (α : Lab' b ε P hor d J c R₀ N) (e : Link d) (x y : HI.Site d)
    {γ : HB d J} (hγ : γ ∈ Tz d J) (F) (hF) {κ : Fin J} (hl : l ∈ part J m s' κ 0) (h : ((y, κ) : J86.Cell d J) ∉ (book F hF).X α) :
    tr b ε P hor c R₀ N h₂ m s s' k l α.1 e x y γ = 0 := by
  have um := u4_mem J m s s' k l
  have g := FH.I1.inner_time (s := s') κ.isLt hl
  exact G.den _ um _ _ true (vP d y) κ g.1 g.2 α.1 (fun hc => h (cl_units hc)) γ hγ ∅ _ ⟨3, rfl⟩

/-- V8 vanishes off the labels -/
theorem V8_off {m : ℕ} (G : Fun b ε P hor d J c R₀ N h₂ m) (hm : 0 < m) (hd : J ∣ m) (f : Link d → HI.Site d → ℝ) (ctr) (α : Lab' b ε P hor d J c R₀ N) (i : AVV d J)
    {γ : HB d J} (hγ : γ ∈ Tz d J) (F) (hF) (h : i ∉ avvLabels ((book F hF).X α)) : V8 b ε P hor c R₀ N h₂ f m ctr α.1 i γ = 0 := by
  obtain ⟨⟨⟨e1,κ1⟩,dir⟩,⟨x,κx⟩,⟨y,κ⟩⟩ := i
  have z (s s' : Bool) : (∑ k : Fin (m^2), if dc J (lft J (m^2) k) = κ1 ∧ dc J (V84S.pt J m 1 s k) = κx then
    ∑ l, (gw b ε P hor c R₀ N h₂ m s' κ 0 (fun e => f e y - f e ctr) γ l : ℂ) *
      tr b ε P hor c R₀ N h₂ m s s' k l α.1 (e1,dir) x y γ else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · obtain ⟨rfl,rfl⟩ := hk
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases c1 : ((e1, dc J (lft J (m^2) k)) : J86.Cell d J) ∈ (book F hF).X α
      · by_cases c2 : ((x, dc J (V84S.pt J m 1 s k)) : J86.Cell d J) ∈ (book F hF).X α
        · have c3 : ((y,κ) : J86.Cell d J) ∉ (book F hF).X α := fun c3 => h (by simp [avvLabels, bonds, vvLabels, c1, c2, c3])
          by_cases hl : l ∈ part J m s' κ 0
          · rw [tr_y G s s' k l α _ x y hγ F hF hl c3, mul_zero]
          · unfold gw gz; rw [if_neg hl]; simp
        · rw [tr_x G s s' k l α _ x y hγ F hF c2, mul_zero]
      · rw [tr_ev G hm hd s s' k l α (e1,dir) x y hγ F hF c1, mul_zero]
    · rfl
  unfold V8 avB
  simp only [idx]
  simp only [z]
  simp

/-- the sum over the labels -/
theorem V8_sum {m : ℕ} (f : Link d → HI.Site d → ℝ) (ctr) (α : (Interface.scalN b ε P hor d J c R₀ N).ι) (γ : HB d J) :
    ∑ i : AVV d J, (f (idx i.1).1 i.2.1.1 : ℂ) * V8 b ε P hor c R₀ N h₂ f m ctr α i γ =
      avB fun s s' => Complex.I * ∑ e, ∑ x, ∑ y, (f e x : ℂ) * ∑ κ : Fin J, Pz b ε P hor c R₀ N h₂ m s s' κ 0 (fun e => f e y - f e ctr) α e x y γ := by
  unfold V8
  simp only [avB_mul]
  rw [avB_sum]
  congr 1
  funext s s'
  simp only [mul_left_comm _ Complex.I]
  rw [← Finset.mul_sum]
  congr 1
  exact lab (fun e z x => (f (e,z) x : ℂ)) (fun e z x y κ k => ∑ l, (gw b ε P hor c R₀ N h₂ m s' (κ : Fin J) 0 (fun e => f e y - f e ctr) γ l : ℂ) *
      tr b ε P hor c R₀ N h₂ m s s' k l α (e,z) x y γ) (fun k => dc J (lft J (m^2) k)) fun k => dc J (V84S.pt J m 1 s k)

/-! ### the identity -/
theorem Pz_center {m : ℕ} (G : Fun b ε P hor d J c R₀ N h₂ m) (s s' : Bool) (κ : ℕ) (z : Fin 3) (f : Link d → HI.Site d → ℝ) (ctr) (α) (e : Link d) (x : HI.Site d)
    {γ : HB d J} (hγ : γ ∈ Tz d J) :
    ∑ y, Pz b ε P hor c R₀ N h₂ m s s' κ z (fun e => f e y) α e x y γ = ∑ y, Pz b ε P hor c R₀ N h₂ m s s' κ z (fun e => f e y - f e ctr) α e x y γ := by
  have h : ∑ y, Pz b ε P hor c R₀ N h₂ m s s' κ z (fun e => f e ctr) α e x y γ = 0 := by
    unfold Pz
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.mul_sum, tr_zero G s s' k l α e x hγ, mul_zero]
  have h' (y : HI.Site d) : Pz b ε P hor c R₀ N h₂ m s s' κ z (fun e => f e y - f e ctr) α e x y γ =
      Pz b ε P hor c R₀ N h₂ m s s' κ z (fun e => f e y) α e x y γ - Pz b ε P hor c R₀ N h₂ m s s' κ z (fun e => f e ctr) α e x y γ := by
    unfold Pz
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [gw_sub]; push_cast; ring
  simp only [h', Finset.sum_sub_distrib, h, sub_zero]

/-- all bins of the singleton current, by cells and parts -/
theorem cur_split {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (s s' : Bool) (w : Link d → ℝ) (α) (e : Link d) (x y : HI.Site d) (γ : HB d J) :
    ∑ k : Fin (m^2), ∑ l : Fin (m^2), (∑ e', (w e' : ℂ) * ((𝐐).inc (𝐐).A e' (ucell J m l) (loc J m (ucell J m l) l) (loc J m (ucell J m l) (l+1)) γ : ℂ)) *
      tr b ε P hor c R₀ N h₂ m s s' k l α e x y γ =
    ∑ κ : Fin J, (Pz b ε P hor c R₀ N h₂ m s s' κ 0 w α e x y γ + (Pz b ε P hor c R₀ N h₂ m s s' κ 1 w α e x y γ + Pz b ε P hor c R₀ N h₂ m s s' κ 2 w α e x y γ)) := by
  have h (l : Fin (m^2)) : ∑ e', (w e' : ℂ) * ((𝐐).inc (𝐐).A e' (ucell J m l) (loc J m (ucell J m l) l) (loc J m (ucell J m l) (l+1)) γ : ℂ) =
      ∑ κ : Fin J, ((gw b ε P hor c R₀ N h₂ m s' κ 0 w γ l : ℂ) + ((gw b ε P hor c R₀ N h₂ m s' κ 1 w γ l : ℂ) + (gw b ε P hor c R₀ N h₂ m s' κ 2 w γ l : ℂ))) := by
    have g := gz_sum hm hd s' (fun κ s t => (𝐐).X (𝐐).A w κ s t γ) l
    simp only [Fin.sum_univ_three] at g
    have g' := congrArg (fun x : ℝ => (x : ℂ)) g
    refine Eq.trans ?_ (g'.symm.trans ?_)
    · unfold HR.Path.X; push_cast; rfl
    · unfold gw; push_cast; simp only [add_assoc]
  simp only [h, Finset.sum_mul, add_mul]
  unfold Pz
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_comm) ?_
  rw [Finset.sum_comm]

/-- the value of the coefficients of one function -/
theorem val8_eq {m : ℕ} (G : Fun b ε P hor d J c R₀ N h₂ m) (hm : 0 < m) (hd : J ∣ m) (f : Link d → HI.Site d → ℝ)
    (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) {γ : HB d J} (hγ : γ ∈ Tz d J) (α : Lab' b ε P hor d J c R₀ N) :
avvValue (𝐐) f (book F hF : J86.Book d J (Lab' b ε P hor d J c R₀ N)) α (V8 (J := J) b ε P hor c R₀ N h₂ f m ((book F hF : J86.Book d J (Lab' b ε P hor d J c R₀ N)).center α).1 α.1) γ =
      avB fun s s' => Complex.I * ∑ e, ∑ x, ∑ y, (f e x : ℂ) * ∑ κ : Fin J, Pz b ε P hor c R₀ N h₂ m s s' κ 0 (fun e => f e y - f e ((book F hF : J86.Book d J (Lab' b ε P hor d J c R₀ N)).center α).1) α.1 e x y γ := by
  rw [← V8_sum]
  unfold avvValue
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [V8_off G hm hd f _ α i hγ F hF hi, mul_zero]


/-- the algebra of Item 8, for abstract coefficients -/
theorem alg8 {A E X K T : Type} [Fintype A] [Fintype E] [Fintype X] [Fintype K] [Fintype T] (g : E → X → ℂ)
    (t : Bool → Bool → A → E → K → K → X → X → ℂ) (cc : E → K → ℂ) (Pa Pb Pc P0 : Bool → Bool → A → E → X → X → T → ℂ)
    (hs : ∀ s s' α e x y, ∑ k, ∑ l, (∑ e', g e' y * cc e' l) * t s s' α e k l x y = ∑ κ, (Pa s s' α e x y κ + (Pb s s' α e x y κ + Pc s s' α e x y κ)))
    (hc : ∀ s s' α e x κ, ∑ y, Pa s s' α e x y κ = ∑ y, P0 s s' α e x y κ)
    (Y : Bool → Bool → E → E → K → K → ℂ)
    (hY : ∀ s s' e e' k l, Y s s' e e' k l = Complex.I * ((∑ α, ∑ x, ∑ y, g e x * (g e' y * t s s' α e k l x y)) * cc e' l)) :
    avB (fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, Y s s' e e' k l) =
      ∑ α, avB (fun s s' => Complex.I * ∑ e, ∑ x, ∑ y, g e x * ∑ κ, P0 s s' α e x y κ) +
        avB fun s s' => Complex.I * ∑ α, ∑ e, ∑ x, ∑ y, g e x * ∑ κ, (Pb s s' α e x y κ + Pc s s' α e x y κ) := by
  rw [avB_sum, ← avB_add]
  congr 1
  funext s s'
  simp only [hY]
  have pull (X : E → E → K → K → ℂ) : ∑ e, ∑ e', ∑ k, ∑ l, Complex.I * X e e' k l = Complex.I * ∑ e, ∑ e', ∑ k, ∑ l, X e e' k l := by
    simp only [Finset.mul_sum]
  rw [pull, ← Finset.mul_sum, ← mul_add]
  congr 1
  rw [reo g g (t s s') cc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hs, Finset.sum_add_distrib, mul_add]
  congr 1
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun κ _ => hc s s' α e x κ

/-- **Item 8 at one history** -/
theorem eight_eq [Fintype (Lab' b ε P hor d J c R₀ N)] (H : Reg b ε P hor d J c R₀ A N h₂ Cs δ₀) {m : ℕ} (G : Fun b ε P hor d J c R₀ N h₂ m)
    (hm : 0 < m) (hd : J ∣ m) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (γ : HB d J) (hγ : γ ∈ Tz d J) :
    avB (fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, I4 b ε P hor (J := J) c R₀ ρ₃ τ₃ N f o (fun e => (0,e)) m s s' e e' k l 8 γ) =
      ∑ α : Lab' b ε P hor d J c R₀ N, avvValue (𝐐) f (book F hF : J86.Book d J (Lab' b ε P hor d J c R₀ N)) α
        (V8 (J := J) b ε P hor c R₀ N h₂ f m ((book F hF : J86.Book d J (Lab' b ε P hor d J c R₀ N)).center α).1 α.1) γ +
        Er b ε P hor c R₀ N h₂ f m γ :=
  (alg8 (fun e x => (f e x : ℂ)) (fun s s' (α : Lab' b ε P hor d J c R₀ N) e k l x y => tr b ε P hor c R₀ N h₂ m s s' k l α.1 e x y γ)
    (fun e' l => ((𝐐).inc (𝐐).A e' (ucell J m l) (loc J m (ucell J m l) l) (loc J m (ucell J m l) (l+1)) γ : ℂ))
    (fun s s' α e x y (κ : Fin J) => Pz b ε P hor c R₀ N h₂ m s s' κ 0 (fun e => f e y) α.1 e x y γ)
    (fun s s' α e x y κ => Pz b ε P hor c R₀ N h₂ m s s' κ 1 (fun e => f e y) α.1 e x y γ)
    (fun s s' α e x y κ => Pz b ε P hor c R₀ N h₂ m s s' κ 2 (fun e => f e y) α.1 e x y γ)
    (fun s s' α e x y κ => Pz b ε P hor c R₀ N h₂ m s s' κ 0 (fun e => f e y - f e ((book F hF : J86.Book d J (Lab' b ε P hor d J c R₀ N)).center α).1) α.1 e x y γ)
    (fun s s' α e x y => cur_split hm hd s s' (fun e => f e y) α.1 e x y γ)
    (fun s s' α e x κ => Pz_center G s s' κ 0 f _ α.1 e x hγ)
    (fun s s' e e' k l => I4 b ε P hor (J := J) c R₀ ρ₃ τ₃ N f o (fun e => (0,e)) m s s' e e' k l 8 γ)
    fun s s' e e' k l => i4_eight H f o hm hd s s' e e' k l γ hγ).trans
  (congrArg (· + Er b ε P hor c R₀ N h₂ f m γ) (Finset.sum_congr rfl fun α _ => (val8_eq G hm hd f F hF hγ α).symm))
end FH.I6
#print axioms FH.I6.eight_eq
