# Map from the paper to Lean

Every definition, lemma, proposition and theorem of the supplement, with the Lean declaration that states it and the one that proves it. **Match:** `exact` = same content; `weaker` = the text says less than Lean; `restructured` = the text combines or splits Lean statements. The judgement of the match is a reading by AI systems, not a Lean theorem.

## Main paper

| Place | Result | Lean statement | Lean proof |
|---|---|---|---|
| Definition 2.1 | Fermions | `FH.A.ann`, `FH.A.cre` | definitions |
| after 2.1 | Anticommutation relations | `FH.A.car_same`, `FH.A.car_ann`, `FH.A.car_mixed` | same |
| Definition 2.2 | Array | `FH.A.hraw`, `FH.A.TT`, `FH.A.WW`, `FH.A.Hel` | definitions |
| Definition 2.3 | Filling, ground average, pair operator | `FH.A.sector`, `FH.A.IsGround`, `FH.A.expect`, `FH.A.DD` | definitions |
| after 2.3 | A ground basis exists | `FH.AR.isGround_exists` | same |
| after 2.3 | The average does not depend on the basis | `FH.AR.ground_value_indep` | same; not used by the theorem |
| Definition 2.4 | The special link | `FH.A.IsRoot` | definition |
| after 2.4 | One root | `FH.S0.uniqueRoot` | same |
| after 2.4 | Numerical bounds for the root | `FH.A.A_1` | `FH.HX.A_1_proof` |
| Theorem 2.5 | Main theorem | `FH.S0.uniqueRoot`, `FH.A.Theorem_0_1` | `FH.Main.final` |
| Section 6 | Second statement | `FixedHopping.ROOT` | `Bridge.ROOT_holds` |
| Section 6 | Disconnected plaquettes | `Audit.Claim` | `Audit.disconnected_false` |
| Section 6 | Not empty | `Audit.not_vacuous` | same |
| Section 6 | No larger constant than 64 | `Audit.Claim` | `Audit.large_false` |

## Part A. From electrons to marked histories

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| A.a | Fock space | `FH.A.ann` | same | exact | definition |
| A.b | anticommutation relations | `FH.A.car_same`; `FH.A.car_ann`; `FH.A.car_mixed` | same | exact | injective rank needed for the two mixed relations only |
| A.c | electron Hamiltonian and pair operator | `FH.A.Hel`; `FH.A.DD` | same | exact | for L=2 every bond is counted twice |
| A.d | ground average | `FH.A.IsGround`; `FH.A.expect` | same | exact | 3*L^2/2 is natural-number division (no effect for even L); basis independence FH.AR.ground_value_indep is proved but NOT in the closure of FH.Main.final, so flagged with nolean |
| A.e | existence of the ground average | `FH.AR.isGround_exists` | same | exact | conjunct of FH.Main.final |
| A.f | local data, second-order entries, root | `FH.A.IsRoot` | same | exact |  |
| A.1 | local numbers | `FH.A.A_1` | `FH.HX.A_1_proof` | exact | only the digits of v_{ab,ab} shown are truncated from the Lean values |
| A.g | existence and uniqueness of the root | `FH.S0.uniqueRoot` | same | exact | conjunct of FH.Main.final |
| A.h | good local data | `FH.HI.Local.Good` | `FH.HX.A1_proof` | exact | tau is free (proof takes 1); d_*<=8 also stated |
| A.2 | one commutator | `FH.HX.Nm_br` | same | exact | used for A.4 only |
| A.3 | cancelling generator | `FH.PB.A3`; `FH.HX.SX_le` | same | exact |  |
| A.4 | two rotations | `FH.HX.SW`; `FH.HX.rot_D` | same | exact | constants not evaluated; tail is one term on the whole torus |
| A.i | second order on successes | `FH.HX.PA2P_ne`; `FH.HX.PA2P_eq` | same | exact | L>=3 |
| A.j | symmetries of the rotated Hamiltonian | `FH.P.gH_star`; `FH.P.gH_RM`; `FH.P.cov_gH` | same | exact |  |
| A.k | site basis | `FH.PA.SBas` | same | exact | a structure; existence is A.l |
| A.l | existence and use of the site basis | `FH.PB.sbas_exists`; `FH.PC.en_gap`; `FH.PA.q_le`; `FH.PA.ZexP_site` | same | exact |  |
| A.m | letters | `FH.PA.Lt`; `FH.PA.Lt.mat` | same | exact |  |
| A.5 | generator as a sum of letters | `FH.PB.A16_all`; `FH.PC.Og_entry`; `FH.PC.sand_of`; `FH.PC.X_facts`; `FH.PA.dsp_le`; `FH.R6.flow_le`; `FH.PC.mat_norms` | same | exact | least flow is an infimum over naturals, 0 if no flow exists; the proof constructs a flow |
| A.6 | reordering sign | `FH.PB.A6S` | `FH.PC.A6S_of` | exact |  |
| A.n | marked configurations | `FH.AR.Sys`; `FH.AR.Valid`; `FH.AR.foot` | same | exact |  |
| A.o | weights | `FH.PA.swF`; `FH.AR.GamZ`; `FH.PA.GZ` | same | exact |  |
| A.p | absolute weight | `FH.PA.swF_le` | same | exact |  |
| A.7 | exact expansion | `FH.PD.A7S3` | `FH.PE.A7S3_all` | exact | FH.PB.A7S is an older statement that is not the one proved |
| A.8 | absolute bound | `FH.PC.A8.foot_total`; `FH.PC.A8.rate_le` | same | exact |  |
| A.9 | extra factors | `FH.PC.gam_small` | same | exact |  |
| A.q | small activity | `FH.R6.GZ_exp` | same | exact | c not evaluated; no numerical threshold |
| A.r | finiteness at every hopping | `FH.PB.A25S` | `FH.PC.A25S_of` | exact |  |
| A.s | starting family | `FH.PB.F0B` | same | exact | auxiliary edges defined in Part B |
| A.10 | starting family and exact trace | `FH.PB.A10S`; `FH.PB.F0B_le`; `FH.C.BLe` | `FH.PE.exact_all`; `FH.PB.F0B_prob`; `FH.PB.F0B_inside`; `FH.PB.F0B_diff`; `FH.PB.F0B_le`; `FH.R6.BLe_exp` | exact | item 1 needs g>=0 and \|s\|<=1/2 |
| A.11 | spin field | `FH.HY.A11` | `FH.PH.A11_of` | exact | printed statement is existential in Theta, as in Lean |

## Part B. Space-time geometry, walls, tests, pins, clearing

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| B.D1 | letters, words, parameters | `FH.Letter`; `FH.ordMove`; `FH.pinMove`; `FH.Mobile`; `FH.Params`; `FH.amp`; `FH.TT`; `FH.Screened`; `FH.qAp`; `FH.gOf`; `FH.hfun`; `FH.b₀`; `FH.η` | same | exact |  |
| B.D2 | admissible constants | `FH.Fixd`; `FH.FixOk`; `FH.SameP` | same | restructured | definition; a hypothesis on the exponents, not a result |
| B.D3 | boxes, tiles | `FH.Box`; `FH.Box.OnLattice`; `FH.Box.IsCube`; `FH.Box.set`; `FH.Q3`; `FH.Box.deep`; `FH.Tile`; `FH.Tile.sites`; `FH.tplane`; `FH.lastLevel` | same | exact |  |
| B.D4 | candidate placements | `FH.cand`; `FH.rndR`; `FH.Lof`; `FH.cubeS`; `FH.placeE` | same | exact | sides are rounded to multiples of 256 |
| B.1 | placements | `FH.BP.trial_box`; `FH.BP.outside`; `FH.BP.excludes`; `FH.BP.fresh_shift`; `FH.BP.miss_edge`; `FH.BP.miss_event` | same | exact | uniform law on shifts, not a statement about a random trial list |
| B.D5 | records and tests | `FH.Action`; `FH.Record`; `FH.Record.clock`; `FH.flux`; `FH.KP`; `FH.netCount`; `FH.netParity`; `FH.Ms`; `FH.Bad`; `FH.CapOrd`; `FH.NotExcluded`; `FH.test1`; `FH.test2`; `FH.test3`; `FH.test4`; `FH.test5`; `FH.test6`; `FH.test7`; `FH.tol₀`; `FH.Passes`; `FH.WellFormed`; `FH.Admitted` | same | exact | definition |
| B.r1 | on the third test | `FH.CapOrd`; `FH.test3`; `FH.R7.B4_core` | same | exact | remark |
| B.D6 | graphs and caps | `FH.Node`; `FH.GEdge`; `FH.Graph`; `FH.EdgeKind`; `FH.LocalRule`; `FH.GraphOk`; `FH.CapBase`; `FH.U.NoIso`; `FH.U.EndH`; `FH.U.GraphOk`; `FH.Full`; `FH.Crossing`; `FH.baseOf`; `FH.capTime`; `FH.capLetters`; `FH.faceOut`; `FH.capOf`; `FH.capsOf` | same | exact | definition; graphs are data, not derived from an operator |
| B.D7 | rank rule | `FH.B.RankOk`; `FH.Fin.CapTree`; `FH.Fin.Ranked`; `FH.W.rkF`; `FH.K.rkK`; `FH.K.rkK_ok` | same | restructured | definition |
| B.D8 | exteriors and potentials | `FH.History`; `FH.AgreeOn`; `FH.PotOkM`; `FH.U.PotOkM`; `FH.RiskC.Weak`; `FH.ExtM`; `FH.U.ExtOk`; `FH.ExtFits`; `FH.PhiOnM` | same | exact | definition; the weak class has only a norm bound and measurability |
| B.D9 | kernels | `FH.weight`; `FH.current`; `FH.presG`; `FH.edgeX`; `FH.nSrc`; `FH.kernelF`; `FH.ZG`; `FH.Zo`; `FH.Zcirc` | same | exact | definition |
| B.D10 | flags, weighted kernels | `FH.MHist`; `FH.halves`; `FH.candRec`; `FH.Flag`; `FH.Flag.avg`; `FH.Flag.padm`; `FH.Flag.prob`; `FH.FlagsOk`; `FH.Zw`; `FH.Unrestr` | same | restructured | definition; in the mode with both flags the value is the maximum (1 if p<1/2, else (1-p)^m), not a product |
| B.r2 | on trials | `FH.Flag.prob` | same | exact | remark |
| B.D11 | pins and small fields | `FH.B9`; `FH.B10` | same | exact |  |
| B.a | sum of fluxes (B11) | `FH.Fin.B11` | same | exact | needs the rounding lattice of the box |
| B.2 | edges of a marked component | `FH.R6.heads_le` | same | exact | counts head marks of the list mkB; read as edges |
| B.3 | ends, bases and slots | `FH.B.B_3_2`; `FH.R7.base_one`; `FH.B.B_3_4`; `FH.W.rankOk_of`; `FH.W.capsNear_of` | same | restructured |  |
| B.4 | order of the caps | `FH.Fin.exists_ranked`; `FH.Fin.B_4`; `FH.R7.B4_core` | same | exact |  |
| B.5 | pins and work | `FH.Fin.B_5_1`; `FH.U.pins_ge`; `FH.B.path_parts` | same | restructured |  |
| B.7 | cutting along seams | `FH.HX.Cu.phi_cut`; `FH.HX.Cu.cut_int` | same | restructured |  |
| B.r3 | other forms of the cut | `FH.HX.Cu.KQ.cut_int`; `FH.HX.Cu.J9.cut_int`; `FH.QG.phi_cutQ` | same | exact | remark |
| B.8 | crude upper bounds | `FH.U.ZG_leF`; `FH.RiskC.edge_price` | same | restructured |  |
| B.r4 | the form used in Part F | `FH.U.Need_B_8` | `FH.U.B_8_proof` | exact | the name suggests all of v27 B.8; it is weaker |
| B.b | recut graph | `FH.RiskF.Surgery.graph` | same | exact | definition; nodes in V are replaced by copies of the parking station, with extra loops |
| B.c | the recut graph is a graph | `FH.RiskF.Surgery.graph_ok`; `FH.RiskF.Surgery.full_count`; `FH.RiskF.Surgery.net_fee` | same | exact |  |
| B.6 | rejoining | `FH.RiskC.replace_marked` | same | restructured | the local bound on V is a hypothesis; proved in B.10; also assumes no action of lambda in V x (t0,t1] and no node over V at t1(V) |
| B.9 | omitted flags | `FH.RiskC.burn_marked` | same | restructured |  |
| B.d | input of the clearing | `FH.RiskC.Fund` | same | restructured | a structure of hypotheses; proved for the prefix by FH.RiskC.prepare |
| B.10 | clearing | `FH.RiskC.ClearAt` | `FH.RiskC.compare` | restructured | conditional on B.d |
| B.r5 | what is not claimed | `FH.RiskC.ClearAt`; `FH.RiskC.Terminal` | same | exact | remark |
| B.e | stage bounds (LC) | `FHGR.U.LC`; `FHGR.U.LCa` | same | exact | definition; a property, proved in B.f; printed as (B31),(B32), the planar case C_cl=Lambda+1, c_cl=1 of (C12),(C13); the lower bound (B32) includes the factor g^{\|n\|} |
| B.h | clearing at the stages, rate zero | `FHGR.U.W.B10T`; `FHGR.U.W.LC0S` | `FHGR.U.W.cleared_b10`; `FHGR.U.W.cleared_lc0` | restructured | constants depend on the admissible list |
| B.f | clearing at the stages, positive rate | `FHGR.U.W.ClearS` | `FH.RiskC.both` | restructured |  |
| B.12 | static shell | `FH.U.X.Need_B_12` | `FH.S8.b12` | restructured | b=0 is not visible in the name |
| B.13 | fully screened bound | `FH.U.X.B13F` | `FH.BP.b13` | restructured | v27 (B26) absolute form is not proved |
| B.g | torus kernels | `FHG.ZT`; P84T.Fold | same | exact | definition; potential class is norm bound and measurability |
| B.i | Theorem B.13 on the torus | P84B.torus | same | exact | one flag at side d/(8K)<=r<=d/8; volume conditions are hypotheses |
| B.r6 | use in Part G | P84B.need_screen | same | exact | remark |

## Part C. Cancelling the signed terms

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| C.4 | one trial | `FH.PF.raw6` | `FH.PF.raw6`; `FH.C.partition_one` | exact | FH.C.C_4 is not used by the final theorem |
| C.5 | one stage is exact | `FH.PF.CN.C_5`; `FH.PF.CN.C_5_all` | same | exact | conditional on (C12),(C13) for the stages used; absolute convergence with dummies is for \|y\|<=delta_{j+1} |
| C.6 | geometry of labels | `FH.PB.C_6g` | same | exact |  |
| C.d | separation of marks and flags | `FH.R6.CN.sep_new` | same | weaker | printed for families; Lean also lists the coefficient condition pointwise |
| C.7 | count moment | `FH.C.C_7`; `FH.R6.CN.C14` | same | weaker | measurability of flag probabilities and laws not printed; (C14) also needs the lower bounds FH.R6.CN.ThU on R0; stated in the text |
| C.8 | conditional ratio | `FH.R6.CN.D_ratio`; `FH.R6.CN.NDle`; `FH.R6.CN.GA_le`; `FH.R6.CN.GA_hol`; `FH.R6.CN.GA_real`; `FH.R6.CN.GA_reads` | same declarations | exact |  |
| C.10 | stage estimate | `FH.R6.CN.C_10_6` | same | exact | C4 depends on Cv only, R1 on all constants |
| C.11a | all stages | `FH.R6.CN.pre6` | same | exact |  |
| C.g | planar comparison implies torus comparison | `FH.RiskH.NP.SimplePath.TestBridge`; `FH.RiskH.NP.SimplePath.Paired` | `FH.RiskH.NP.Toll.lcb_half`; `FH.RiskH.NP.SimplePath.of_test` | weaker | the names TestBridge and Paired are definitions of statements; the proof on the chain is lcb_half with needCompareU. The constants of the final chain satisfy c_cl=1/2; admissible choice of constants (Setup) is said to be that of Part J |
| C.11 (a) | independence of the torus | `FH.R6.CanB6` | `FH.CN.canB6_of`; `FH.CT.cht` | exact |  |
| C.11 (b) | structure of the prefix | `FHGR.U.W.PrefS` | `FH.R6.prefS_of`; `FH.SY.symT_of`; `FH.P84S.sym` | exact |  |
| C.11 (c) | increments | `FHGR.U.W.C10T`; `FHGR.C17` | `FH.RiskH.NP.Track.c10_CN` | exact | conditional on (LC) for k<=i, supplied by the induction; the threshold depends also on C_low |
| C.11 (d) | smallness | `FHGR.U.W.C11preS`; `FHGR.U.PotOkM` | `FHGR.U.W.c11_of` | exact | conditional on (LC) at rate 0 |
| C.i | supports in any position | `FH.CY.GT.NeedShift`; `FH.CY.GT.Exposed` | `FH.TT.need_shift` | weaker | docstring of NeedShift says OPEN; it is proved by FH.TT.need_shift. General position is described in words |
| C.12d | trace comparison | `FHGR.U.TraceB` | `FH.RZ.trace_of_test` | exact | conditional on (LC) and (C25), supplied by the induction |
| C.12 (a) | differences of the potential | `FH.TR9.C23a_tot`; `FH.TR9.C23a_cell`; `FH.PF.C23_tot`; `FH.PF.C23_cell` | same declarations; `FH.PF.e2_small` | exact |  |
| C.12 (b) | ordinary field at rate zero | `FH.RiskH.NP.Cycle.Path.ordinary` | same | exact | hypotheses are packaged in Cycle.Path |
| C.12 (c) | stability (S1) | `FH.HY.S1_abs` | same | exact |  |
| C.13 | common stages at a tiny rate and at rate zero | `FH.C13.Common`; `FH.C13.Delta` | `FH.RiskH.NP.Cycle.common` | exact | comparison only at clean histories |
| C.j | the pin at the top | `FHGR.U.W.PinOffS` | `FH.RiskH.NP.Cycle.pin` | exact | docstring calls PinOffS a result of another Part; conditional on (LC) |
| C.a | path model (definition) | `FH.C.PM`; `FH.R6.Mod6` | `FH.R6.inpC` | weaker | structure whose clauses are proved for the torus by FH.R6.inpC; several measurability clauses only summarised; the legality test (FH.PB.OkC) and the reading property off Q (FH.PF.Md5) are separate structures in Lean and are described in the text |
| C.3 | label (definition) | `FH.C.Label`; `FH.R5.Ok5` | - | exact |  |
| C.b | new labels (definition) | `FH.C.newFam` | - | exact |  |
| C.c | stage hypotheses (definition) | `FH.R6.CN.StartS`; `FH.R6.CN.Pre5` | `FH.R6.CN.pre6` | exact | assumption structure; proved for all stages by pre6 given (LC) |
| C.e | retained histories (definition) | `FH.RiskH.NP.General.Fine` | `FH.RiskH.NP.General.fine_law` | exact |  |
| C.f | prefix (definition) | `FH.R6.prefB` | - | exact |  |
| C.k | limits of the results (remark) | `FH.RiskH.NP.Toll.lcb_half`; `FH.SY.SymR`; `FH.C13.Common` | same declarations | exact |  |

## Part D. Unmarked lower bounds: fillings

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| D.0 | Constants, states, runs | `FH.StateOk` | `FH.R8.partK_of8` | exact | Definition; FH.R8.partK_of8 constructs constants with (D1). Other defs: FH.D1, FH.ExpOk, FH.SOk, FH.SPrior_D, FH.Run |
| D.5 | Palette and regular data | `FH.Regular` | `FH.R8.palD` | exact | Definition |
| D.P5 | Assertion (P5) | `FH.P5At` | `FH.QG.SH.D_14_direct` | exact | Definition; proved as D.14 |
| D.l | Standing palette conditions | `FH.Palette.Fits` | `FH.R8.partK_of8` | restructured | Collects hypotheses of FH.QG.SH.partD_direct |
| D.4 | Terminal cells | `FH.R7.kernel_ge` | `FH.R7.d4_proof` | exact | The threshold of the first bound depends on tau and sigma only; the last sentence is FH.R7.d4_proof, with s_0 and thresholds before the parameters |
| D.6 | Integer flows and splitting | `FH.Fin.D_6_1` | `FH.Fin.D_6_3` | exact | Also FH.Fin.D_6_2, FH.Fin.D_6_3_step, FH.Fin.integer_flow_bounds, FH.Fin.balance |
| D.7 | Elementary boxes, coarse lower bound | `FH.D7c` | `FH.M8.d7c` | exact | (1) is FH.L8.Elementary proved by FH.M8.elementary |
| D.8 | One-cell raw bound | `FH.QG.SH.RawBound` | `FH.QG.SH.raw_direct` | exact | Lean allows arbitrary extra predicates E,O; printed with both trivial |
| D.9 | Moments on the torus | `FH.DT.D9` | `FH.DT.d9_ready` | exact | Bad temporal tiles are those of the common end word; outline follows FH.DT.Charge, FH.DT.Alter, FH.DT.Net, FH.DT.Rows; gap sum has mean at most 1 (FH.DT.Alter.gap_law) |
| D.10 | Velocities and good placements | `FH.KQ.D_10_3O`, `FH.DT.d10_law` | `FH.KQ.In13.d103` | weaker | (4) is printed from D_10_3O; the order c_p, C' before M_0 comes from FH.K.Rec_13 |
| D.b | Face bounds | `FH.FaceBounds` | `FH.KQ.In13.d103` | exact | Definition |
| D.a | Repeatable cells | `FH.CellRecOk` | `FH.KQ.In13.d11` | exact | Definition |
| D.11 | Existence of a record | `FH.KQ.D_11O` | `FH.KQ.In13.d11` | exact | Placement in the admissible lattice |
| D.12 | Blocks | `FH.KG.D_12Q` | `FH.KG.d12Q` | exact | Needs connected nonempty supports, part of allowed states; crossing cost contains a factor log m |
| D.13 | Records for all directions, common phase | `FH.D_10_13` | `FH.K.d1013_of` | exact | The u_k are not stated to be unit vectors in Lean; they are in the proof. Input FH.K.Rec_13 proved by FH.KQ.rec13_of. D.13.4 and D.13.5 are inside D.e |
| D.c | Operation A | `FH.OpA_19` | `FH.QG.SH.op_a19` | exact | Unnumbered in the older text (D12). Own recursion FH.QG.SH.A.Setup.bound |
| D.d | Operation B | `FH.X.OpB` | `FH.QG.SH.op_b19` | exact | Unnumbered in the older text (D13) |
| D.15 | Macroscopic field | `FH.D_15` | `FH.K.d15` | exact | Trace is g_f/4^j on tiles of level j |
| D.e | Filling along a field | `FH.X.Core_fill14` | `FH.QF.fill14` | exact | All cubes of the partition have level at least 1 |
| D.14 | Regular boxes | `FH.DR.D_14g` | `FH.QG.SH.D_14_direct` | exact | k is produced by the theorem, not given; s>=B required |
| D.16 | Properties of the density | `FH.D_16_ig` | `FH.K.d16_of` | exact | Limits required at all real z (FH.Density); inputs FH.K.J16 proved by FH.KQ.j16_of |
| D.f | Good core data | `FH.GoodCore` | `FH.R8.d17_proved` | exact | Definition; with FH.X.CoreRec |
| D.17' | Exposed core | `FH.X.D_17'c` | `FH.R8.d17_proved` | exact | Outline follows the reductions FH.J8 to FH.J40; failure probability at most 1/2, phases of measure 1/4 |
| D.g | Region around the core | `FH.X.Core_shell17` | `FH.C8.shell17` | weaker | No lower bound for a kernel of the region is asserted; the root tests, separation and bad-volume clauses of FH.X.FillOk are not printed |
| D.h | Cost of a filling | `FH.X.fill_cost_raw` | same | weaker | Printed for h=h_0 or 2h_0 without repeating all fields of FH.X.FillOk |
| D.17'' | Exposed cells | `FH.DR.D_17''g` | `FH.X.D_17''_direct` | exact |  |
| D.i | Discrete fields with exposed slopes | `FH.Field17` | `FH.QG.SH.field17` | exact | Part E results used inside |
| D.17 | Unpinned lower bound | `FH.DR.D_17g` | `FH.QG.SH.D_17_direct` | exact | Caps near their faces is a hypothesis; Lean needs C>Cmin, so equality is not claimed; measurable potentials for the class of runs (stated in D.0(e)) |
| D.18 | Pins as prescribed actions | `FH.D_18v` | `FH.HX.Sh.D_18v_proof` | exact |  |
| D.j | Placement of pins | `FH.Core_placement` | `FH.K.placement` | exact | Pins are distributed by the base-4 digits of their number (FH.K.dX, FH.K.dY) |
| D.19 | Pinned lower bound, lambda>0 | `FH.DR.D_19g` | `FH.D_19g_of_citations` | exact | Total variation is nu_+(1)+nu_-(1), infimum over decompositions; measurable potentials for the class of runs (stated in D.0(e)) |
| D.20 | Pinned lower bound, lambda=0 | `FH.DR.D_20g` | `FH.QG.SH.D_20_direct` | exact |  |
| D.k | Common thresholds | `FH.T.U.X.JointD` | `FH.R8.joint` | restructured | Existence of palette and constants is FH.R8.partK_of8; D.21 is not used |

## Part E. The limiting variational problem and the gain above surface order

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| E.0 | function spaces on the cube | `FHE.W12`; `FHE.DivFree`; `FHE.CP`; `FHE.Hm` | same | exact | boundary trace itself is never defined |
| E.0b | tiles and flux systems, (E14) | `FHE.Flux`; `FHE.Additive`; `FHE.E14`; `FHE.pairJ` | same | exact | six half-open faces treated as disjoint; Parts D and F use separate encodings, compared in Lean |
| E.a | facts on H^1(Q) | `FHE.Sob`; `FHE.sob_dens2` | `FHE.Sob_proof`; `FHE.sob_dens2` | exact | the Lean comment on Sob calls these textbook facts; they are proved by Sob_proof |
| E.b | representation in L^2 | `FHE.riesz` | same | exact |  |
| E.1def | condition (E1) | `FHE.E1`; `FHE.conj`; `FHE.Sub` | same | exact |  |
| E.1 | quadratic bounds | `FHE.conj_lo`; `FHE.conj_hi`; `FHE.E1_conj`; `FHE.sub_bounds`; `FHE.fenchel`; `FHE.lip_two`; `FHE.exists_sub` | same | exact |  |
| E.2 | locally uniform convergence | `FH.K.loc_unif` | same | exact | weaker than v27 E.2, which is not used |
| E.3def | exposed slopes | `FHE.Slim`; `FHE.GradAt` | same | exact |  |
| E.3 | exposed slopes | `FHE.dense_grad`; `FHE.sub_eq_hull`; `FHE.cara4` | same | exact | bundled FHE.E_3 not used |
| E.9def | Gain | `FHE.Gain` | same | exact |  |
| E.9 | interior gain | `FHE.Interior.gain` | same | exact | NO EXPLICIT EXPONENT may be quoted |
| E.cdef | regular law, solution | `FHE.Interior.Law`; `FHE.Interior.Solution` | same | exact |  |
| E.c | regularisation | `FHE.Interior.envelope` | same | exact |  |
| E.d | Dirichlet problem | `FHE.Interior.solve` | same | exact |  |
| E.e | reduction to regular laws | `FHE.Interior.growth_suffices` | same | exact |  |
| E.f | second derivatives, sign of the trace | `FHE.Interior.local_second`; `FHE.Interior.ae_mu`; `FHE.Interior.jac_balance` | same | restructured | three Lean theorems combined; intermediate radii suppressed |
| E.g | reverse inequality, fourth power | `FHE.Interior.reverse_four`; `FHE.Interior.local_pass`; `FHE.Interior.Pass.morrey` | `FHE.Interior.reverse_four`; `FHE.Interior.local_pass`; `FHE.Interior.Pass.morrey`; `FHE.Interior.local_second` | restructured | Lean states it with an approximating sequence as data and the constant as a function of C and a cutoff constant K; combined as in FHE.Interior.interior_box |
| E.h | many cubes carry fourth moment | `FHE.Interior.pack` | same | restructured | Lean constant depends also on the universal cutoff constant K, existing by FHE.Interior.uniform_profile |
| E.i | stopping cubes | `FHE.Interior.packed_step` | same | exact |  |
| E.11 | Neumann extension | `FHE.E_11` | `FHE.E_11_proof` | weaker | Lean uniqueness is among all representing fields with the listed properties |
| E.12 | layer extension | `FHE.E_12` | `FHE.E_12_proof` | exact | support claim is empty for i=0 |
| E.13 | limits of wall data | `FHE.E13fun`; `FH.Need_E_13` | `FHE.E13fun_of` (with `FHE.Sob_proof`, `FHE.E_12_proof`); `FHE.F_E_13` | exact | bundled FHE.E_13 not used; one C_alpha printed for two theorems (take the maximum) |
| E.14 | dyadic approximation | `FHE.E_14` | `FHE.E_14_proof` | exact | tested on smooth f only |
| E.15def | cost of wall data | `FHE.Cl`; `FHE.Feas`; `FHE.Kl`; `FHE.Strict`; `FHE.Dat` | same | exact | cost takes values in [0,infinity] |
| E.15 | obstacle problem, items 1, 2, 3, 7 | `FHE.E_15_1`; `FHE.E_15_2`; `FHE.E_15_3`; `FHE.E_15_7` | `FHE.E_15_1_of`; `FHE.E_15_2_proof`; `FHE.E_15_3_proof`; `FHE.E_15_7_proof` | exact | items 2 and 3 only for lambda>0 |
| E.15rem | two encodings | `FH.Need_E_15_1`; `FH.E_15_7` | `FHE.F_E_15_1`; `FH.HX.D_E_15_7_proof` | exact | K_1 is C_P^2/4 in the proof, existential in the statement |
| E.16def | limiting functional | `FHE.V16.Functional`; `FHE.V16.Honors` | same | exact | ell(psi) is a Lean limUnder, meaningful because DualLe gives convergence |
| E.16 | source-free interior | `FHE.V16.current` | same | exact | bundled FHE.E_16 not used; hypothesis is C+D <= cost; the cost in the Lean hypothesis is FH.Cost of the flux system, compared with FHE.Cl by FHE.Cost_le (only the inequality needed) |
| E.j | decay of the limiting current | `FH.S22.decay` | same | exact | gain is a hypothesis, supplied by FHE.Interior.gain |
| E.20def | grid fields and wall normals | `FHE.RT`; `FH.QG.SH.VF.balanced`; `FH.QG.SH.VF.normal`; `FH.IsNormal` | same | exact |  |
| E.20 | grid fields with exact wall data | `FH.QG.SH.VF.interp` | same | restructured | FHE.E_20 not used |
| E.21 | laminates | `FH.K.lam`; `FH.K.hull_Cm` | same | restructured | FHE.E_21 not used |
| E.k | grid field with exposed slopes | `FH.Field17` | `FH.QG.SH.field17` | exact | slope bound and margin fixed before the accuracy |
| E.4-E.8, E.10, E.17-E.19 | omitted | none | same | restructured | weak limits of tilted laws replaced by ultrafilter limits in Part F |

## Part F. Excluding a failed size

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| F.a | setting and notation | `FH.T.U.StdAt` | `FH.T.U.R3G.left_of` | exact | collects definitions; standing bounds proved in the assembly of constants |
| F.b | data of a kernel | `FH.U.GraphOk` | `FH.Flag.prob` | restructured | list of conditions shortened, full lists in Part B |
| F.c | assertions F, P, L | `FH.U.AssertFv` | `FH.U.AssertP` | exact | three definitions: AssertFv, AssertP, LowerAt |
| F.d | S-prior | `FH.U.SPriorv` | `FH.J.Cand.sprior` | exact | hypothesis of every result below; discharged by the induction of Part J |
| F.e | witnesses | `FH.U.WSqv` | `FH.U.fail_ok` | exact |  |
| F.f | random subcubes | `FH.Cnd.Ok` | `FH.U.F_17c_cite` | restructured | F.12 is stated for fixed sides (RCand) |
| F.g | densities along a sequence | `FH.U.AtDs` | `FH.T.U.dens_of` | exact | proved in Parts D and E |
| F.1 | lower bound at D | `FH.U.X.F_1a_cite` | `FH.U.Y.F_1t_of` | exact | B.12 (FH.S8.item) and frame (FH.W8.f1) are proved hypotheses |
| F.2 | net charge | `FH.F_2` | `FH.F_2_proved` | exact | last sentence is FH.U.F_1c |
| F.n | bare bound | `FH.F4.F8` | same | exact | assumption on p is FH.F4.PTie, against the pure model on open rectangles; used in F.4 and G.j |
| F.4 | pressure bound | `FH.QG.SH.MF.ConstantPressure` | `FH.QG.SH.MF.pressure` | exact | needs D_f>=256 |
| F.4p | exponential moments of currents | `FH.QG.SH.MF.Moments` | `FH.QG.SH.MF.moments` | exact | printed label is F.4'; proof: blocks at the faces are halved down to b_0 |
| F.5 | first moment bound | `FH.FM8.first` | same | exact |  |
| F.6 | small field costs little | `FH.U.X.F_6` | `FH.N8.f6` | exact | C depends on the limit of lambda_D |
| F.7 | graph and flags are cheap | `FH.F7.Charges` | `FH.F7.item` | exact | needs D_f0>=256 |
| F.8 | selected events | `FH.Ins.Selection` | `FH.Ins.item` | restructured | all three consequences are printed as formulas (F5), (F6), (F7) |
| F.12 | mean energy of fluxes | `FH.U.F_12v` | `FH.QG.SH.MF.Tr.R12.f12` | exact | proof is a summary of a long chain; the constant in the proof is the same for all modes |
| F.17 | tests | `FH.U.F_17av` | `FH.I17.item` | exact | three claims: F_17av, F_17bv, F_17cv |
| F.18 | large failure probability excludes admission | `FH.U.F_18v` | `FH.U.F_18_cite` | exact |  |
| F.19 | first failure at infinite price | `FH.U.F_19fix` | `FH.U.F_19_all` | exact | c_1 and s_0 not explicit |
| F.h | removing one candidate | `FH.U.R3.Core_F20_cut` | `FH.RiskF.item` | exact | constants precede the list; short case s<3/2 D_f |
| F.20 | assertion P at D | `FH.U.R3.F_20_cite` | `FH.T.U.step7_of` | exact | uses neither F nor L at D |
| F.21 | sharp upper bound on dyadic cubes | `FH.V22.Fixed` | `FH.Fp21.use_item` | exact | contraction factor 1-2^-16; j_0 depends on z and the fixed constants only; charge bound at the side of the cube |
| F.i | interior estimate | `FHE.Interior.gain` | same | exact | exponent and constant not explicit |
| F.j | test 5 at positive limits | `FH.U.X.Core_F22` | `FH.U22.item` | exact | eta and K_t only shown to exist; duality step is Theorem E.16 |
| F.22 | assertion F at D | `FH.U.X.F_22_cite` | `FH.T.U.step8_of` | exact | eta_0 and K depend on c_q, C_q |

## Part G. Periodic traces and pressure

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| G.0a | shapes, one layer | `FHG.Shape`; `FHG.Layer.K`; `FHG.Layer.pr`; `FHG.pinf` | definition | exact | p_infinity is defined as a limit over even square tori |
| G.0b | constants, allowed list, threshold | `FHG.Fix3.Ok`; `FHG.Par.Ok`; `FHG.Thr`; `FHGR.U.Adm3` | definition | exact | only the part of the list used here is printed; full list in Part J |
| G.0c | slopes and subgradient | `FHG.InI`; `FHG.Sub`; `FHG.mOf`; `FHG.prm` | definition | exact | results are for slopes where the subgradient exists |
| G.0d | fields, exact trace, periodic integral | `FH.P.ZexP`; `FHG.Pd`; `FHG.Zper`; `FHG.TorOk` | definition | exact | P_d is 0 where Z_d vanishes; positivity of Z_d is part of G.9(b), not of the definition |
| G.0e | prefixes and torus integrals | `FHG.Pref`; `FHG.ZPhi`; `FHG.Zp`; `FHG.Pp`; `FHG.wd`; `FHGR.G11` | definition | exact |  |
| G.0f | anchor condition | `FHG.AnchorHyp`; `FHG.PartH`; `FHG.G7` | definition | exact | hypothesis, supplied by Part H through Part J |
| G.0g | local inputs | `FHGR.U.Inp`; `FHGR.U.LocAt`; `FHGR.U.D4` | definition | exact | induction hypothesis, supplied by Part J |
| G.0h | torus bound with marks | `FHGR.U.C25` | definition | exact |  |
| G.1 | surface transfer | `FHG.G_1` | `FH.HX.Pm.G_1_modelP` | exact |  |
| G.0p | pure model | `FHG.pureL`; `FHG.H2X`; `FHG.Q2X`; `FH.HX.Hm`; `FH.HI.Jj` | definition | exact |  |
| G.2 | crossed fields in the pure model | `FH.HX.Pm.Hz_gen`; `FH.HX.Pm.chi_pure` | same | exact |  |
| G.3 | order and fluctuations in the pure model | `FHG.G_3` | `FH.HX.Pm.G_3_proof` | exact | (b) bounds the sum of both orders of b_k and its adjoint |
| G.4 | quadratic charge cost | `FHG.G_4` | `FH.HX.Pm.G_4_proof` | exact |  |
| G.5 | vertical fields | `FHG.G_5` | `FH.HX.U.G_5_modelP` | exact | (G7) and the anchor condition are hypotheses |
| G.6 | pins raise the pressure | `FHG.G_6` | `FH.HX.U.G_6_modelP` | exact | (G7) and the anchor condition are hypotheses |
| G.0k | actual kernels | `FHGR.Zact`; `FHGR.Zwact` | definition | exact |  |
| G.0l | comparison property (LC_j) | `FHGR.U.LC` | definition | exact |  |
| G.7 | actual local bounds | `FHGR.U.X.G_7v` | `FHGR.U.X.G7v_of` | exact | conditional on local inputs and on (LC_i); caps of the wall within distance 8 of their face |
| G.a | screened sides | `FHGR.U.X.Scr7` | `FH.Sc7.item` | exact | helper for G.7 |
| G.b | comparison with the reference kernel | `FHGR.U.X.Cmp7` | `FH.RiskH.NP.Track.item` | exact | helper for G.7 |
| G.c | terminal sides | `FHGR.U.X.Term7` | `FH.Tm7.item` | exact | helper for G.7 |
| G.8 | comparison at each stage | `FHGR.U.W.G_8S` | `FHGR.U.X.G8_of` | exact | conditional on local inputs |
| G.0m | hypotheses on a short torus | `FHGR.U.Hyp9` | definition | exact |  |
| G.9 | short torus | `FHGR.U.G_9` | `FHGR.U.X.G9_of` | exact | conditional on local inputs; fields of RestG9 proved in FH.RZ.known_of |
| G.d | clearing on the torus | `FHGR.U.W.TopStepS` | RQ.top_of_test | exact | helper for G.9 |
| G.e | exact trace and reference integral | `FHGR.U.TraceB` | `FH.RZ.trace_of_test` | exact | helper for G.9 |
| G.f | removal of the pins | `FHGR.U.W.PinOffS` | `FH.RiskH.NP.Cycle.pin` | exact | helper for G.9 |
| G.g | identities for the exact trace | `FHGR.Id19`; `FHGR.Trans13`; `FHGR.G1per` | `FH.P.modelP_id19`; `FH.P.modelP_trans`; `FH.P.modelP_G1per` | exact | helper for G.9, G.13, G.14 |
| G.0n | bound at one side | `FHGR.U.F19At` | definition | exact |  |
| G.10 | long torus | `FHGR.U.G_10L` | `FHGR.U.X.G10_of` | exact | conditional on local inputs up to L/2 and on the F.19 bound at side ell |
| G.h | slabs | `FHGR.Slab`; `FHGR.U.X.Rules10` | `FH.O87.recover`; `FHGR.G21'`; `FHGR.step1` | restructured | C is independent of eps, L, J |
| G.i | state system | `FHGR.States`; `FHGR.U.X.Rules10` | `FH.O87.recover`; `FH.P84R.needRules` | restructured | printed existentially; the Lean states are concrete lists |
| G.11 | bound for all allowed periods | `FHGR.U.Top10` | definition | weaker | no separate result is claimed |
| G.12 | upper bound at a pin rate | `FHG.G_12` | `FH.HX.U.G_12_modelP` | exact | P_d uses log\|Z_d\| and is 0 where Z_d vanishes |
| G.0q | second differences of the potential | `FHGR.Eps2`; `FHGR.UE`; `FHGR.fe` | definition | exact | hypothesis, supplied by Part C through Part J |
| G.13 | convexity inequalities | `FHGR.U.G_13` | `FHGR.U.G13_of` | exact | conditional on local inputs and second-difference bound |
| G.14 | periodic pressure is quadratic | `FHGR.U.G_14` | `FHGR.U.Y.G14_of` | exact | conditional on (G7), anchor, local inputs, second-difference bound |
| G.0r | unmarked kernels, inner cubes, core integral | `FHGR.Zu`; `FHGR.InnerOk`; `FHGR.EvE`; `FHGR.coreInt` | definition | exact |  |
| G.15 | good inner cube | `FHGR.U.G_15` | `FHGR.U.G15_of` | exact |  |
| G.16 | core and torus | `FHGR.U.X.G_16` | `FHGR.U.X.G16_of` | exact | conditional on local inputs at d |
| G.0s | prior statements, torus hypotheses | `FHGR.U.SPrAll`; `FHGR.Hyp14`; `FHG.B9`; `FHG.B10` | definition | exact | induction hypothesis |
| G.j | two bounds for boxes | `FHGR.U.Y.F4b`; `FHGR.U.F4uC` | `FH.F8.f4b`; `FH.F8.f4u` | exact | helper; proof is that of F.4 |
| G.17 | unmarked upper bound | `FHGR.U.G_17` | `FHGR.U.X.G17_full` | exact | conditional on prior statements and torus hypotheses; C depends also on the constants of Part H |
| G.0t | admissible sequences, limits | `FHGR.U.SeqG`; `FHGR.rat`; `FHGR.QLim` | definition | exact |  |
| G.18 | existence of the limits | `FHGR.U.G_18` | `FHGR.U.X.G18_full` | exact | subsequence; thresholds and constants may depend on h; eps_2^* is that of G.14 |
| G.k | bounds of the limit density | `FHGR.U.DensG` | `FHGR.U.X.dens_full` | exact | c_q before C_1, C_q after C_1 |
| G.19 | tori | `FHGR.U.G_19` | `FHGR.U.X.G19_full` | exact | thresholds and constants may depend on h; eps_2^* is that of G.14 |
| G.20 | sharp upper bound for boxes | `FHGR.U.G_20` | `FHGR.U.X.G20_full` | exact | z_0<=exp(-R^kappa_1); thresholds and constants may depend on h; eps_2^* is that of G.14 |
| G.l | results of Part G | `FHGR.U.X.partGX` | `FHGR.U.X.partGX`; `FH.RZ.known_of` | restructured |  |

## Part H. Thermal estimates

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| H.0 | ranges of beta | `FH.HI.Allowed`; `FH.HI.BLow`; `FH.HI.BHigh` | definitions | exact |  |
| H.a | standing hypotheses at a slope | `FH.HX.SupH`; `FH.T.U.X.AtAl` | definitions; supplied in Part I by `FH.T.U.X.HInput_from` and in Part G by the hypotheses of `FH.T.U.PartHat` | exact | item (iii) is Theorem G.10 at the same L, so H.1, H.13, H.14, H.15(b), H.16(b) are conditional on Part G at a standing slope |
| H.1 | crossed field | `FH.T.U.H1hypU`; `FH.HI.H1at` | `FH.RZ.partH` (through `FH.HX.Pe.H1hypU_of`, `FH.RZ.Route.H1p_of`, `FH.RZ.Route.H1_at`) | exact | only h=+-h_N, not all small h; the bare definition FH.HI.H_1 does not show the G.10 and prefix hypotheses |
| H.real | where real hopping is used | `FH.HI.Tm`; `FH.HI.Local.r`; `FH.R6.f0_re`; `FH.R6.Nint_real`; `FH.C.PotOkC` | `FH.HY.conj_tot`; `FH.R6.f0_re` | restructured | real hopping is carried by the types (r, eps, v2, v4 and T are real), not by a named hypothesis |
| H.2 | thermal inequalities | `FH.HI.H_2_2`; `FH.HI.H_2_3`; `FH.HI.H_2_prod`; `FH.HI.H_2_4` | `FH.HI.H_2_2_proof`; `FH.HI.H_2_3_proof`; `FH.HR.H_2_prod_proof`; `FH.HX.H_2_4_proof` | exact | G nonzero in (H4) |
| H.b | trial inequality | `FH.HX.trial` | same | exact |  |
| H.3 | failures, filled state, ground energy | `FH.HI.H_3` | `FH.HX.H_3_proof` | exact | uses Lemma I.1 with zero constant (FH.HX.I_1z_proof) |
| H.c | normalised operators | `FH.HI.NormSum`; `FH.HI.InN`; `FH.HI.SmoothCpt` | definitions | exact |  |
| H.5 | double brackets in a state | `FH.HI.H_5` | `FH.HX.H_5_proof` | exact |  |
| H.d | brackets on filtered vectors | `FH.HX.Pe.brF`; `FH.HX.Pe.stepF` | `FH.HX.Pe.brF` | weaker | printed for A=b_q, b_q^dagger only; Lean has a wider class of letters; the proof uses the letter expansion with weights \|X\|^6 |
| H.f | weights f_ex, admissible (p,u) | `FH.HI.fgt`; `FH.HI.fker`; `FH.HI.PU`; `FH.HI.lam`; `FH.HI.Profile` | definitions; profile `FH.HY.prof_ok` | exact |  |
| H.13.use | covariance of the charge fields (statement only) | `FH.HX.Pe.H13x`; `FH.HX.Pe.H13at` | `FH.C86Q.Final.needH13_of` | exact | proof is in Part H2, label H.13; same theorem printed twice |
| H.14 | spin imbalance | `FH.T.U.X.H14x` | `FH.RZ.partH` (through `FH.HX.Pe.H14x_of`, `FH.RZ.Route.S14x_of`, `FH.RZ.Route.S14_at`) | exact | N<=beta<=N^4; the spin factor is 1 on labels of size (FH.C.Label m) less than J |
| H.g | the bounds (H24) | `FH.HI.H24` | definition | exact |  |
| H.15 | low order is rare | (a) `FH.HX.Pe.H15F`; (b) `FH.T.U.X.H15x`; (c) `FH.HX.Pm.H15p` | (a) `FH.HX.Pe.H15F`; (b) `FH.HX.Pe.H15x_proof` used in `FH.RZ.partH`; (c) `FH.HX.Pm.H15p` used by `FH.HX.U.h15p_proof` | exact | (a) and (b) assume (H1) as a hypothesis; H.1 supplies it only in the low and high ranges |
| H.16 | charge variance and Green cost | (a) `FH.HX.Pe.H16c`; (b) `FH.T.U.X.H16x` | (a) `FH.HX.Pe.H16c`; (b) `FH.HX.Pe.H16x_of` used in `FH.RZ.partH` | exact | (a) printed for the fixed profile; Lean allows any profile |
| H.17 | contraction identity | `FH.HX.Pe.edge`; `FH.HX.Pe.contr` | same | restructured | the definition FH.HI.H_17 is not used and not cited |
| H.18 | polar ladder | `FH.HI.H_18`; `FH.HI.H_18_pure` | `FH.HX.H_18_proof`; `FH.HX.H_18_pure_proof` | exact | the pure version has no lower bound clause (trivial) |
| H.19 | choice in the Gibbs basis | `FH.HX.H_19_pt`; `FH.HI.H_19` | `FH.HX.H_19_pt`; `FH.HX.H_19_unif` | exact | hypothesis on S has constant 4 = 2(1+delta) at delta=1 |
| H.20 | gain of the pure model | `FH.HI.H_20` | `FH.HX.H_20_proof` with `FH.HX.U.h15p_proof` | exact | in Lean conditional on H.15(c), which is proved |
| H.21 | slope and matched trial | `FH.T.U.X.Fill21`; `FH.HI.H_21`; `FH.HI.TrialAt` | `FH.T.U.X.fill21` (core `FH.HI.H_21_of`); used in `FH.T.U.R3G.left_of` with c=1, C_beta=2 | exact | the conclusion does not record <Q>=N/2 at mu_L; only the energy excess is stated |
| H.22 | quadratic bounds for the pressure | `FH.HX.H_22_pt` | same | exact | N<=beta<=2N |
| H.e | output for the pressure | `FH.T.U.PartHat`; `FHG.PartH` | `FH.HX.partH_of'` (through `FH.HX.partH_of`) | exact | G.10 and the prefix bounds at side R are hypotheses for every slope in the window; uses H.14 with delta=1/2 for (Z1) and with delta=1 for H.19 and H.22 |

## Part H2. The Duhamel covariance

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| H2.a | Notation: two layers, current, W, F(W), Duhamel form | `FH.HI.chiF`, `FH.HI.FW`, `FH.HI.Wfld`, `FH.HI.Je`, `FH.HI.two`, `FH.HI.Allowed` | definition | exact | pair density and pair operators are those of the model of Part A |
| H2.b | Kernels and admissible (p,u) | `FH.HI.fgt`, `FH.HI.fker`, `FH.HI.PU`, `FH.HI.lam`, `FH.HY.prof` | definition | exact | u is tied to \|p\|: u/2<\|p\|<=u<=1/2 or p=0,u=0 |
| H.13 | The Duhamel covariance | `FH.RZ.NeedH13` | `FH.C86Q.Final.needH13_of` | restructured | conditional on the set-up and on results of earlier parts (FH.RZ.Setup, FH.RZ.Known, FH.O87.StateRules), discharged in FH.R15 to FH.R23; printed statement names these in words; the slope hypotheses hold with one common density m (FH.HX.SupH) |
| H2.c | Remark: order of the constant C_T2 | `FH.Q84.h13x_of_inputsA` | same | exact |  |
| H2.d | Call site | `FH.C86Q.Wire.Call` | `FH.C86Q.Wire.call_of` | restructured | constants 'in order' is FH.C.Cst.Ok |
| H2.e | Retained histories | `FH.RiskH.NP.General.chosen`, RQ.EarlierT | `FH.C86Q.Wire.early_call` | restructured | estimates hold only on simple clocks without free pins |
| H2.f | Restriction is harmless | RQ.Tq_ae, RQ.law_off, RQ.Zeff_off, RQ.fibre_carry | same | restructured | law_off and Zeff_off compare the cut potential with the full one |
| H2.g | Probes and jets | `FH.W13.Jet`, `FH.W13.Interface.Probes`, `FH.W13.Interface.potN` | definition | restructured | multilinear in slots; B>=1 required; the localized norm is FH.W13.Jet.nm with the weights FH.W13.Wt.loc |
| H2.h | Path law and path | `FH.C86Q.path`, `FH.W13.Interface.law` | definition | restructured | K counts ordinary events only; letter events enter through the potential; B is the density itself plus the first density derivative of the potential (FH.C86.core) |
| H2.i | Tied family | `FH.W14.Tied`, `FH.W17.op3`, `FH.W17.ro3`, `FH.W17.ve3` | definition | exact | z matrix is defined by its slopes (FH.W17.zOp), not by a formula |
| H2.j | The family is tied | `FH.W17.tied3`, `FH.W17.data3`, `FH.W14.tied_cut` | same | exact |  |
| H.6 | Jets of the prefix | `FH.V84K.LDom` | `FH.K8.ldom` | exact | localized norm defined in H2.g (FH.W13.Wt.loc); the numbers f_a are chosen before the probes |
| H2.k | The small number delta | `FH.C86Q.Final.dl_lim`, `FH.J86.Book.H8` | `FH.C86Q.Final.dl_lim`, `FH.K8.with_book` | restructured | multiple of delta_{0,10} is 4*2^10 |
| H2.l | Exact and effective jets | `FH.V84Z.zex`, `FH.W13.Junction.allJ`, `FH.W13.Interface.effJ` | definition | restructured | the primary factors (event slopes, density readouts) are inside both integrals: FH.W13.Interface.wholeJ; lists have disjoint supports: FH.W13.Junction.listJ |
| H2.m | Path expansion with probes | `FH.W14.Final.StageP` | `FH.W16.stageP` | exact | holds for every R_0; needs Good local data (part of FH.W14.Reduce.Data) |
| H2.n | Stages do not change the jet | `FH.W14.Final.IndepP` | `FH.W18.asmP` | exact | requires slopes of one phase and \|mu\|<=1; the name asmP hides the content |
| H.7 | Exact identity for the trace | `FH.V84KW.NeedTie`, `FH.V84KF.Core`, `FH.RQ.NeedRatio` | `FH.RQ.needTieU_of`, `FH.W13.L.Phys.core_call`, `FH.RQ.ratioU` | restructured | (b) uncut: all coefficients (field sharp of FH.V84KF.Core); cut: only the coefficients selected in FH.Q84.Need.Local3 and FH.Q84.Need.Local4, with own sample times for each bin or pair of bins; number of sample times fixed in advance |
| H2.o | Responses on one cell | `FH.C86Q.Final.NeedExact`, `FH.HR.D84P.ExactBounds` | `FH.RQ.needExactU_of`, `FH.RQ.needWinU_of_stage` | restructured | for K the partition identity needs weights >= 0 and mesh <= 1/2; the Lean M may depend on c,C_beta by quantifier order; the witness depends on the local data only (FH.W17.MX); the error of second responses is M N^-40 (sum \|w\|)^2, summed over a partition (FH.HR.D84P.SecondJet) |
| H.8 | Zero sums and conservation | `FH.V84K.ZeroT`, `FH.Q84M.TimeInput` | `FH.V84K.zeroT`, RQ.time_inputT, RQ.H8bT | restructured | (a) needs eps>0, 3 sigma<=1, even L>=4 as in H.6; (b) is almost sure, for all g and all s<=t at once |
| H2.p | Locality | `FH.V84K.DenLoc`, `FH.K9.EvLoc` | `FH.V84K.denLoc`, `FH.K9.evLoc` | exact | 'near' for event coordinates is FH.K9.Near |
| H2.q | The function varpi | `FH.HR.varpi` | definition | exact |  |
| H.9 | Clock modulus | `FH.C86Q.Final.NeedH9U`, `FH.C86Q.Wire.H9T` | `FH.B86.needH9U` | restructured | interval length at most 1/2; also for lists of marks |
| H.10 | First and second moments | `FH.HR.D84P.first_mean`, `FH.HR.D84P.signed_test` | same | restructured | signed_test takes nonnegativity of the total response as hypothesis; supplied by H2.o(c); no condition on the mesh in (b) |
| H2.r | Supremum over intervals (H16) | `FH.HR.D84G.H16_a` | same | exact | supremum means a square-integrable majorant |
| H.11 | Kernels | `FH.HI.H_11` | `FH.Q84.H_11_prof` | exact | the unit vectors are the two positive coordinate vectors FH.HI.e1 |
| H.12 | Oscillation (H18) | `FH.Q84M.H18Cell` | `FH.Q84.osc_exists` | exact | the same constant o bounds (a) and, as square root, (b) |
| H2.s | Bins | `FH.V84S.disc3`, `FH.V84S.disc4` | definition | restructured | shift is J/m, bin length J/m^2 |
| H2.t | Comparison with matrices | `FH.V84KF.close3`, `FH.V84KF.close4` | same | exact |  |
| H2.u | Exact third derivative | `FH.V84.third_le` | same | exact |  |
| H2.v | Expansion into items | `FH.V84Z.item`, `FH.V84KF.split4` | `FH.V84KF.split4` | exact | S_m is imaginary for each history |
| H2.w | Required form of the joining terms | `FH.J86D.Join.Parts` | definition | restructured | printed in words; the exact form is in FH.J86D.Join.Parts and the structures it uses; FH.J86S.Events.A has no factor mark^2, FH.J86S.Events.bare has it |
| H2.x | Clauses and items | `FH.V84K.Clause3`, `FH.V84K.Clause4`, `FH.V84KW.NeedAt`, `FH.V84K.Reach` | definition | restructured | one-sided: upper bounds only; the lower bound k_0 concerns the five costs in FH.V84KW.Big |
| H2.y | Third clause | `FH.V84KW.C3` | `FH.K9.c3` | exact | only an upper bound of the path side by the matrix side; centring of the density slots is done in the summation, not here |
| H2.z | Fourth clause | `FH.V84KW.C4` | `FH.V84KB.c4_left` | restructured | c4_left has items 1,2,3,8,9 as hypotheses; closed by H2.ab, H2.ac, H2.ae in FH.R20.full to FH.R23.full |
| H2.aa | Items 0, 6, 7 | `FH.V84KW.S0`, `FH.V84KW.S6`, `FH.V84KW.S7`, `FH.V84KW.SB` | `FH.V84KB.s0`, `FH.I7.s6`, `FH.I7.s7`, `FH.V84KB.sb` | exact |  |
| H2.ab | Item 1 | `FH.V84KW.S1` | `FH.RQ.VV.s1` | exact | needs the modulus H.9 at each history; the expectation of the edge parts tends to zero |
| H2.ac | Items 2 and 3 | `FH.V84KW.SAV` | `FH.I1.sav2`, `FH.RQ.sav3_of` | exact |  |
| H2.ad | Items 4, 5, 10 | `FH.V84KW.S4`, `FH.V84KW.S5`, `FH.V84KW.S10` | `FH.I4.s4`, `FH.I4.s5`, `FH.V84KW.s10` | exact |  |
| H2.ae | Items 8 and 9 | `FH.V84KW.SAVV` | `FH.I6.s8`, `FH.W19.savv_98` | exact |  |
| H2.af | Summation | `FH.J86D.Join.Parts.bounds` | same | restructured | Gamma stands for FH.J86D.Join.Costs.total, which is at least FH.J86D.Join.Costs.join |
| H2.ag | Budget of the density field (H19) | `FH.J86D.Join.Moments.budget` | same | restructured | residual written with the sample cost equal to 1 |
| H2.ah | Field identities | `FH.Q84.Field` | `FH.V84KW.needFieldU_of` | restructured | ratio of partition functions stays in the formulas; FH.C86Q.Final.NeedField gives the field for one list of costs (five costs max(1,k_0), sample cost 1), as printed; FH.V84KF.field_use holds for more lists |
| H2.ai | Remark: sign of the square | `FH.Q84.h21_atA`, `FH.V84S.X4_im` | same | exact |  |

## Part I. Back to the electrons: order at every displacement

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| I.0a | one-layer notation | `FH.HI.Hmu`; `FH.HI.GG`; `FH.HI.IsRhoT`; `FH.HI.IsRhoL`; `FH.HI.Local.Good` | definitions (Local.Good realised by `FH.HX.A1_proof`) | exact | IsRhoL and IsRhoT characterise the normalised projection through an orthonormal basis; IsMom quantifies over all implementers of a translation fixing the vacuum |
| I.0b | spins and masses | `FH.HI.HX`; `FH.HI.EX`; `FH.HI.eX`; `FH.HI.mZero`; `FH.HI.mPunct`; `FH.HI.mDisk` | definitions | exact | masses are real parts of expectations |
| I.0c | input from Part H | `FH.HI.HInput`; `FH.HI.InputAt`; `FH.HI.HT1at`; `FH.HI.TrialAt` | `FH.T.U.R3G.left_of` (conditional on Assumed and OnD, discharged later on the chain up to `FH.Main.full`) | exact | the bound is for h=+h_N only, both directions j, with the same beta |
| I.1 | one-layer form | `FH.HR.I_1'` | `FH.HX.I_1_proof` | exact | support condition needs commutation with c and c-dagger outside X; Hermitian terms are part of the statement; V sets nonempty |
| I.2a | filled state | `FH.HI.fill` | `FH.HR.fill_dual` | exact | definition is the sum over failed sets; product formula is a theorem |
| I.2 | properties of filling | `FH.HI.I_2` | `FH.HR.I_2_proof` | exact | holds for every state, no symmetry |
| I.3 | rare failures | `FH.HI.I_3` | `FH.HR.I_3_proof` | exact | uses the trial bound only, not the thermal bound; omega ranges over FH.HI.Canon |
| I.4 | thermal bound as operator inequality | `FH.HI.I_4` (with `FH.HI.I5at`) | `FH.HI.I_4_of` | exact | for h=+h_N |
| I.5 | nonzero modes empty | `FH.HI.I_5` | `FH.HR.I_5_proof` | exact | 0<u0<=1/2 |
| I.6 | Gaussian domination | `FH.HI.I_6` | `FH.HX.I_6_proof` | exact | inverse Laplacian written through any solution f of Lf=g |
| I.7a | symmetric states, spin quantities | `FH.HI.Symm`; `FH.HI.exc`; `FH.HI.vq`; `FH.HI.IsMode` | definitions | exact | e_sigma and z_sigma are Lean definitions whose names contain a Greek letter, so they are not cited by name in the paper (cited through FH.HI.I_7) |
| I.7 | identities for symmetric states | `FH.HI.I_7` | `FH.HX.I_7_proof` | exact | (2) and (3) are real parts |
| I.8 | infrared inequality | `FH.HI.I_8` | `FH.HX.I_8_proof` | exact | N>=10^7, delta<=1e-26 |
| I.9 | first scalar average | `FH.HI.I_9` | `FH.HX.I_9_proof` | exact | L>2*10^10+6 |
| I.10 | second scalar average | `FH.HI.I_10` | `FH.HX.I_10_proof` | exact | polynomial found outside Lean; only the certificate is used |
| I.a | reduction to moments | `FH.HX.av_pow`; `FH.HX.scal_split` | same | exact | two Lean theorems in one statement |
| I.b | content of the numerical certificates | `FH.HX.ck_sound`; `FH.HX.hc_ck`; `FH.HX.pc_ck`; `FH.HX.av_mom`; `FH.HX.tt_far`; `FH.HX.tt_le` | same declarations, with `FH.HX.rows` | weaker | descriptive: exact size bound (tl2 P < 2^399) and integer meshes are not printed |
| I.11 | seed | `FH.HI.I_11` | `FH.HI.I_11_of` (applied to I_7_proof, I_8_proof, I_9_proof) | exact | L>=10^11, u0<=1e-13 |
| I.12 | pointwise bound | `FH.HI.I_12` | `FH.HI.I_12_of` (applied to I_7_proof, I_8_proof, I_10_proof) | exact | part (b) is proved but not used for Theorem 0.1 |
| I.13 | symmetrisation | `FH.HI.I_13` | `FH.HX13.I_13_proof` | exact | same eps_3 as I.3 |
| I.14 | readout | `FH.HI.I_14` | `FH.HX13.I_14_proof` | exact | (1) is for every slope mu |
| I.15 | large displacement equals zero mode | `FH.HI.I_15` | `FH.HX.I_15_proof` | exact | qualitative, no rate |
| I.c | all estimates at one size | `FH.HI.Bundle`; `FH.HI.bundle` | `FH.HI.bundle` | restructured | hypotheses replaced by those of I.16, the lemmas being proved |
| I.16 | order at every displacement | `FH.HI.I_16` | `FH.HR.I_16_of'` and `FH.HI.I_16_of`, assembled in `FH.T.U.R3G.Theorem_0_1_of_assumed` | restructured | conclusion exact; Lean takes the lemmas as hypotheses, here they are proved. The second part (R, 0.21 at large displacement) is not in FH.A.Theorem_0_1 or FH.Main.final |
| I.d | ground space average is rho_L | `FH.HR.rhoL_of_ground` | same | exact | sector uses natural number division 3*L^2/2, exact for even L |
| I.e | passage to Theorem 0.1 | `FH.HR.Theorem_0_1_of`; `FH.A.Theorem_0_1` | `FH.HR.Theorem_0_1_of` | exact | discards the second part of I.16; root hypothesis proved by FH.HX.A1_proof |

## Part J. The induction between sizes and the theorem

| No. | Result | Lean statement | Lean proof | Match | Notes |
|---|---|---|---|---|---|
| J.a | fixed constants, valid list | `FHG.Fix3.Ok` | `FH.R5.upd_ok` | exact |  |
| J.b | variable constants, admissible tuple | `FHG.Par.Ok` | `FHG.Par.exists_ok` | exact | thresholds D_f0, eps_m, R_min come from the other Parts |
| J.c | variable constants can be chosen | `FHG.Par.exists_ok` | same | exact | last sentence is the special case of a raised threshold |
| 0.2 | exponents exist | `FH.R3.Fx_ok` | `FH.R5.upd_ok` | exact | an explicit family, not a characterisation |
| J.d | class of admissible fixed constants | `FH.R5.Itm` | `FH.R5.exF_T` | exact |  |
| J.e | fixed constants can be chosen | `FH.R5.exF_T` | same | exact | K_t and eta are only shown to exist |
| J.f | whole order of constants | `FH.T.U.R3G.left_of` | `FH.RiskH.NP.Toll.Theorem_0_1_of_compare` | restructured | quantifier order read from left_of, HInput_from, HInput_all, Theorem_0_1_of_compare, Theorem_0_1_of_assumed and I_16_of'; prefix constants are functions of the list and the tuple; eps_2^* limits eps_2 of the torus potential, not eps |
| J.g | abstract assertions | `FH.J.Asserts` | `FH.J.J_2` | exact | F is asserted only for sides at least 3/2 D_f |
| J.h | torus inputs | `FH.J.TorusInputs` | `FH.T.U.torusInputs` | exact | hypotheses of J.i, J.k, J.2; proved in J.p |
| J.i | side L_1(n) | `FH.J.exists_L₁` | same | exact | threshold independent of eps |
| J.j | threshold e(n) | `FH.J.e` | `FH.J.e_pos` | exact |  |
| J.k | supply for G.14 | `FH.J.supply_G14` | same | exact |  |
| J.1 | power of a logarithm is small | `FH.J.logpow_small` | same | exact | the declaration FH.J.J_1 exists but is not used |
| J.l | almost minimal bad side | `FH.J.exists_almost_minimal` | same | exact |  |
| J.m | candidates and inputs at a side | `FH.J.SideInputs` | `FH.T.U.side_from` | exact | hypotheses of J.2; proved in J.p |
| J.2 | all sides are good | `FH.J.J_2` | same | exact | n only shown to exist, by contradiction; no value |
| J.n | why there is no circle | `FH.J.SideInputs` | `FH.J.steps` | restructured | a reading of which hypotheses each input has |
| J.o | reading of the assertions | `FH.T.U.As` | `FH.T.U.J_from` | restructured | slope asked only where one exists; existence for small eps enters in J.q |
| J.p | the inputs hold | `FH.T.U.J_from` | `FH.T.U.side_from` | restructured | statement combines torusInputs, the step theorems and side_from; input 1 at a side is proved without its premise on F and L |
| J.q | what Part H delivers | `FH.HI.HInput` | `FH.T.U.R3G.left_of` | exact |  |
| J.r | order in the averaged ground state | `FH.HI.I_16` | `FH.HR.I_16_of'` | weaker | that clause is not in the final theorem |
| J.s | Theorem 0.1 | `FH.Main.final` | same | exact | eps_* only shown to exist; depends on r only |
| J.t | joining Parts C, G, H | `FH.RiskH.NP.Toll.Theorem_0_1_of_compare` | `FH.Main.full` | restructured | NeedCompareU, NeedRules, NeedH13 proved by needCompareU, FH.P84R.needRules, FH.C86Q.Final.needH13_of |
