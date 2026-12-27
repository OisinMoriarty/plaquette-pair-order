# Sentences of the paper with no Lean counterpart

In the PDFs these passages carry a margin mark. They are context, credit, explanation, or facts about the checking. The formal proof says nothing about them. The list is generated from the LaTeX sources.


## main.tex

1. The statement is a theorem in the proof assistant Lean 4 with no unproved assumption, and it uses only Lean's three standard axioms.
2. The proof was found and formalised by AI systems.
3. This paper gives the statement, its limits, the strategy, and what the formal check does and does not establish.
4. A supplement contains the argument.
5. \textbf{How to read this paper.} Names in brackets are Lean declarations.
6. Some of them are definitions, and among these some define a statement and are not its proof.
7. Most intermediate theorems have hypotheses, which are discharged later on the way to the final theorem.
8. The map gives the proof of each statement.
9. A margin mark $\circ$ shows a passage with no Lean counterpart: context, credit, explanation, or remarks on the checking itself.
10. These passages are not covered by the formal proof.
11. The Lean code, the frozen statement and the records of the checks are at \url{https://github.com/OisinMoriarty/plaquette-pair-order}, version 1.0.0.
12. At the root the density interaction that the link creates between neighbouring plaquettes at second order in $\eps$ vanishes, and an exchange of electron pairs remains.
13. The bracket \texttt{[NeZero L]} says $L\ne0$.
14. Appendix~\ref{app:defs} quotes every definition that the statement uses.
15. Nothing is claimed for odd $L$, for open boundaries or for other shapes, and no value of $L_0$ is given.
16. Other fillings and unequal spin numbers are not covered.
17. If this space has dimension greater than one, the theorem does not say that every ground state has the order.
18. Uniqueness is neither proved nor assumed.
19. This is not the Hubbard model with nearest-neighbour hopping on the square lattice.
20. Zeros of $V$ outside this interval are not considered.
21. Nothing is claimed for other $r$, for complex hopping, or for a repulsion other than $2$ in units of the hopping inside a plaquette.
22. The proof uses that the hopping is real; see the supplement, Part H.
23. No value and no lower bound for $\eps_*$ is proved.
24. Unverified remark: the constants chosen in the proof suggest a threshold far too small for a numerical or experimental test.
25. The theorem is about principle, not about a realistic parameter range.
26. \textbf{Zero temperature and one observable.} Nothing is claimed about positive temperature, a superfluid or Meissner response, a spectral gap, or states with broken symmetry.
27. ``Pair order'' in this paper means the two displayed bounds and nothing more.
28. These are the definitions in the file \texttt{FH/A\_Model.lean}, with \texttt{FH/A\_Fock.lean} for the first four, without their comments and the proofs of closure under addition and scalars.
29. Variables that are not bound are \texttt{M P I :
30. Type} (finite where needed), \texttt{l :
31. Lay P I}, and \texttt{L :
32. \ensuremath{\mathbb N}} with $L\ne0$.
33. The map from every result of the supplement to its Lean declaration is the last section of the supplement and the file \texttt{docs/MAP.md} of the repository.
34. All sentences without a Lean counterpart are listed in \texttt{docs/FLAGGED.md}.

## intro.tex

35. Whether electrons that only repel each other can form a superconducting ground state is a central question about the Hubbard model.
36. For the uniform square lattice much of the phase diagram is still disputed \cite{ABKR22}.
37. A simpler setting is an array of small clusters with weak links between them.
38. One four-site plaquette can gain energy by holding electrons in pairs although the interaction is repulsive, and weak links let the pairs move.
39. The physical picture of superconductivity in such arrays is well established in the physics literature, by perturbation theory and by numerical work on the resulting model of pairs (Section~\ref{sec:prior}).
40. This paper does not add to that picture.
41. It gives a proof, for one specially chosen link, that the ground-space average of the electron model itself has long-range pair order in two dimensions.
42. The order of limits is the difficult point: the link hopping is small but fixed while the array grows, so the errors of perturbation theory are not small compared with the energies that decide the order.
43. The proof has to control every correction uniformly in the size.
44. The special link is a price for the proof.
45. It is chosen so that the density interaction between neighbouring plaquettes vanishes at second order.
46. What then remains at leading order is the quantum XY model, for which the order at zero temperature is known and strong tools exist.
47. The present method does not extend directly to a link with nearest-neighbour hopping only.
48. A numerical second-order calculation gives there a density interaction nearly as large as the pair exchange, and it adds negative weights of the same size to the path expansion described in Section~\ref{sec:strategy}.

## prior.tex

49. All the works cited here were opened at their source, mostly in part.
50. The file \texttt{docs/REFERENCES.md} of the repository says for each how much was read; the list of references marks those of which only the abstract was read.
51. The statements ``we found no'' refer to a search on 27 December 2026 and are not proofs of priority.
52. Pair binding in small Hubbard clusters was found in exact calculations by White, Chakravarty, Gelfand and Kivelson \cite{WCGK92}, after proposals for fullerene molecules \cite{CK91}.
53. Scalapino and Trugman explained why the operator that takes the four-electron ground state of a plaquette to the two-electron ground state has $d$-wave symmetry \cite{ST96}.
54. Altman and Auerbach built an effective model of bosons and fermions from plaquette states for the uniform lattice \cite{AA02}.
55. Tsai and Kivelson used the weak link hopping as the small parameter \cite{TK06}.
56. Yao, Tsai and Kivelson wrote the second-order model of hard-core pairs and mapped it to an XXZ model at the filling used here, three electrons per plaquette.
57. For nearest-neighbour links and small enough repulsion they predicted a superfluid ground state, using known numerical results for the model of pairs \cite{YTK07}.
58. Rey and coauthors treated the states with two and four electrons as the two components of a spin and proposed experiments with cold atoms \cite{Rey09}.
59. A recent experiment on a quantum computer used the same plaquette states at the same repulsion, $U=2$, on $36$ sites, with uniform links and at a different filling \cite{Gra25}.
60. The two-level picture, the exchange of pairs and the expectation of order at this filling are therefore due to these authors.
61. The present work differs in two ways: the link is chosen so that the second-order density interaction vanishes, and the order is proved for the electron model at fixed link hopping.
62. In the works we read, the density interaction is changed by varying the repulsion, by hopping that depends on the spin \cite{Rey09}, or by diagonal links \cite{IOB10}.
63. We found no earlier choice that makes it vanish.
64. A solvable array of plaquettes in infinite dimension \cite{HBKL20}, and a paper with an exact proof that two holes bind followed by mean-field theory \cite{KL19}, have similar titles but different content.
65. At this filling the leading model is the quantum XY model for spin one half, or equivalently hard-core bosons at half filling.
66. The method of infrared bounds is due to Fr\"ohlich, Simon and Spencer \cite{FSS}.
67. Dyson, Lieb and Simon extended it to quantum spin systems, including the XY model in three or more dimensions \cite{DLS}.
68. Kennedy, Lieb and Shastry proved order in the ground state of the XY model in every dimension greater than one \cite{KLSXY}.
69. Misaki proved condensation in the ground state of hard-core bosons on the square lattice at all densities \cite{Misaki}, and order in the XXZ model at half filling for anisotropy $0\le\Delta<1$ \cite{MisakiXXZ}.
70. The central tools for the zero mode come from Misaki's preprint \cite{Misaki}: the folded basis of two copies (Section 3.3 there, equations 3.6 to 3.8), and the crossed current with opposite phases on the two hopping channels (Section 4.1 there, Lemma 6).
71. They were introduced for bosons.
72. The present proof uses them for two copies of the electron system.
73. The use of a phase that depends on the occupation numbers, with a flow that cancels the mixed term, is due to D'Ambrosio (\cite{DAmbrosio}, Section 1.3 and Proposition 3.1 there), who builds on Misaki's fold.
74. The page of each preprint states that its text is primarily generated by AI.
75. We checked what these sources state, not whether their proofs are correct.
76. Our theorem does not depend on them: every step used here is proved in the Lean development.
77. Mishra and Senthilkumar proved N\'eel order for the half-filled repulsive Hubbard model at large fixed repulsion in three or more dimensions, and in two dimensions with the help of a further result on the Heisenberg model \cite{MS}.
78. They compare with the Heisenberg model on finitely many scales and then continue to all sizes by an induction over scales for the Hubbard model itself.
79. The present proof has the same general plan: a comparison with the XY model up to a finite size, then an induction over sizes for the electron model.
80. This plan is theirs before it is ours.
81. The quantities that are passed from one size to the next are different: in \cite{MS} the probability that cells fail a regularity condition, here bounds for the free energy of space-time cubes with prescribed flux.
82. For the attractive model at half filling they also obtain pair order.
83. Yang introduced the notion of off-diagonal long-range order \cite{Yang62} and found eigenstates of the Hubbard model that have it, which are not claimed to be ground states \cite{Yang89}.
84. For attractive interactions, pair order in the ground state was proved for example by Shen and Qiu on some bipartite lattices \cite{ShenQiu}.
85. For infinite repulsion with additional pair-hopping terms, Tanaka gave exact ground states with pair order \cite{Tanaka04}.
86. In two dimensions pair order at positive temperature is excluded:
87. Koma and Tasaki proved that pair correlations decay at least as a power of the distance \cite{KT92}.
88. For this reason our theorem concerns the ground space.
89. At half filling Fauseweh has announced a proof that the repulsive Hubbard model on bipartite lattices has no superconducting order in its ground states \cite{Fauseweh}.
90. This does not conflict with our theorem, which is at three quarters of an electron per site.
91. We found no earlier proof of pair order in the ground state of a two-dimensional electron model whose only interaction is on-site repulsion, away from half filling.
92. The search covered arXiv and the Hexagon preprint server up to 27 December 2026.
93. It does not show that no such work exists.
94. Lean 4 is described in \cite{Lean4} and Mathlib in \cite{mathlib20}.
95. Other results in mathematical physics have been found by AI systems and checked in Lean; see for example \cite{Osh26,KNNS26}.
96. We follow their practice of stating who did what.

## strategy.tex

97. This section is a guide.
98. The letters refer to the Parts of the supplement, where every statement is given in full with its Lean name.
99. Statements are simplified here, and the hypotheses are left out.
100. Many of the names below denote statements; their proofs are in the map.
101. One plaquette with two or four electrons has a unique ground state, $\ket2$ or $\ket4$.
102. Moving a pair from $\ket4$ to $\ket2$ is the operator $b_x=\ket2\bra4$, and between these two states $D_x$ has the matrix elements of $b_x$ times a number $d_*$ with $|d_*|>2.71$.
103. At second order in $\eps$ the link gives an exchange of pairs and a density interaction.
104. At $r=r_*$ the density interaction vanishes.
105. What remains at leading order is a quantum XY model with energy scale $\eps^2$, together with states outside the two levels, which cost an energy of order one, and higher corrections.
106. To control the zero mode we take two independent copies of the system and add a weak field $h$ times the current that moves a pair from one copy to the other copy on the neighbouring plaquette.
107. For the pure XY model this folded two-copy construction, and the use of the crossed current, are due to Misaki \cite{Misaki}.
108. In a suitable basis the doubled model has a path expansion whose main part is positive.
109. Here $H$ is not the Hamiltonian of Section~\ref{sec:model} itself.
110. It is that Hamiltonian after subtraction of constants, a unitary rotation, division by $a_*\eps^2$ with a fixed number $a_*>0$, and subtraction of $\mu Q$, where $\mu$ is a chemical potential and $Q$ is half the number of electrons minus $N$.
111. The inverse temperature $\beta$ is of order $N^3$ in these units.
112. It says that a small crossed field gains only a quadratic amount of energy, with a constant that does not depend on the size.
113. For electrons the path expansion is not positive: the states outside the two levels and the corrections carry signs.
114. Part C removes them stage by stage.
115. At each stage the shortest signed labels are averaged over a large cube with the outside held fixed, and the average is absorbed into a real local potential.
116. What is left is a positive measure on paths with a real local potential, plus an error that is small compared with every power of the size.
117. The averages require a positive comparison estimate at the same size, so this step cannot be done before the induction.
118. The quantity to be bounded is the free energy of a space-time cube with prescribed flux through its walls.
119. If the desired bound failed at arbitrarily large sizes, the rescaled failing currents would have a limit that minimises a convex functional with quadratic bounds.
120. That is strictly better than the surface order, and it contradicts the failure.
121. The assertions at one size use those at smaller sizes, so they are proved in a single induction, in which every constant is chosen before anything that depends on it.
122. This step argues by contradiction with a limit of failing sizes, so it gives no explicit constants.
123. The bounds of step 4 hold at inverse temperatures of order $N^3$, in the units of step 2.
124. They give the estimate of step 2, a bound for a Duhamel two-point function by density fluctuations, and an exponential bound for the difference between the numbers of up and down electrons.
125. Together these show that the canonical minimum of the energy lies within $C/N$ of the unrestricted minimum, for a suitable chemical potential.
126. The bound of step 2 shows that in the ground space the nonzero modes in a small disk of momenta carry little weight, uniformly in the size.
127. Plaquettes outside the two levels are rare, and filling them gives a state of the XY model with a small excess energy per plaquette.
128. Reflection positivity then gives a Gaussian domination bound of the type introduced by Fr\"ohlich, Simon and Spencer \cite{FSS} and extended to quantum systems by Dyson, Lieb and Simon \cite{DLS}.
129. Applied to that state, it leaves a definite amount of pair amplitude in a small disk of momenta.
130. Since the nonzero modes carry less than that amount, the rest is in the zero mode.
131. Finally, the order in the two-level operators is converted into order of the electron pair operators.
132. The numerical constants are $0.0305\,d_*^2>0.21$ and $0.0137\,d_*^2>0.09$.
133. The statement \texttt{FH.HI.I\_16}, which is proved on the way from the inputs of Parts B to H, has a second conclusion that is not part of Theorem~\ref{thm:main} and is not stated in Lean as a separate theorem without hypotheses: at displacements beyond a distance that does not depend on $\eps$, the correlation is asymptotically at least $0.21$.

## verified.tex

134. Lean reports that it depends on three axioms only:
135. \texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}, the standard axioms of Lean's classical mathematics.
136. The following checks were made.
137. They are facts about computer runs and are not themselves Lean theorems.
138. \begin{itemize}[leftmargin=*] \item All modules were compiled from the sources on two computers.
139. \item Every constant of the development was scanned for axioms.
140. None uses an axiom other than these three, so none uses \texttt{sorry} or compiled evaluation as a proof.
141. \item The compiled proofs were sent through Lean's kernel a second time, in slices of 30 modules.
142. A forged proof of a false statement, inserted as a test, was rejected.
143. \end{itemize} The runs on the released sources are recorded in \texttt{docs/AXIOMS.txt} of the repository.
144. A theorem can be correct and say something other than intended.
145. Four controls address this.
146. They are Lean theorems in the folder \texttt{audit}.
147. So the order is an effect of the links and not of the definitions.
148. This last sentence is an interpretation.
149. Lean verifies that the statement in Section~\ref{sec:beside} follows from the axioms.
150. It cannot verify that the statement means what we intend: that the matrices defined in Appendix~\ref{app:defs} are the electron model described in words, that $\rho_L$ is the average a physicist would use, or that the two bounds deserve the name pair order.
151. A person must read about 150 lines of definitions to decide that.
152. One also has to trust Lean's kernel, the compiler and hardware that ran it, and the Mathlib definitions that the statement uses: finite sums, matrices, complex numbers, spans and least elements.
153. The English text of this paper and of the supplement is not checked by Lean.
154. It was written from the Lean statements by AI systems and compared with them by AI systems.
155. Where the text and the Lean code differ, the Lean code is what has been proved.
156. The file \texttt{docs/TEXT\_CHECK.md} says how far this comparison went.
157. No human expert has refereed the proof.

## contrib.tex

158. \textbf{The proof was found and formalised by AI agents.} The systems were OpenAI's Codex (mainly the model gpt-6.3-astra) and Anthropic's Claude (mainly Claude Opus 5.6 in Claude Code), used in many separate sessions during December 2026.
159. A Codex agent produced the first candidate proof of the theorem for this model.
160. Codex and Claude agents then reviewed it against each other, found errors, repaired them, and wrote the formal proof.
161. One theorem of an intermediate version was found to be false as stated and was replaced.
162. All proofs in Lean, and the text of this paper, were written by these systems.
163. \textbf{What the author did.} The author started and directed the project; chose the problem, and chose to keep the hopping fixed while the size grows; supplied several of the literature leads; set the rules for stopping and for measuring progress; required adversarial reviews, a search for counterexamples and an audit of the hypotheses; required that a second, separate reviewer accept a text before it was frozen; asked for the formal proof and set its standard; and provided the computers.
164. The author did not find the proof, did not write the Lean code, and does not claim to have checked the argument line by line.
165. \textbf{What Lean verifies} is that the displayed formal statement is a theorem.
166. \textbf{What Lean cannot verify} is that this statement means what we intend.
167. That judgement rests on people reading the definitions.
168. \textbf{Responsibility.} AI systems cannot take responsibility for a paper.
169. The author takes responsibility for releasing it, on the basis of the checks described in Section~\ref{sec:verified}.

## supplement.tex

170. This supplement gives the argument for the theorem of the main paper.
171. It was written from the Lean development, not from an earlier text.
172. Each definition and statement carries the names of the Lean declarations in brackets, and each proof names the declarations whose steps it describes.
173. A margin mark $\circ$ shows a passage with no Lean counterpart.
174. The texts of the proofs are condensed descriptions: they give the mechanism and the main estimates, and leave routine constants to the Lean code.
175. The Lean code is the proof.
176. Where a description and the code differ, the code is right.
177. Where a constant is written $C$, the Lean code has a specific or an existentially quantified constant.
178. The numbering (A.1, B.D1, and so on) is the one used in the Lean sources.
179. It has gaps, because some numbers belonged to steps that the final proof does not use.
180. Lower-case letters (A.b, C.g) are results that were added when this text was written.
181. The order of the Parts is the order of reading, not the order of proof: the assertions of Parts C to H at one size depend on assertions at smaller sizes, and Part J joins them.
182. The map at the end lists every result with its Lean statement and its Lean proof.
183. ``Exact'' means that the text and the Lean statement have the same content, ``weaker'' that the text says less, and ``restructured'' that the text combines or splits Lean statements.
184. This judgement is a reading, not a theorem.
185. A fuller version, with remarks on each entry, is in \texttt{docs/MAP.md} of the repository.

## partA.tex

186. This Part fixes the electron model and turns the exact trace of the doubled model into an integral over ordinary paths of an XY model, decorated by rare and strongly suppressed marked configurations.
187. The marked configurations carry the electron degrees of freedom outside the two selected levels of a plaquette, and all corrections to the effective spin model.
188. Later Parts use only the statements collected here.
189. So the on-site repulsion is $U=2$ in units of the hopping along the perimeter of a plaquette.
190. The sum over links runs over pairs (point, direction).
191. For $L=2$ two plaquettes are joined by two such links and their bond is counted twice.
192. This has no effect on the theorem, which concerns large $L$.
193. This is proved in the library, but the main theorem does not use it: the theorem is stated for every ground basis.
194. All later statements hold for every set of data with the properties in Lemma~A.h, which we call good data.
195. The bounds on $v_0$ and $f$ in Lemma~A.1 are not needed later: the constants below may depend on these two numbers.
196. The first rotation removes the part of the hopping that connects successful pairs of plaquettes to failed ones.
197. The second removes the same part of the terms of second order.
198. The numbers $v_0$ and $f$ are subtracted because they multiply conserved quantities.
199. In exchange units $J_*$ becomes $-\frac12$.
200. This is the ferromagnetic exchange of the XY model.
201. Lemmas~A.4 and~A.i are combined in Lemma~I.1 of Part~I, which Part~H also uses, to compare $H_\mu$ with the XY Hamiltonian.
202. The variable $b$ is a spatial tilt, $v$ a change of the slope, $s$ the crossed field between the layers, and $g$ the activity of the pins.
203. The real field $s$ replaces an imaginary field that couples to the crossed current.
204. Item~1 has no smallness condition: the letters add up to the generator for every positive hopping.
205. Smallness enters only when the sizes of the letters are compared with the energies of failed labels.
206. The constant $K$ is finite and explicit as a formula in the data, but no numerical value of it is claimed.
207. No supertrace appears, and no positivity of the marked weights is used.
208. The restriction to $g\ge0$ and $|s|\le\frac12$ is what makes the ordinary path weight nonnegative at real fields.
209. Versions with open boundary in time, or with other diagonal insertions than the spin field of Lemma~A.11, are not verified.
210. The recursion treats all slabs at once.
211. No factor is lost at the boundaries between slabs, because the failed state is summed freely only at time zero.
212. The constant $c_D$ is not evaluated, and no explicit numerical threshold for the hopping is claimed in this Part.
213. What matters later is the form of the condition:
214. $\eps$ may be chosen after $\Lambda$ and $\kappa$, and it has to be exponentially small in them.
215. Item~3 is the smallness of the starting family with which the scheme of Part~C begins.
216. Item~2 together with the count of the auxiliary edges in Lemma~B.2 gives the pointwise bound in terms of the number of edges.
217. Lemma~A.11 is used in Part~H to show that a sector with nonzero total spin does not lower the energy.
218. The effect of the field is confined to components that wind around the whole period.

## partB.tex

219. This Part fixes the geometric objects used in all later Parts: boxes, histories, graphs of prescribed operators, wall records, exteriors, admission tests, flags and weighted kernels.
220. It then proves the estimates on these objects that do not depend on the construction of the effective potential.
221. The model and its path expansion are in Part A.
222. The construction of the potentials (the prefix) is in Part C, the limiting problem is in Part E, and the assertions F and P are stated and proved at one side in Part F.
223. Part J joins all sides by an induction.
224. A warning on words.
225. In this Part a record of fixed constants is called admissible if it satisfies the list in Definition~B.D2.
226. It is a part of the list of Definition~J.a, which is called valid there.
227. In Part~J, and in Parts C, F, G and H, an admissible list satisfies the further conditions of Definition~J.d.
228. All bounds below are for kernels with values in $[0,\infty]$.
229. We write $\log^+x=\max(0,\log x)$ and $h(u)=\min(u^2,|u|)$.
230. The letter $C$ denotes a constant whose dependence is stated.
231. A statement about a potential is a statement about every potential in the stated class.
232. The next lemma counts the edges drawn for a marked component of the expansion of Part A.
233. Its notation (letters $l$ with set $X_l$, degree and source, failed sites, footprint, $d_{\rm tot}$, $T_f$ and $k_Z$) is that of Part A, and time is measured in units of $\tau$.
234. We now describe one step of the clearing argument.
235. Inside a parent box $Q$ we look at a smaller cube $V$ on which the induced record is admitted.
236. The kernel of $V$ with its part of the graph and of the flags is compared with the unmarked kernel of $V$.
237. Then $V$ is filled again.
238. The parent keeps a new graph in which the part inside $V$ is replaced by caps.
239. Theorem B.10 removes all full edges and all flags that are deep inside a cube, at a price per edge and with a gain per flag.
240. Its inputs are an estimate for one flag at every intermediate side and a lower bound at the smallest side.
241. The proof goes by induction on the number of full edges plus the number of flags.
242. A flag, or a full edge, is removed by climbing a ladder of scales.
243. At each scale either most placements at that scale are not admitted, and we go to the next scale, or there are many admitted placements, and one of them is used for an exit as in Lemma B.6.
244. A more general form with a measure on configurations and with crossing edges is not verified and is not used.
245. The potentials to which Theorem B.10 is applied are the partial sums of the prefix of Part C, at scale $R_j$.
246. The next two theorems are the forms used there.
247. The local inputs are those of Definition~G.0g: the assertions F, P and L at the reference potential of each side, and Theorem D.4.
248. They are supplied by the induction of Part J.
249. The exponents $T_D$ and $D^3$ are comparable only on a small part of the range.
250. The proof shows more than (B26): the numerator is smaller than $\exp(-CD^3)$ for every fixed $C$, and the denominator is at least $\exp(-C_1D^3)$ for one fixed $C_1$.
251. The following statements that one might expect in this place are not stated as separate results, because the final theorem does not need them or because they appear inside other Parts: a bound for the joint failure of several flags without independence, a partition of the reserved balls by boxes, joining by reflection across a seam, an exchange lemma for blanks on admitted walls, and the clocks of moving cuts.
252. We make no claim about them here.

## partC.tex

253. The exact trace of Part A is an integral over histories of a sum over signed local labels.
254. In this Part the shortest labels are averaged, stage by stage, over a large cube around them, with the history outside the cube held fixed.
255. The averages are exponentiated and become a real local potential.
256. An exact identity shows what is left: products of overlapping labels, labels that carry a failure flag, and small remainders.
257. The size of what is left is controlled at every stage.
258. The Part is written for an abstract path model, because the same estimates are used for several concrete ones.
259. The concrete model is the space-time torus of Part A.
260. Histories, marks and the exact trace are defined in Part A.
261. Cubes, records, walls, tests, flags and the kernels with weights are defined in Part B.
262. The positive comparison used as input, called (LC) below, is a hypothesis in this Part.
263. It is proved in Theorem~B.h at rate zero and in Theorem~G.8 at positive rates, from the assertions at smaller sides that the induction of Part J supplies.
264. Some letters have another meaning here than in other Parts.
265. The exponent $\nu$ of this Part is the exponent $\nu_t$ of Definition~J.a, and not the density $\nu$ of Part~B.
266. The number of moves $K(\omega)$ is not the scale ratio $K$.
267. The constant $C_P$ in the stages is not the period constant $C_p$.
268. The size $m_A$ of a label is not related to the subgradient $m$.
269. The slope range at $S$ is the set $I_S$ of Definition~G.0c, which is also the interval of Definition~J.o.
270. The subgradient $m$ is fixed there.
271. Theorems~B.h and~G.8 give the comparison for cubes in the plane, with the prefix potential defined below, when the induction of Part J supplies the assertions at smaller sides.
272. The construction of the stages runs on a torus, with the potential of the torus.
273. The passage between the two is the subject of this subsection.
274. It is needed only for histories in general position, and it is proved only for them.
275. Only first and second differences are stated, because only these are used.
276. No bound on higher derivatives of the pressure is claimed.

## partD.tex

277. This Part proves lower bounds for kernels with prescribed wall data.
278. The guiding idea is to fill a box by smaller boxes whose lower bounds are known, to choose integer data on the new interfaces, and to integrate over the times of the new interface actions so that gluing costs only a surface term.
279. The results go to Part J, where they are used as the lower half of the induction.
280. A box at the wall of a larger box inherits wall data that are only controlled by the tests.
281. Such a face is called raw.
282. The next proposition bounds the kernel of one such box directly.
283. It replaces a decomposition into regular boxes and terminal boxes with separate bookkeeping.
284. To gain flux at the cost of order $a^2$ per volume we need histories with a prescribed current that can be repeated in space and time.
285. They are found on a torus, where the pressure as a function of the field is under control.
286. At a point where $q$ is differentiable with gradient $v$, near-maximisers of the open problem at field $a_Dz$ have current close to $a_Dv$ on most of the cube.
287. The next lemma turns this into a lower bound at zero field for a core with prescribed good wall data.
288. Three features matter: the lower bound is for an integral over a finite family of wall data, the good phases have measure bounded below, and the tilt is removed only after the integration.

## partE.tex

289. This Part is pure analysis on a cube.
290. It has five pieces: convex functions with quadratic bounds; an interior growth estimate for minimal currents with an exponent strictly above $2$; the trace space of the cube and its description by dyadic wall data; a convex obstacle problem with its dual; and the approximation of a current by fields that take finitely many exposed values.
291. Part F uses the gain, the wall limits and Theorem E.16.
292. Part D uses Lemmas E.2, E.13 and E.k and Theorem E.15(7); Lemmas E.3, E.12, E.20 and E.21 are used to prove Lemma E.k.
293. The numbering has gaps on purpose.
294. The numbers E.4 to E.8, E.10 and E.17 to E.19 belong to steps that the verified proof does not use, or replaces by the lettered lemmas below.
295. In particular no weak convergence of tilted laws is used:
296. Part F takes limits of expectations along an ultrafilter and hands a linear functional directly to Theorem E.16.
297. So the trace space itself never appears.
298. Its dual is realised as an annihilator, which is all that is needed.
299. The statements below about $H^{-1/2}$ are statements about functionals on $H^1(Q)$.
300. The verified proof assumes no theorem of analysis beyond what is in the Mathlib library.
301. This subsection lists the facts about Sobolev spaces that are used, and how each is obtained.
302. Several general theorems were not in the part of Mathlib that the build uses, and the sources contain copies of the corresponding Mathlib files.
303. Those used in this Part are partitions of unity, bump functions and convolution, the Riesz, Markov and Kakutani theorem, the Gagliardo, Nirenberg and Sobolev inequality, and Caratheodory's theorem.
304. Completeness of $L^2$ is taken from Mathlib.
305. The Poincare inequality, the representation in Lemma E.b, the continuity estimate of Morrey type and the finite covering lemma of Vitali type are proved in the sources.
306. Rademacher's theorem, De Giorgi or Moser iteration, Gehring's lemma, reflexivity and weak compactness of $H^1$ are not used.
307. Neither $C$ nor $\eta$ is given by a formula.
308. The exponent comes from a decay factor $1-1/S$ per level, where $S$ is a polynomial in a constant that also contains the derivative bounds of a smooth cutoff function, and those bounds are only asserted to exist.
309. An explicit value of $\eta$ is therefore not a verified statement.
310. What matters later is only that $\eta>0$ depends on $\omega$ alone.
311. Neither smoothness nor strict convexity of $q$ is assumed.
312. The plan of the proof is as follows.
313. First replace $q$ by a regular law with a Lipschitz flux; every later constant must be independent of the regularisation.
314. For regular laws prove a reverse inequality for the fourth power of the gradient.
315. Then show that a cube carrying energy forces many disjoint cubes to carry fourth moment, and compare this with a stopping argument that removes a fixed fraction of the fourth moment at each level.
316. From here to Lemma E.g the law is regular.
317. The numbers $t$ and $L$ may be used to show that quantities are finite, but no bound may depend on them.
318. The exponent $2$ is the surface order.
319. One factor $s/R$ in the squared inequality comes from the number $R/s$ of disjoint cubes, and three come from scaling.
320. The gain above $2$ comes only from the factor $\delta^n$ with $n$ of order $\log(R/s)$.
321. Items (4) to (6) of the usual list, on the existence of a dual maximiser and its contact relations, are not needed.
322. Item (2) at $\lambda=0$ is not claimed: by the second part of (7), $\mathcal C_0(\ell)=0$, and this value need not be attained.
323. Part F produces, in a limit, a linear functional $L$ on continuous fields: the limit of the expected current tested with the field.
324. Two inequalities are known, one from exponential moments and one from the boundary.
325. The next theorem turns them into a current to which Theorem E.9 applies.
326. The variation is made at every strict function before the supremum is taken.
327. This is why neither a maximiser of the dual problem nor any regularity of the set where it touches the obstacle is needed.
328. This lemma is the only place where the gain enters the many-body argument.
329. Part F compares $z^{2+\eta}$, multiplied by the powers of $z$ that come from its tests, with a fixed reserve, for scales $z\le2/K$ with $K$ large.
330. The threshold for $K$ depends on $\omega$, $\eta$, $\xi$ and $N$.
331. See the proof of Theorem F.22.
332. Part D needs, for given wall data, a field on a fine grid of cubes with exact fluxes across all faces, such that most cubes carry a constant slope $\nabla q(z)$ from a finite list, and the total cost is close to the minimum.
333. Lemma E.20 produces grid fields close to a given field.
334. Lemma E.21 produces the finite list.
335. Lemma E.k combines them.
336. The order of the choices matters in Part D: the bound on the slopes and the margin $\epsilon_1$ do not depend on the accuracy $\epsilon'$ of the face values.

## partF.tex

337. This Part proves the assertions at a side $D$ from the assertions at smaller sides.
338. The method is the same each time.
339. Suppose that an assertion fails at $D$ along a sequence of sides tending to infinity.
340. The failure gives a probability law on histories in a cube of side $D$ whose partition function is large.
341. We call it a witness.
342. Such a law spends little energy, so typical smaller cubes inside it pass all the tests of Part B.
343. For these cubes the assertions at smaller sides apply, and they give a partition function smaller than the assumed one.
344. Two warnings on letters.
345. In this Part $d$ is the depth fraction of Definition~J.a, while in Part~G it is the side of a torus.
346. The letter $m$ is the net charge of a wall, while in Parts G and J it is the subgradient of the pressure.
347. From Definition~F.g on, the letter $Q$ with an argument, as in $Q(z)$, is a density; it is called $q$ in Parts D and E.
348. Without an argument $Q$ is a cube.
349. The last item is Theorem~D.4, a weak lower bound that holds without the induction.
350. The losses $\frac1{100}$ pay for reading an assertion with the potential of $D$ instead of the potential of $s$.
351. The threshold $D_{f,0}$ is always chosen before the sequence.
352. The label F.3 is not used.
353. The same holds for F.9 to F.11 and F.13 to F.16.
354. What the proof needs in their place is contained in the proofs of Propositions~F.12 and F.17.
355. Lemma~F.6 is used only in Theorem~F.22, after Lemma~F.1 has been proved at the side $D$.
356. The constant obtained in the proof does not depend on the mode; the statement allows it to do so.
357. The bounds for mean currents, for the cost of sources, and for the difference between lattice and geometric fluxes are steps of the proof above.
358. We do not state them separately.
359. Test 6 is the hardest of these tests.
360. The idea is that a region without free events is expensive, because free events carry a positive part of the pressure.
361. Varying fields are not needed as a separate statement.
362. In the next section they are approximated by fields which are constant on dyadic cubes.
363. Theorems~F.20 and F.22 with Lemma~F.1 are what Part J needs from this Part, together with Proposition~F.19 for the tori.
364. The orders of dependence are:
365. L at $D$, then F.6, then F at $D$; and separately P at $D$.

## partG.tex

366. In Lean it is the total function \texttt{deriv}, which is zero where no derivative exists.
367. That the derivatives exist is not part of the cited statements.
368. This Part compares the exact doubled trace on a torus with the reference path integral of Part C, and derives upper bounds for unmarked kernels on cubes from the resulting periodic pressure.
369. The bounds are used in the induction of Part J and in the limiting problem of Part E.
370. The Part has four steps.
371. Lemmas G.1 to G.6 are operator estimates for one layer.
372. Items G.7 to G.11 are comparisons of path integrals on small cubes and on tori.
373. Items G.12 to G.14 give a quadratic lower and upper bound for the periodic pressure.
374. Items G.15 to G.20 transfer this bound to cubes with arbitrary walls.
375. Some letters are used in more than one way.
376. The tuple $q$ of parameters is not a density.
377. The limit densities are $q_j$ and $\mathfrak q$ in Definition~G.0t; Part~F writes $Q(z)$ for a density.
378. The number $d$ is the side of a torus and not the depth fraction $d$ of Definition~J.a, which here occurs only in tests.
379. The number $J$ is a period, and $J(D)$ is a number of stages.
380. The letter $m$ is the subgradient of the pressure, and net counts are written $\mathsf m$.
381. The pure model is the layer without failures.
382. It is a hard-core boson model at half filling.
383. The estimates of this subsection need no smallness of the hopping.
384. The next two results are lower and upper bounds for the pressure at constant fields.
385. On small tori they come from the pure model, with an error of the order of the hopping.
386. On large tori they come from Part H on a smaller torus, the anchor.
387. Part F controls kernels with the prefix of their own side and with the pin parameter of the test.
388. The next lemma transfers these bounds to the kernels that occur on the torus.
389. These carry the prefix of an earlier or of the last stage, the actual pin rate, and a small field.
390. The proof has three inputs, one for each range of sides.
391. They are stated first.
392. The following three lemmas are the inputs of the proof.
393. They contain the torus versions of the clearing of Theorem B.10, of the trace identity of Part C, and of the comparison of prefixes of Theorem C.13.
394. The period may be arbitrarily long, so an error for each unit of time is not allowed.
395. The proof therefore compares with the free energy of slabs of the same torus and not with the pressure.

## partH.tex

396. The reason is that successful plaquettes have no spin, so a nonzero value of $S$ needs failures that wind around the time circle.
397. This Part studies the Gibbs state of the rotated Hamiltonian at inverse temperatures between the number of plaquettes and a power of it.
398. The positive measure of Parts C and G enters only through three statements: the bound for the crossed field (Theorem~H.1), the covariance bound (Theorem~H.13) and the bound for the spin imbalance (Theorem~H.14).
399. Everything else is operator theory on a finite-dimensional space.
400. The order matters.
401. The constants called $C_{\rm T1},C_{\rm T2},C_{\rm T3},K$ below are chosen before $F$.
402. They may depend on the plaquette and on $c,C_\beta$, but not on the exponents, on $D_f,\Lambda,r_0,\eps_0,R_0$, on $\eps$ or on $L$.
403. For complex hopping the two reflected terms need not be conjugate, and a term linear in $h$ could survive.
404. The formal proof does not treat that case and contains no counterexample.
405. These two lemmas replace a general statement on iterated brackets (Lemma H.4 of the numbering).
406. The formal development contains a proof of such a statement, but the final theorem does not use it, so it is not part of this text.
407. The thresholds do not depend on $\delta$; only $L_1$ does.
408. The idea is as follows.
409. A crossed current of order one in a state that is filtered to low order would lower the free energy of $Y-hJ_j$ too much.
410. This forces the small momenta to carry little weight.
411. But a state of low energy has a definite amount of weight in a small disk of momenta.
412. So this weight sits at zero momentum, and the order is not low.
413. The slope $\mu_L$ is not claimed to be unique, and nothing is said about its limit.
414. The numbers $\eps_3$ and $L_3$ are chosen before $\beta$ and $L$.
415. A companion statement, a lower bound for the operator $Y-2\min H_\mu-h_NJ_j$, belongs to the same numbering as Corollary H.22(a).
416. The final theorem does not use it, and it is not claimed here.

## partH2.tex

417. This part proves Theorem H.13, the bound of a Duhamel two-point function by density fluctuations.
418. The matrix quantities are second and fourth derivatives of a partition function.
419. The prefix expansion of Part C writes the same derivatives as expectations under a positive path law.
420. On that side they are a square of an imaginary quantity plus eleven correction terms, and each correction is either small or is bounded by a third derivative.
421. The third derivative is bounded again on the matrix side.
422. The estimates of Part C are proved with the help of a bridge between the torus and a tested region, and that bridge is available only on the retained histories.
423. This is why every pointwise statement below is made ``at every retained history'' and not at every history.
424. From here until the discretization only the path law, the responses of Lemma H2.o and the modulus of Lemma H.9 are used.
425. The total variation of the correction on a full cell is at most $M\delta$ for each link.
426. The clauses separate the two sides of the argument.
427. On one side stands a finite discrete derivative of the path expansion.
428. On the other side stands a list of terms to which the summation estimates of the next subsection apply.
429. Only upper bounds are needed, and an error may be absorbed in the number gamma, which is chosen after everything else.
430. It remains to bound the terms of the required form.
431. Every estimate is a Schwarz inequality with the weights of the book.
432. A centred row costs a distance, and a distance is absorbed in the weight of the support.

## partI.tex

433. Part H ends with two facts about one layer of electrons: a bound on the trace of two copies coupled by a weak crossed current, and a canonical energy within a constant over $N$ of the unrestricted minimum.
434. This part turns them into pair order.
435. The argument has three stages.
436. First, the two facts empty all nonzero modes of small momentum (I.5).
437. Second, filling the failed plaquettes gives a state of the pure XY model with small energy excess, and reflection positivity then forces mass into a small disk of momenta (I.6 to I.11).
438. The mass in the disk must therefore sit in the zero mode.
439. Third, the zero mode is read as pair order: at bounded displacements by a scalar inequality (I.12), and at large displacements by a compactness argument (I.15).
440. The support condition in this lemma asks for commutation with both the annihilation and the creation operators outside the set.
441. Commutation with the annihilation operators alone would not be enough for the bracket estimate in I.5.
442. This is where the length of the time axis is used.
443. At inverse temperature of order $N^3$ the entropy of the whole Fock space costs less than the field gains, so the trace inequality controls the lowest eigenvalue itself.
444. The idea is as follows.
445. Take two copies of a ground vector, and let one copy give a pair of momentum $p$ to the other.
446. This produces a state of total charge and momentum equal to those of the two copies.
447. The crossed current connects it to the original product with an amplitude proportional to $N\sin p_j$ times the squared occupation of the mode.
448. The energy of the transferred state is only of order $1/N$.
449. If the modes near zero but not at zero were occupied, a superposition of such states would lower the energy of the two copies in the field below what Lemma~I.4 allows.
450. The zero mode is not constrained, because $\sin0=0$.
451. Because the minimum is taken over a finite set of fields, the proof needs no continuity or coercivity of the energy in the field.
452. For an exact ground state this is the usual infrared bound.
453. A small energy excess per site is far from a small total excess, so the usual argument does not apply.
454. Instead all modes are measured weakly at once.
455. The outcomes are used as fields in Gaussian domination, and the measurement raises the energy only a little.
456. The polynomial $h$ was found outside Lean by linear programming.
457. This search is not trusted and does not enter the proof.
458. What enters is the list of coefficients, the tree, and the evaluation of the Boolean tests by the Lean kernel itself.
459. No compiled code is trusted for these evaluations.
460. Only part (a) is used for the final theorem.
461. There is no relation between $y_k$ and $L_k$, so half periods are included.
462. The proof looks at the neighbourhood of $y_k$ and at the neighbourhood of $0$ as two systems that do not interact directly.
463. It shows that moving the operator near $0$ by one step does not change the correlation.
464. The correlation then equals its average over a large block, and the average sees only the zero mode.
465. Step 4 uses only the sign of the quadratic form and the boundedness of the orbit.
466. It replaces the construction of a self-adjoint generator and its spectral measure.
467. The argument is not quantitative: it gives no rate at which the difference tends to zero.
468. The second part is an extra conclusion.
469. It is not contained in Theorem 0.1, and the final theorem does not state it.
470. In the next lemma $\eps_0$ is a new threshold for $\eps$, not the parameter $\eps_0$ of Definition~J.b, and $\Lambda$ is a size, not the edge charge.
471. In short: the constant $0.21$ is $d_*^2$ times the seed $0.0305$ of Lemma I.11, and the constant $0.09$ is $d_*^2$ times the pointwise value $0.0137$ of Lemma I.12, both rounded down after small losses.
472. The number $0.0137$ applies only to displacements shorter than $R$.
473. The number $R$, and with it $\eps_*$, comes from an argument by contradiction and is not explicit.

## partJ.tex

474. This Part joins the others.
475. It fixes the constants in one order, runs a single induction over the side of a space-time cube, and deduces Theorem~0.1.
476. The induction concerns infinitely many sizes at once, so the main point to check is that no constant is chosen before something on which it depends.
477. We therefore state the order in full.
478. Here $\eps_0$ measures how close the chemical potential is to its symmetric value, and $\eps$ is the coefficient of the link terms in the Hamiltonian of Part A.
479. The bound $\eps\le e^{-R_0}$ is far from optimal.
480. No attempt was made to improve it.
481. Two of these choices are not effective.
482. The function $K_t$ and the number $\eta$ come from an interior estimate for a variational problem, whose constants are obtained by compactness or iteration and are not evaluated.
483. The index $n$ of item 13 comes from an argument by contradiction.
484. So the proof shows that a positive threshold for the hopping exists.
485. It gives no value for it.
486. The assertions F, P and L are stated in Part F.
487. The induction itself uses only which assertion at which size is needed for which other one.
488. We therefore state it for abstract assertions, and then say what they are.
489. The induction is over real sides, not over integers, so there may be no smallest bad side.
490. Lemma~J.l replaces it by a bad side below which, up to a fixed factor, every side is good.
491. What is not claimed: a value or a lower bound for $\eps_*$; any statement at $\eps\ge\eps_*$; any statement for odd $L$ or for unequal numbers of up and down electrons; any statement about a single ground state when the lowest space has dimension larger than one, beyond the average; and any statement at positive temperature.
492. The proof of Proposition~J.r also gives the constant $0.21$ for the correlation at large distance.
493. That statement is not part of Theorem~0.1.
