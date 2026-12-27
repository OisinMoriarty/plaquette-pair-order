# How the text was compared with the Lean code
Lean checks the code, not the English text. This file says how far the text was compared with the code. All comparisons were made by AI agents; no human expert has done one.

**Done**
1. Every Lean name printed in the paper or the supplement was checked by a script to exist and to be used by the final theorem. (Exceptions: the audit declarations, a few remarks that are marked as such, and `FH.A.margins`, which records two numerical inequalities.)
2. Every part of the supplement was read a second time against the code by an agent that had not written it. Many proof outlines and some statements were corrected.
3. Fresh agents then compared the main paper sentence by sentence, and all 338 numbered items of the supplement (148 in Parts A to E, 190 in Parts F to J), with the code. In the main paper and the documents they found three errors, none about the theorem, and six incomplete or misleading passages. In the supplement they found one false statement (in Proposition J.e, a missing restriction) and eight statements or definitions with a missing or understated condition, or with a constant that the cited declaration does not give. All were corrected. Another fresh agent then compared the corrections with the code. It confirmed 41 of 44 and found three small defects in the others and some related passages; these last changes have not been compared again.
4. The same agents checked twenty printed proofs step by step. One had a minor slip, none a serious one. They chose the proofs by hand, and the longest arguments are hardly represented, so this is not an error rate for the supplement.

**Not done**
- Most printed proofs were compared with the main steps of the Lean proof, not with every auxiliary lemma. For the longest chains the readers used the statements of the helper lemmas.
- A few constructions were read by their statements only: the shell construction behind D.d, the seam-cutting identity behind I.6, and the transport between two descriptions of the electron space in I.d.
- Errors in the text may remain. They do not affect the theorem that Lean has checked. Where text and code differ, the code is what is proved.
