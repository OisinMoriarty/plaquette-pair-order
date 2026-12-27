# How the result was obtained

**The proof was found and formalised by AI agents.** The systems were OpenAI's Codex (mainly the model gpt-6.3-astra) and Anthropic's Claude (mainly Claude Opus 5.6 in Claude Code), used in many separate sessions during December 2026. A Codex agent produced the first candidate proof of the theorem for this model. Codex and Claude agents then reviewed it against each other, found errors, repaired them, and wrote the formal proof. One theorem of an intermediate version was found to be false as stated and was replaced. All proofs in Lean, and the text of this paper, were written by these systems.

**What the author did.** The author started and directed the project; chose the problem, and chose to keep the hopping fixed while the size grows; supplied several of the literature leads; set the rules for stopping and for measuring progress; required adversarial reviews, a search for counterexamples and an audit of the hypotheses; required that a second, separate reviewer accept a text before it was frozen; asked for the formal proof and set its standard; and provided the computers. The author did not find the proof, did not write the Lean code, and does not claim to have checked the argument line by line.

**What Lean verifies** is that the displayed formal statement is a theorem. **What Lean cannot verify** is that this statement means what we intend. That judgement rests on people reading the definitions.

**Responsibility.** AI systems cannot take responsibility for a paper. The author takes responsibility for releasing it, on the basis of the checks described in `docs/AXIOMS.txt` and the paper.
