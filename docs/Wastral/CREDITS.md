# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization, in the collection of
  lean4-phylogenetics, and asked that every decision be made without consulting him and that
  everything be formalized.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`), in Claude Code (VS Code extension, 2.1.335
  at the start and 2.1.337 at the end), in one session, with sub-agents, almost all of the same
  model; one cleanup agent ran on Claude Sonnet 5.5 (`claude-sonnet-5-5`), and some sub-agents of
  the sub-agents made calls to Claude Haiku 5.5 (`claude-haiku-5-5`). There was no draft: the
  formalization started from the scaffold of lean4-phylogenetics' `scripts/new_paper.py`.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1, with the conventions of the collection (lean4-phylogenetics, `docs/CONVENTIONS.md`).
- Review: no person has reviewed the proofs. Sub-agents (Claude Opus 5.5), each other than the
  writer, reviewed the statements against the paper before the proofs, compared the formal proofs
  with the paper's arguments, checked the report's findings against the published text and the
  supplement's pages, and checked its account of the literature against the sources.
- The Berry–Esseen theorem is adapted from the Lean library ProbabilityApproximation by Asher Yan
  with ChatGPT 5.6 (Apache-2.0), as [`Wastral/External/BerryEsseen/README.md`](../../Wastral/External/BerryEsseen/README.md) details.

## First formalization (2026-12-05 to 2026-12-06)

How it was made:

- Phase 0 and the inventory (main session): the published paper, its Methods from the PMC XML and
  the 48-page supplement, read from the published text (there is no TeX source); the collection's
  libraries searched for what the paper needs. The inventory found the errors of Propositions 2 and
  3 early, by Monte Carlo checks of the naive model's moments and an analysis of the proof of
  Proposition 3. The coordination file of the ASTRAL family recorded which session formalizes
  which cited result: this repository took Kingman's coalescent with times and the Berry–Esseen
  theorem, and lean4-astral supplied Degnan's four-taxon probabilities and the NP-hardness.
- Statements: three agents stated the three parts of the paper (weighting by support; weighting by
  length; the algorithms), each reviewed by the main session against the paper; an independent
  agent then reviewed every statement against the paper before the proofs. The Challenge was
  written by the main session.
- Proofs: eighteen proof agents, each in a git worktree of its own, proved the parts in
  parallel (the support model and Figure 1; consistency and branch support; the coalescent with
  times; the moments of the supplement; Propositions 2-3; Theorem 2 with Berry–Esseen; Table S1 and
  Proposition 5; the dynamic program and Theorem 3; Theorem 4 and Corollary 1; the running times
  and the DAC algorithm; Theorem 6; the Solution and its bridge; Remarks 1-2 for length weights;
  the localPP claim; the routes of Lemma 1 and of the remarks for support weights; the five-taxon
  counterexample to the necessity claim of Theorem 1's proof; the multispecies coalescent with
  coalescence times on `n` taxa and the remarks on `n` taxa; and its marginalization to quartets).
  An agent ported the Berry–Esseen theorem. The main session merged their branches, removed the
  lemmas that two agents had proved twice, and settled the clashes of names.
- Verification (main session): the axiom audit over the library and the libraries it requires, the
  route check against the routes of the paper's proofs, the cleanup of unused hypotheses and long
  lines, and Comparator, which first rejected the Solution because tactic proofs inside the shared
  definitions left auxiliary lemmas private to each module.
- Audit: the main session wrote the report; an agent surveyed the literature; three independent
  agents compared the formal proofs with the paper's arguments, checked the findings against the
  paper's text and page images, and checked the literature. The findings check showed that the
  paper defines its length models on any number of taxa, which led to the formalization of Remarks
  1-2 on `n` taxa, and found the claims E1 and E17. An agent explored follow-up research, with a
  checker of its own.

Figures, from the first event of the session (2026-12-05 22:51 CST) to the commit that completes
[`REPORT.md`](REPORT.md) (2026-12-06 04:32 CST), computed from the session transcripts by the skill's
`scripts/session_stats.py`:

- elapsed time: 5.68 h;
- sub-agents: 36, of which the main session launched 30 and the others were launched by
  sub-agents; at most 11 ran at once; their total working time was 20.4 h;
- sub-agents: 3,768 tool calls; 6.80 M output tokens, 14.76 M input tokens, 1,092 M cache reads;
- main session: 645 tool calls; 0.79 M output tokens, 1.64 M input tokens, 325 M cache reads;
- model calls: Claude Opus 5.5, 622 by the main session and 3,558 by the sub-agents; Claude
  Sonnet 5.5, 12 by sub-agents; Claude Haiku 5.5, 8 by sub-agents.

The figures leave out the work of other sessions on the libraries this repository requires.
