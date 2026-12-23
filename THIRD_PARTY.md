# Third-Party Notices

This repository depends solely on `mathlib` (`leanprover-community/mathlib4`) pinned at
commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Apache-2.0) and its transitive Lake
packages (total 9 packages in `lake-manifest.json`).

The problem statements in `Challenge.lean` match `FormalConjectures/ErdosProblems/745.lean`
(Apache-2.0, Copyright 2026 The Formal Conjectures Authors), restated purely against Mathlib
`v4.36.0` (`SimpleGraph.binomialRandom`).

Mathematical proof techniques follow standard published sources (clean-room formalization):
- J. Komlós, M. Sulyok, E. Szemerédi (1980), *Second largest component in a random graph*,
  Studia Sci. Math. Hungar. 15, 391–395.
- A. Nachmias, Y. Peres (2010), *The critical random graph, with martingales*,
  Israel J. Math. 176, 29–41 (`arXiv:0706.3422`).
- D. Aldous (1997), *Brownian excursions, critical random graphs and the multiplicative
  coalescent*, Ann. Probab. 25, 812–854.
