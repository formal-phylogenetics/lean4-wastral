module

public import Astral.Approach.NPHard

/-!
# MQSST is NP-hard (Mirarab et al. 2014, formalized in lean4-astral)

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL:
genome-scale coalescent-based species tree estimation*, Bioinformatics 30(17) (2014) i541–i548,
Section 2: "This optimization problem is NP-hard". lean4-astral proves the NP-hardness of the
decision version of MQSST over all bipartitions (`Astral.mqsst_npHard`), by Lafond and
Scornavacca's reduction (2019) from Cyclic Ordering, NP-complete by Galil and Megiddo (1977).
-/

@[expose] public section

open Cslib.Complexity

namespace External.Mirarab2014

/-- **MQSST is NP-hard** (`astral:np-hard`, lean4-astral's `Astral.mqsst_npHard`): the decision
version of ASTRAL's exact problem, with polynomial-time reductions on multi-tape Turing
machines. -/
theorem mqsst_npHard : NPHard Astral.encMQSST Astral.mqsst := Astral.mqsst_npHard

end External.Mirarab2014
