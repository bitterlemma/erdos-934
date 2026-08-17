/-
Erdős problem #934 — h₃(4) = 71: root aggregator.  Imports every module of
the formalisation.  Start at `H34/Statement.lean` for the headline theorems
and what they assume, and `H34/Complete.lean` for the encoder-completeness
bridge that reduces the external obligation to the unsatisfiability of 123
explicit CNFs.  The lower bound h₃(4) ≥ 71 is Kumar–Mohar–Pragada's, not ours.
-/
import H34.Defs
import H34.Edist
import H34.Reduction
import H34.Cnf
import H34.CnfAux
import H34.Vars
import H34.Encode
import H34.Complete
import H34.Odd
import H34.Canonical
import H34.ProfilesThree
import H34.Small
import H34.NoNineteen
import H34.Statement
import H34.Targets
