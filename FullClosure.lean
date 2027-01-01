import Simon
import BenchmarkSuite.DecidablePillars
import BenchmarkSuite.SeedTags
import BenchmarkSuite.CliffordCDP
import BenchmarkSuite.MatchgateCDP
import BenchmarkSuite.ExcitationCDP
import BenchmarkSuite.SymSubspaceCDP
import BenchmarkSuite.StabRankCDP
import BenchmarkSuite.CutwidthCDP
import BenchmarkSuite.HeisenbergCDP
import BenchmarkSuite.TreewidthCDP
import HTHBarrier
import CliffordTBridge
import SemanticPredicates
import FullSeparationMatrix
import NonTrivialWitnesses
import Forrelation
import Stage3CleanWitness
import Stage4RMEmitParseFull
import Stage4RMEmitPostProcUnified
import Stage4RMEmitSweep
import Stage4RMEmitSweepCore

/-!
# Full-closure umbrella (`FullClosure`)

This module imports every library root that is not already in the import
closure of `NonTrivialWitnesses`. Together those imports cover all 148
declared libraries:

* `NonTrivialWitnesses` (and, transitively, `UnifiedFrontier` and the
  141 libraries already in that closure);
* `Forrelation`;
* `Stage3CleanWitness`;
* `Stage4RMEmitParseFull`;
* `Stage4RMEmitPostProcUnified`;
* `Stage4RMEmitSweep`;
* `Stage4RMEmitSweepCore`.

`scripts/check_full_closure.py` checks that this import closure equals the
set of `[[lean_lib]]` roots declared in `lakefile.toml` (excluding this
umbrella itself). Dual-kernel CI replays `FullClosure` with
`leanchecker --fresh` and with unmodified `leanexport` + `nanoda_bin`.
-/
