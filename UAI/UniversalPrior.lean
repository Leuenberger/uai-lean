/-
# Step 4: The universal prior — acting without knowing the environment

Blend all candidate environments into one, weighted by plausibility -- and
update that plausibility by Bayes' rule as evidence comes in.

1. `Mixtures`          — the Bayes mixture of environments is an environment
2. `SimpleWeights`     — weights by list position (dependency-light)
3. `ComplexityWeights` — weights by Kolmogorov complexity (the real thing)
4. `LearningExample`   — sanity check: the mixture updates on evidence
-/

import UAI.UniversalPrior.Mixtures
import UAI.UniversalPrior.SimpleWeights
import UAI.UniversalPrior.ComplexityWeights
import UAI.UniversalPrior.LearningExample
