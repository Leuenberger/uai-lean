/-
# Step 4b: The simple universal environment (weights by list position)

## What this file does

Takes a list of candidate environments and blends them, weighting the `i`-th one
by `2^-(i+1)`. Those weights are positive and sum to exactly one, so
`Mixtures.lean` immediately gives a valid environment -- a Bayes mixture that
updates its weights on evidence -- that dominates every candidate on whole
histories.

## Where this sits relative to the "real" universal prior

This is the **simpler of the two** universal environments in this development.
Its weights depend only on an environment's *position in a list*, not on
anything about the environment itself. Reordering the list changes which
environments are favoured, which is philosophically unsatisfying: there is no
principled reason position 3 should be more plausible than position 40.

`ComplexityWeights.lean` fixes exactly that, weighting by Kolmogorov complexity
so that *simplicity* -- an intrinsic property -- determines plausibility. That is
the version the AIXI literature specifies, and it is the default used by
`Agent/`.

## Why this file is kept anyway

Two honest reasons.

1. **It is more general in one respect.** Under complexity weighting, an index
   with no program at all receives weight zero and is not dominated. Here every
   index receives strictly positive weight, with no exceptions.

2. **It has no external dependencies beyond a weight sequence**, so it remains
   usable by anyone who does not want to pull in an algorithmic-information
   library.

## Honest scope

The list of candidate environments is an **input**, not something constructed
here. Actually enumerating the lower-semicomputable environments is genuine
computability theory and is not attempted anywhere in this development. Every
result below is relative to whatever list is supplied: the blend is universal
*for the family it is given*.
-/

import KolmogorovMathlib.AlgorithmicProbability.UniversalMixture
import UAI.UniversalPrior.Mixtures

namespace UAI

open scoped ENNReal

variable {A E : Type*} [Fintype E]

/-- The blend that weights the `i`-th candidate environment by `2^-(i+1)`.

The weights come from the algorithmic-information library rather than being
redefined here. They are a bare sequence of numbers with no dependence on
bitstrings or machines, so no encoding of histories is needed at this layer.

Subnormalization is discharged by `tsum_dyadicWeight`, which gives equality with
one; we weaken it to `≤ 1`. -/
noncomputable def simpleMixture (env : ℕ → Environment A E) :
    WeightedMixture A E ℕ where
  weight := Kolmogorov.dyadicWeight
  env := env
  weight_le_one := Kolmogorov.tsum_dyadicWeight.le

/-- **The simple universal environment**, written `ξ` in the literature.

Universal for the supplied list of candidates, in the sense of
`simpleUniversalEnvironment_universal` below. -/
noncomputable def simpleUniversalEnvironment (env : ℕ → Environment A E) :
    Environment A E :=
  (simpleMixture env).combine

/-- The one-step prediction of the simple universal environment: the candidates'
predictions, averaged with their posterior weights after `h`. -/
theorem simpleUniversalEnvironment_probability
    (env : ℕ → Environment A E) (h : History A E) (a : A) (e : E) :
    (simpleUniversalEnvironment env).probability h a e
      = ∑' i, (simpleMixture env).posterior h i * (env i).probability h a e :=
  (simpleMixture env).combine_probability_eq_posterior h a e

/-- **Domination.** The simple universal environment gives every history at least
`2^-(i+1)` times the probability the `i`-th candidate gives it. -/
theorem weight_mul_historyProbability_le_simpleUniversal
    (env : ℕ → Environment A E) (i : ℕ) (h : History A E) :
    Kolmogorov.dyadicWeight i * (env i).historyProbability h
      ≤ (simpleUniversalEnvironment env).historyProbability h :=
  (simpleMixture env).weight_mul_historyProbability_le_combine i h

/-- **Universality.** For *every* candidate there is a strictly positive, finite
constant by which the blend dominates it on whole histories -- the same constant
for every history, however long.

Note the absence of any hypothesis: unlike the complexity-weighted version,
every index here qualifies. This is the one respect in which the simple version
is more general.

Why this matters: whatever the true world is among the candidates, the blend
never assigns what actually happens much less probability than the truth does,
by a factor fixed *in advance* and independent of how long the interaction
runs. -/
theorem simpleUniversalEnvironment_universal (env : ℕ → Environment A E)
    (i : ℕ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      ∀ h : History A E,
        c * (env i).historyProbability h
          ≤ (simpleUniversalEnvironment env).historyProbability h :=
  ⟨Kolmogorov.dyadicWeight i, Kolmogorov.dyadicWeight_pos i,
    Kolmogorov.dyadicWeight_ne_top i,
    weight_mul_historyProbability_le_simpleUniversal env i⟩

end UAI
