# Universal Artificial Intelligence in Lean 4

A machine-checked formalisation of AIXI - Hutter's theoretical model of a
maximally intelligent agent - built from first principles.

**Status: work in progress, first release.** Every theorem currently in the
repo is verified by the Lean kernel -- no `sorry`, no axioms, no `admit`, no
`native_decide` -- but "verified" only means the proofs are correct given the
definitions. It does not mean the definitions are the right ones, that nothing
is missing, or that the overall approach is the best one. This is a first pass,
not a finished artifact, and it should be read and used that way.

Author: Iizalaarab Elhaimeur, Department of Computer Science, Old Dominion
University.

Developed with substantial assistance from Claude (Anthropic) for Lean 4
implementation.

---

## What this is

A construction of AIXI in five steps, each building on the last:

| Step | Folder | Question answered |
|---|---|---|
| 1 | `Setup/` | What are agents, worlds, and the messages between them? |
| 2 | `Returns/` | Given a policy, how much reward should we expect? |
| 3 | `Optimality/` | How well is it *possible* to do, and how? |
| 4 | `UniversalPrior/` | How do you act without knowing which world you are in? |
| 5 | `Agent/` | AIXI = Step 3's answer applied to Step 4's environment |
| 6 | `Learning/` | Does the Bayes agent learn the value of what it does? |

## Main results

- **Bellman optimality (bounded horizon)** - `Optimality/FiniteHorizon.lean`.
  The greedy policy attains the best achievable return, and no policy exceeds
  it.
- **The Bellman fixed-point equation (unbounded horizon)** -
  `Optimality/InfiniteHorizon.lean`. This is the central theorem: it is what
  makes an infinite-horizon optimal policy definable at all.
- **The Bayes mixture of environments is an environment** -
  `UniversalPrior/Mixtures.lean`. It predicts with posterior weights, so a
  candidate that predicted the history badly loses weight, and it dominates
  every candidate on whole histories: `wᵢ · νᵢ(h) ≤ ξ(h)` for every `h`.
- **The complexity-weighted universal environment** -
  `UniversalPrior/ComplexityWeights.lean`, built on genuine prefix Kolmogorov
  complexity via the Kraft inequality.
- **AIXI, and that it is stationary** - `Agent/InfiniteHorizon.lean`.
- **On-policy value convergence for Bayes (Leike 2016, Corollary 4.20)** -
  `Learning/OnPolicyValueConvergence.lean`. If the true environment `μ` is a
  measure in the class with positive prior weight, then for every policy `π`,
  `V^π_ξ(h_t) − V^π_μ(h_t) → 0` almost surely along the history `π` generates in
  `μ`. Stated at Leike's generality: stochastic policies, any summable discount
  function, a class that may contain semimeasures. Includes instances for both
  universal environments and the AIXI form `V*_ξ − V^{π*}_μ → 0`.
- **Optimal policies exist, for every summable discount (Lattimore & Hutter
  2014, Thm. 10)** - `Learning/OptimalPolicy.lean`. In every environment,
  semimeasures included, the greedy policy attains the optimal value after
  every history. This makes the AIXI form of Corollary 4.20 unconditional for
  the greedy agent `optimalPolicy γ ξ`.

## Three things worth knowing

**Infinite horizon without Banach.** The textbook route to a fixed-point value
function needs a complete metric space and a contraction argument. We avoid it
entirely: the *best* return is monotone in the horizon (unlike a fixed policy's
return, which is not), so monotone-plus-bounded gives convergence directly. The
fixed point then follows from a limit interchange rather than a contraction.

**Minimal hypotheses, found by the linter.** The attainment half of Bellman
optimality needs *no* assumptions about rewards or the discount, and soundness
needs only `0 ≤ γ`. We discovered this because Lean's unused-variable linter
flagged hypotheses we had assumed were necessary.

**Merging without Blackwell–Dubins.** Leike derives Corollary 4.20 from the
Blackwell–Dubins merging-of-opinions theorem, which is not in Mathlib. Here the
value gap is bounded by the Hellinger affinity of the two predictions about the
whole future, by Cauchy–Schwarz on finite sums. Dominance then makes the
leftover discrepancy a nonnegative supermartingale with vanishing mean, and a
finite maximal inequality gives almost-sure convergence. The bound never
mentions the discount function, which is why every summable discount works,
including ones like `1/k²` with no bounded effective horizon.

---

## What this does NOT claim

This section matters more than the results list. Please read it before citing
this work.

**1. The environment family is an input, not a construction.**
`universalEnvironment` takes a family of candidate environments as a parameter.
Constructing an actual enumeration of the lower-semicomputable chronological
semimeasures is genuine computability theory and is not attempted here. So the
honest claim is "universal *for the family it is given*", not "universal for all
computable environments".

**2. Optimality here is with respect to the universal environment.** Since that
environment is what defines the agent, these results are close to true by
construction. They do **not** establish that AIXI performs well against the true
environment. The one result about the true environment, on-policy value
convergence, says AIXI's estimate of the value of *its own* behaviour becomes
accurate. It says nothing about actions AIXI never takes, and does not imply
AIXI acts optimally.

**2b. `Learning/` has its own AIXI.** The AIXI form of Corollary 4.20 is proved
for `optimalPolicy γ ξ`, the greedy optimal agent of `Learning/OptimalPolicy.lean`.
The `aixi` of `Agent/` (deterministic, horizon-indexed, geometric discount) is
not yet shown to coincide with it or to be optimal in the sense of `Learning/`.
That needs the theorem that following `aixi` forever earns `bestReturnForever`,
which is not proved.

**3. That stronger claim is known to fail.** Leike & Hutter, *Bad Universal
Priors and Notions of Optimality* (COLT 2015), show adversarial choices of
reference machine make AIXI misbehave drastically, and that no invariance
theorem is known for AIXI - unlike Kolmogorov complexity, which has one. In the
finite-lifetime case, for any policy there is a prior making it uniquely
optimal, which renders such guarantees vacuous.

**4. Nothing here is computable.** Everything is `noncomputable`, as expected
for AIXI-adjacent objects. This formalisation does not and cannot make AIXI
runnable.

**The honest summary:** this is *verified infrastructure*. Its value is less in
the theorems proved - several are near-definitional - than in what becomes
statable on top of it.

---

## Design decisions, and why

Each is documented at length in the file that realises it.

| Decision | Where | Why |
|---|---|---|
| Environments are **semimeasures**, not measures | `Setup/Environments.lean` | Programs may not halt, and halting is undecidable, so the computable *measures* are not enumerable while the semimeasures are |
| Chronology enforced **structurally** | `Setup/Environments.lean` | The type never supplies future actions, so the side condition cannot be violated |
| Policies are **non-stationary** | `Setup/Policies.lean` | Optimal finite-horizon policies genuinely depend on time remaining |
| Rewards **detachable** from percepts | `Setup/Rewards.lean` | Lets future work generalise to history-level objectives without a rewrite |
| Bounded rewards as a **hypothesis**, not a type | `Setup/Rewards.lean` | Keeps theorems that do not need it general - and lets the linter reveal which those are |
| Probabilities `ℝ≥0∞`, returns `ℝ` | `Returns/FiniteHorizon.lean` | `ℝ≥0∞` subtraction is truncated and would corrupt return comparisons; `ℝ` infinite sums need convergence conditions everywhere |
| Mixture weights **abstract** | `UniversalPrior/Mixtures.lean` | Decouples the blend theorem from any complexity API; swapping weights touches one thin file |
| Mixture defined on **whole histories**, conditioned by Bayes' rule | `UniversalPrior/Mixtures.lean` | Averaging one-step predictions with fixed prior weights also gives a valid environment, but it never updates on evidence, and its domination decays like `wᵗ` |
| `Learning/` has its own **stochastic, history-only** policies and general discount functions | `Learning/HistoryDistribution.lean`, `Learning/Value.lean` | Matches Leike's setting exactly; the rest of the development keeps its deterministic, horizon-indexed policies and geometric discount |
| Almost-sure results stated for **any** measure with the right cylinder probabilities | `Learning/Convergence.lean` | Separates the probability argument from the Ionescu-Tulcea construction in `Learning/TrajectoryMeasure.lean` |

## Dependencies

- Lean 4 with Mathlib
- `KolmogorovMathlib` (Alexey Milovanov's algorithmic information theory
  library), used for the dyadic weight sequence and the Kraft inequality for
  prefix complexity

## Getting started

Read in the order given by the table above; each file's header explains what it
does and why before any Lean appears. Start with `Setup/Rewards.lean`.

## Contributing

Issues and pull requests welcome, especially issues. If you spot an error, a
bad definition, a gap in the reasoning, or anywhere this README overstates what
is actually proved, please say so. I would much rather be corrected than have
something wrong sit here looking polished.

If any part of this project overlaps with work you or someone else in the
community is already doing, please reach out. I want this to add to the
community's work, not step on it.
