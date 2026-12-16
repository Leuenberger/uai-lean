/-
# Step 4a: Blending many environments into one, by Bayes' rule

## The problem this solves

An agent does not know which environment it is in. The AIXI answer: do not pick
one -- keep all of them in play, weighted by how plausible they are, and act
against the blend.

The essential word is *keep*. Plausibility must **change as evidence comes in**:
a world that predicted the history so far well should gain weight, and a world
that called what actually happened impossible should lose all of it. That is
what makes the agent learn.

## The blend, in two lines

Following Hutter, the blend is defined on **whole histories** first:

    ξ(h)  =  ∑ᵢ wᵢ · νᵢ(h)

where `νᵢ(h)` is the chain-rule probability `Environment.historyProbability`.
The one-step prediction the agent acts on is then the conditional

    ξ(e | h, a)  =  ξ(h·ae) / ξ(h)

Unfolding the division shows what this means (`combine_probability_eq_posterior`):

    ξ(e | h, a)  =  ∑ᵢ posteriorᵢ(h) · νᵢ(e | h, a),
    posteriorᵢ(h)  =  wᵢ · νᵢ(h) / ξ(h)

-- an average of the candidates' predictions, weighted by their **posterior**
weights. That is Bayes' rule.

## Why not average the one-step predictions with the prior weights?

That is the tempting definition, `∑ᵢ wᵢ · νᵢ(e | h, a)`, and it also produces a
valid environment. But its weights never move. Take one world that always emits
`0` and one that always emits `1`, weight ½ each: after a thousand `0`s it still
predicts `0` with probability ½. It does not learn, so an agent acting against it
is not AIXI. It does dominate each candidate one step at a time, but over `t`
steps that guarantee decays to `wᵢᵗ`, which says nothing.

## Domination, at the level that matters

`weight_mul_historyProbability_le_combine`: for every candidate `i` and every
history `h`,

    wᵢ · νᵢ(h)  ≤  ξ(h)

with the **same constant `wᵢ` however long `h` is**. The blend never assigns a
whole history much less probability than the true world would, so it can be
misled only a bounded amount in total. This is the property the convergence
theory of universal prediction is built on.

## Why the weights are abstract here

The famous choice of weights is `2^(-K(ν))`, where `K` is Kolmogorov complexity:
simpler environments get more weight. That is Occam's razor, made mathematical.

But **nothing about proving the blend is a valid environment depends on the
weights being complexity-derived.** All that is needed is that the weights are
non-negative and sum to at most one. So this file proves the theorems for
*arbitrary* weights, and the specific choices live in the two files beside it.
Swapping one weighting scheme for another touches only a thin instantiation
file, never this one.

## Why weights sum to *at most* one, not exactly one

The Kraft inequality -- the theorem that guarantees complexity weights are
summable at all -- gives `∑ 2^(-K(ν)) ≤ 1`, not equality. Requiring equality
here would rule out the intended instantiation. Nothing is lost: the conditional
`ξ(h·ae) / ξ(h)` renormalises automatically.

## Why `ℝ≥0∞` makes this easy

Over the extended non-negative reals, *every* family is summable, so the blend
can be taken over an arbitrary index type with no summability hypothesis
anywhere. Division is also total: `0 / 0 = 0`. So at a history the blend
considers impossible the conditional is simply zero -- a legitimate semimeasure
-- and no case split or side condition is ever needed.
-/

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import UAI.Setup.Environments

namespace UAI

open scoped ENNReal BigOperators

variable {A E : Type*} [Fintype E]

/-- A family of environments together with a prior weight on each.

`ι` is any index type -- naturals, bitstrings, anything. The weights must be
non-negative (automatic in `ℝ≥0∞`) and sum to at most one. -/
structure WeightedMixture (A E : Type*) [Fintype E] (ι : Type*) where
  /-- How much prior weight each environment receives. -/
  weight : ι → ℝ≥0∞
  /-- The environments being blended. -/
  env : ι → Environment A E
  /-- Total prior weight is at most one.

  Equality is deliberately not required: the Kraft inequality, which licenses
  complexity weights, gives only `≤ 1`. -/
  weight_le_one : ∑' i, weight i ≤ 1

namespace WeightedMixture

variable {ι : Type*}

/-! ### The blend on whole histories -/

/-- **The blend's probability of a whole history**: `ξ(h) = ∑ᵢ wᵢ · νᵢ(h)`.

This is the object Hutter calls `ξ`. Everything else in this file is derived
from it. -/
noncomputable def historyProbability (M : WeightedMixture A E ι)
    (h : History A E) : ℝ≥0∞ :=
  ∑' i, M.weight i * (M.env i).historyProbability h

/-- The blend never gives a history more than probability one. -/
theorem historyProbability_le_one (M : WeightedMixture A E ι)
    (h : History A E) :
    M.historyProbability h ≤ 1 :=
  calc ∑' i, M.weight i * (M.env i).historyProbability h
      ≤ ∑' i, M.weight i :=
        ENNReal.tsum_le_tsum fun i =>
          mul_le_of_le_one_right zero_le ((M.env i).historyProbability_le_one h)
    _ ≤ 1 := M.weight_le_one

theorem historyProbability_ne_top (M : WeightedMixture A E ι)
    (h : History A E) :
    M.historyProbability h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (M.historyProbability_le_one h)

/-- **The blend is a semimeasure on histories**: for a fixed action, the
one-exchange extensions of a history together carry at most the history's own
mass.

Proof idea: swap the finite sum over percepts with the infinite sum over
environments, then apply each ingredient's own semimeasure property
(`Environment.sum_historyProbability_extend_le`). -/
theorem sum_historyProbability_extend_le (M : WeightedMixture A E ι)
    (h : History A E) (a : A) :
    ∑ e : E, M.historyProbability (h.extend a e) ≤ M.historyProbability h :=
  calc ∑ e : E, ∑' i, M.weight i * (M.env i).historyProbability (h.extend a e)
      = ∑' (e : E), ∑' i, M.weight i * (M.env i).historyProbability (h.extend a e) :=
        (tsum_fintype _).symm
    _ = ∑' i, ∑' (e : E), M.weight i * (M.env i).historyProbability (h.extend a e) :=
        ENNReal.tsum_comm
    _ = ∑' i, ∑ e : E, M.weight i * (M.env i).historyProbability (h.extend a e) :=
        tsum_congr fun i => tsum_fintype _
    _ = ∑' i, M.weight i * ∑ e : E, (M.env i).historyProbability (h.extend a e) :=
        tsum_congr fun i => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑' i, M.weight i * (M.env i).historyProbability h := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        gcongr
        exact (M.env i).sum_historyProbability_extend_le h a

/-- A single extension carries at most the history's mass. -/
theorem historyProbability_extend_le (M : WeightedMixture A E ι)
    (h : History A E) (a : A) (e : E) :
    M.historyProbability (h.extend a e) ≤ M.historyProbability h :=
  le_trans
    (Finset.single_le_sum (f := fun e => M.historyProbability (h.extend a e))
      (fun _ _ => zero_le) (Finset.mem_univ e))
    (M.sum_historyProbability_extend_le h a)

/-! ### The blend as an environment -/

/-- **The blend, as an environment in its own right**: the one-step prediction is
the conditional `ξ(e | h, a) = ξ(h·ae) / ξ(h)`.

The semimeasure condition is inherited from `sum_historyProbability_extend_le`:
the extensions carry at most `ξ(h)`, so dividing by `ξ(h)` gives at most one.
When `ξ(h) = 0` every extension is `0` too, and `0 / 0 = 0` in `ℝ≥0∞`. -/
noncomputable def combine (M : WeightedMixture A E ι) : Environment A E where
  probability h a e := M.historyProbability (h.extend a e) / M.historyProbability h
  totalProbabilityAtMostOne := by
    intro h a
    calc ∑ e : E, M.historyProbability (h.extend a e) / M.historyProbability h
        = (∑ e : E, M.historyProbability (h.extend a e)) / M.historyProbability h := by
          simp only [ENNReal.div_eq_inv_mul, Finset.mul_sum]
      _ ≤ 1 :=
          ENNReal.div_le_of_le_mul
            (by rw [one_mul]; exact M.sum_historyProbability_extend_le h a)

theorem combine_probability (M : WeightedMixture A E ι) (h : History A E)
    (a : A) (e : E) :
    M.combine.probability h a e
      = M.historyProbability (h.extend a e) / M.historyProbability h := rfl

/-! ### Learning: posterior weights -/

/-- **The posterior weight of candidate `i` after history `h`**:
`wᵢ · νᵢ(h) / ξ(h)`, its prior weight rescaled by how well it predicted `h`.
Bayes' rule. -/
noncomputable def posterior (M : WeightedMixture A E ι) (h : History A E)
    (i : ι) : ℝ≥0∞ :=
  M.weight i * (M.env i).historyProbability h / M.historyProbability h

/-- **The blend predicts with posterior weights.** Its one-step prediction is
the average of the candidates' predictions, each weighted by its posterior
after the history so far.

This is the theorem that says the agent *learns*: the weights it uses are not
fixed in advance but depend on `h`. -/
theorem combine_probability_eq_posterior (M : WeightedMixture A E ι)
    (h : History A E) (a : A) (e : E) :
    M.combine.probability h a e
      = ∑' i, M.posterior h i * (M.env i).probability h a e := by
  simp only [combine_probability, posterior, WeightedMixture.historyProbability,
    Environment.historyProbability_extend, ENNReal.div_eq_inv_mul]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  ring

/-- Posterior weights, like prior weights, total at most one. -/
theorem tsum_posterior_le_one (M : WeightedMixture A E ι) (h : History A E) :
    ∑' i, M.posterior h i ≤ 1 := by
  simp only [posterior, ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
  change (M.historyProbability h)⁻¹ * M.historyProbability h ≤ 1
  rw [← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_self_le_one

/-- **A refuted world loses all its weight.** Once a candidate has assigned
probability zero to what actually happened, its posterior weight is zero and
it never influences a prediction again. -/
theorem posterior_eq_zero_of_historyProbability_eq_zero
    (M : WeightedMixture A E ι) {h : History A E} {i : ι}
    (hi : (M.env i).historyProbability h = 0) :
    M.posterior h i = 0 := by
  simp [posterior, hi]

/-! ### The blend as an environment, on whole histories -/

/-- **Chain rule for the blend.** Multiplying the blend's one-step predictions
along a history recovers `ξ(h)`, normalised by the total prior mass `ξ([])`.

The proof is a telescoping product: each step multiplies in
`ξ(h·ae) / ξ(h)`, and consecutive numerators and denominators cancel. -/
theorem historyProbability_combine_mul (M : WeightedMixture A E ι)
    (h : History A E) :
    M.combine.historyProbability h * M.historyProbability []
      = M.historyProbability h := by
  induction h using History.induction_extend with
  | nil => simp
  | step h a e ih =>
      rw [Environment.historyProbability_extend, combine_probability,
        mul_right_comm, ih]
      exact ENNReal.mul_div_cancel'
        (fun h0 => by simpa [h0] using M.historyProbability_extend_le h a e)
        (fun ht => absurd ht (M.historyProbability_ne_top h))

/-- **Domination, on whole histories.** The blend gives every history at least
`wᵢ` times the probability candidate `i` gives it -- with the same `wᵢ` however
long the history is.

This is what makes the blend *useful* rather than merely well-defined: if the
true world is among the candidates with positive weight, the blend can never
fall behind it by more than a factor fixed in advance. -/
theorem weight_mul_historyProbability_le_combine (M : WeightedMixture A E ι)
    (i : ι) (h : History A E) :
    M.weight i * (M.env i).historyProbability h
      ≤ M.combine.historyProbability h :=
  calc M.weight i * (M.env i).historyProbability h
      ≤ M.historyProbability h := ENNReal.le_tsum i
    _ = M.combine.historyProbability h * M.historyProbability [] :=
        (M.historyProbability_combine_mul h).symm
    _ ≤ M.combine.historyProbability h :=
        mul_le_of_le_one_right zero_le (M.historyProbability_le_one [])

end WeightedMixture

end UAI
