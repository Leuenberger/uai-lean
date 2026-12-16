/-
# Learning, step 7: on-policy value convergence for Bayes (Leike, Corollary 4.20)

> For any environment μ ∈ M and any policy π,
> V^π_ξ(æ<t) − V^π_μ(æ<t) → 0 as t → ∞, μ^π-almost surely.
>
> — Jan Leike, *Nonparametric General Reinforcement Learning* (2016), Cor. 4.20

`bayes_onPolicyValueConvergence` is this statement, at Leike's level of
generality:

* any countable class `M` (here: any family with prior weights summing to at
  most one, and the class may contain semimeasures);
* any true environment `μ` in the class with positive prior weight that is a
  measure, as Leike's environments are;
* any policy, stochastic or not;
* any discount function: nonnegative and summable, nothing more;
* rewards in `[0, 1]`, finitely many actions and percepts (Leike's Assumption
  4.6b and c). Assumption 4.6a, computability of the discount, is not needed.

"Almost surely" refers to the law of the infinite interaction between `π` and
`μ`, constructed in `Learning/TrajectoryMeasure.lean`.

## What it says and what it does not

The agent learns to predict the value of **its own** policy along the history
it actually generates. This is on-policy learning. It does not say the agent
learns the value of actions it never takes, and it does not say the agent comes
to act optimally; Leike stresses both points right after his Theorem 4.19.

For AIXI, the policy that is optimal for the mixture `ξ`, it says that the
value AIXI expects converges to the value it actually achieves:
`V*_ξ(æ<t) − V^{π*_ξ}_μ(æ<t) → 0`. `aixi_onPolicyValueConvergence` states this
for any `ξ`-optimal policy; `optimalPolicy_onPolicyValueConvergence` and
`universalAgent_onPolicyValueConvergence` state it for the concrete greedy agent
of `Learning/OptimalPolicy.lean`, which is optimal for every summable discount.
So the AIXI form holds unconditionally.

## How it is proved

Not by Leike's route, which goes through absolute continuity and the
Blackwell–Dubins merging-of-opinions theorem. Instead:

* `Learning/Merging.lean`: the value gap is at most
  `2 · √(2 · (1 − affinity))`, where the affinity measures how much the two
  predictions about the entire future overlap (Cauchy–Schwarz on finite sums,
  one reward at a time, so the discount function plays no role);
* `Learning/Convergence.lean`: dominance makes the remaining discrepancy a
  nonnegative supermartingale with vanishing mean, and a finite maximal
  inequality turns that into almost-sure convergence.

The only fact about the Bayes mixture that the proof uses is dominance:
`w(μ) · μ(h) ≤ ξ(h)` for every history, which `UniversalPrior/Mixtures.lean`
proves for the Bayes mixture. A fixed-weight per-step blend would not satisfy it.
-/

import UAI.Learning.TrajectoryMeasure
import UAI.Learning.OptimalPolicy
import UAI.UniversalPrior.ComplexityWeights
import UAI.UniversalPrior.SimpleWeights

namespace UAI

open scoped ENNReal BigOperators
open Filter Topology MeasureTheory

variable {A E : Type*} [Fintype A] [Fintype E] [HasReward E]
  [MeasurableSpace A] [MeasurableSpace E] [MeasurableSingletonClass A] [MeasurableSingletonClass E]

/-- **On-policy value convergence for any dominant model** (Leike, Thm. 4.19a,
with dominance supplying the merging). -/
theorem onPolicyValueConvergence_of_dominates (hb : RewardsInUnitInterval E)
    (γ : DiscountFunction) {μ ρ : Environment A E} (hμ : μ.IsMeasure)
    (π : StochasticPolicy A E) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hdom : ∀ h, c * μ.historyProbability h ≤ ρ.historyProbability h) :
    ∀ᵐ ω ∂trajectoryMeasure μ hμ π, Tendsto
      (fun t => value γ ρ π (pathPrefix ω t) - value γ μ π (pathPrefix ω t)) atTop (𝓝 0) :=
  ae_tendsto_value_sub hb γ (isTrajectoryMeasure_trajectoryMeasure μ hμ π) hμ hc hdom

/-- **Corollary 4.20 (On-Policy Value Convergence for Bayes).** Let `ξ` be the
Bayes mixture of a class `M`, and let the true environment be a member `μ` of the
class with positive prior weight that is a measure. Then for every policy `π`
and every discount function, the value `ξ` assigns to `π` converges to the true
value along the true history, almost surely. -/
theorem bayes_onPolicyValueConvergence (hb : RewardsInUnitInterval E)
    (γ : DiscountFunction) {ι : Type*} (M : WeightedMixture A E ι) {i : ι}
    (hw : M.weight i ≠ 0) (hμ : (M.env i).IsMeasure) (π : StochasticPolicy A E) :
    ∀ᵐ ω ∂trajectoryMeasure (M.env i) hμ π, Tendsto
      (fun t => value γ M.combine π (pathPrefix ω t)
        - value γ (M.env i) π (pathPrefix ω t)) atTop (𝓝 0) :=
  onPolicyValueConvergence_of_dominates hb γ hμ π hw
    (M.weight_mul_historyProbability_le_combine i)

/-- Corollary 4.20 holds for **any** measure on infinite interactions that gives
each finite history its probability under `μ^π`, not just for the one
constructed here. -/
theorem bayes_onPolicyValueConvergence' (hb : RewardsInUnitInterval E)
    (γ : DiscountFunction) {ι : Type*} (M : WeightedMixture A E ι) {i : ι}
    (hw : M.weight i ≠ 0) (hμ : (M.env i).IsMeasure) (π : StochasticPolicy A E)
    {P : Measure (ℕ → A × E)} (hP : IsTrajectoryMeasure P (M.env i) π) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t => value γ M.combine π (pathPrefix ω t)
        - value γ (M.env i) π (pathPrefix ω t)) atTop (𝓝 0) :=
  ae_tendsto_value_sub hb γ hP hμ hw (M.weight_mul_historyProbability_le_combine i)

/-- **Corollary 4.20 for the universal environment** with complexity weights:
the true environment can be any measure in the enumeration whose index has
finite complexity. -/
theorem universal_onPolicyValueConvergence (hb : RewardsInUnitInterval E)
    (γ : DiscountFunction) (U : Kolmogorov.Map) (hU : Kolmogorov.IsPrefixDecompressor U)
    (z : Kolmogorov.BitString) (env : Kolmogorov.BitString → Environment A E)
    {x : Kolmogorov.BitString} (hx : Kolmogorov.KP U x z ≠ ⊤) (hμ : (env x).IsMeasure)
    (π : StochasticPolicy A E) :
    ∀ᵐ ω ∂trajectoryMeasure (env x) hμ π, Tendsto
      (fun t => value γ (universalEnvironment U hU z env) π (pathPrefix ω t)
        - value γ (env x) π (pathPrefix ω t)) atTop (𝓝 0) := by
  obtain ⟨c, hc, -, hdom⟩ := universalEnvironment_universal U hU z env x hx
  exact onPolicyValueConvergence_of_dominates hb γ hμ π hc.ne' hdom

/-- **Corollary 4.20 for the simple universal environment** with weights by
list position: the true environment can be any measure in the list. -/
theorem simpleUniversal_onPolicyValueConvergence (hb : RewardsInUnitInterval E)
    (γ : DiscountFunction) (env : ℕ → Environment A E) {i : ℕ} (hμ : (env i).IsMeasure)
    (π : StochasticPolicy A E) :
    ∀ᵐ ω ∂trajectoryMeasure (env i) hμ π, Tendsto
      (fun t => value γ (simpleUniversalEnvironment env) π (pathPrefix ω t)
        - value γ (env i) π (pathPrefix ω t)) atTop (𝓝 0) := by
  obtain ⟨c, hc, -, hdom⟩ := simpleUniversalEnvironment_universal env i
  exact onPolicyValueConvergence_of_dominates hb γ hμ π hc.ne' hdom

/-! ### The AIXI form -/

/-- **AIXI learns the value of its own behaviour.** If `π` is optimal for the
Bayes mixture `ξ`, then along the true history, the optimal value AIXI
expects converges to the value it actually achieves in the true environment:
`V*_ξ(æ<t) − V^π_μ(æ<t) → 0` almost surely (Leike, p. 61; he uses this form in
the proof of his Theorem 5.22). This is not convergence to optimal behaviour in
`μ`. -/
theorem aixi_onPolicyValueConvergence (hb : RewardsInUnitInterval E)
    (γ : DiscountFunction) {ι : Type*} (M : WeightedMixture A E ι) {i : ι}
    (hw : M.weight i ≠ 0) (hμ : (M.env i).IsMeasure) {π : StochasticPolicy A E}
    (hopt : IsOptimalPolicy γ M.combine π) :
    ∀ᵐ ω ∂trajectoryMeasure (M.env i) hμ π, Tendsto
      (fun t => optimalValue γ M.combine (pathPrefix ω t)
        - value γ (M.env i) π (pathPrefix ω t)) atTop (𝓝 0) := by
  filter_upwards [bayes_onPolicyValueConvergence hb γ M hw hμ π] with ω hω
  exact hω.congr fun t => by rw [hopt]

/-- **The Bayes-optimal agent learns the value of its own behaviour**, with no
assumption left over: the greedy policy for the Bayes mixture `ξ` is optimal
(`isOptimalPolicy_optimalPolicy`), so along the true history the optimal value
it expects converges to the value it actually achieves, almost surely. -/
theorem optimalPolicy_onPolicyValueConvergence [Nonempty A] (hb : RewardsInUnitInterval E)
    (γ : DiscountFunction) {ι : Type*} (M : WeightedMixture A E ι) {i : ι}
    (hw : M.weight i ≠ 0) (hμ : (M.env i).IsMeasure) :
    ∀ᵐ ω ∂trajectoryMeasure (M.env i) hμ (optimalPolicy γ M.combine), Tendsto
      (fun t => optimalValue γ M.combine (pathPrefix ω t)
        - value γ (M.env i) (optimalPolicy γ M.combine) (pathPrefix ω t)) atTop (𝓝 0) :=
  aixi_onPolicyValueConvergence hb γ M hw hμ (isOptimalPolicy_optimalPolicy hb)

/-- **AIXI learns the value of its own behaviour.** Here AIXI is the greedy
optimal policy for the complexity-weighted universal environment, with any
summable discount function. The true environment can be any measure in the
enumeration whose index has finite complexity. -/
theorem universalAgent_onPolicyValueConvergence [Nonempty A] (hb : RewardsInUnitInterval E)
    (γ : DiscountFunction) (U : Kolmogorov.Map) (hU : Kolmogorov.IsPrefixDecompressor U)
    (z : Kolmogorov.BitString) (env : Kolmogorov.BitString → Environment A E)
    {x : Kolmogorov.BitString} (hx : Kolmogorov.KP U x z ≠ ⊤) (hμ : (env x).IsMeasure) :
    ∀ᵐ ω ∂trajectoryMeasure (env x) hμ (optimalPolicy γ (universalEnvironment U hU z env)),
      Tendsto (fun t => optimalValue γ (universalEnvironment U hU z env) (pathPrefix ω t)
        - value γ (env x) (optimalPolicy γ (universalEnvironment U hU z env))
            (pathPrefix ω t)) atTop (𝓝 0) := by
  set ξ := universalEnvironment U hU z env
  filter_upwards [universal_onPolicyValueConvergence hb γ U hU z env hx hμ
    (optimalPolicy γ ξ)] with ω hω
  exact hω.congr fun t => by rw [isOptimalPolicy_optimalPolicy hb]

end UAI
