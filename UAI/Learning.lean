/-
# Step 6: Learning — the agent learns the value of its own behaviour

Jan Leike's on-policy value convergence (*Nonparametric General Reinforcement
Learning*, 2016, Corollary 4.20), at his level of generality: stochastic
policies, any summable discount function, a class that may contain
semimeasures, and a true environment that is a measure.

1. `HistoryDistribution`     — stochastic policies and the history distribution `μ^π`
2. `Value`                   — discount functions, the value function, the Bellman equation
3. `Merging`                 — the value gap is controlled by the predictions' affinity
4. `Convergence`             — dominance forces the predictions to merge, almost surely
5. `TrajectoryMeasure`       — the law of the infinite interaction exists
6. `OptimalPolicy`           — optimal policies exist, for every summable discount
7. `OnPolicyValueConvergence` — Corollary 4.20 for Bayes mixtures and for AIXI
-/

import UAI.Learning.HistoryDistribution
import UAI.Learning.Value
import UAI.Learning.Merging
import UAI.Learning.Convergence
import UAI.Learning.TrajectoryMeasure
import UAI.Learning.OptimalPolicy
import UAI.Learning.OnPolicyValueConvergence
