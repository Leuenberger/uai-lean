/-
# Step 4d: A sanity check -- the mixture learns

The smallest example that tells a Bayes mixture apart from a blend that does not
learn.

Two candidate worlds: one always replies `false`, one always replies `true`,
each with prior weight ½. Before any evidence, the blend predicts `false` with
probability ½. After a single `false`, the "always true" world is refuted, its
posterior weight drops to zero, and the blend predicts `false` with certainty --
and keeps doing so however long the run goes on.

A blend that averaged one-step predictions with the *prior* weights would say ½
at every step, forever. This file exists so that the difference is checked by
the kernel rather than asserted in prose.

Like `Environment.deterministic`, this is a sanity check, not a mathematically
interesting object.
-/

import UAI.UniversalPrior.Mixtures

namespace UAI.LearningExample

open scoped ENNReal

/-- The world that always replies `false`. -/
def alwaysFalse : Environment Unit Bool :=
  Environment.deterministic fun _ _ => false

/-- The world that always replies `true`. -/
def alwaysTrue : Environment Unit Bool :=
  Environment.deterministic fun _ _ => true

/-- The two worlds, with prior weight ½ each. -/
noncomputable def twoWorlds : WeightedMixture Unit Bool Bool where
  weight _ := 1 / 2
  env b := if b then alwaysTrue else alwaysFalse
  weight_le_one := by
    rw [tsum_fintype]
    simp

/-- The history in which `n` `false`s have been observed. -/
def falses (n : ℕ) : History Unit Bool := List.replicate n ((), false)

theorem falses_succ (n : ℕ) : falses (n + 1) = (falses n).extend () false := by
  simp [falses, History.extend, List.replicate_succ']

/-- The "always false" world predicted every observation perfectly. -/
theorem alwaysFalse_falses : ∀ n, alwaysFalse.historyProbability (falses n) = 1
  | 0 => rfl
  | n + 1 => by
      rw [falses_succ, Environment.historyProbability_extend, alwaysFalse_falses n]
      simp [alwaysFalse, Environment.deterministic]

/-- The "always true" world called the first observation impossible. -/
theorem alwaysTrue_falses (n : ℕ) :
    alwaysTrue.historyProbability (falses (n + 1)) = 0 := by
  rw [falses_succ, Environment.historyProbability_extend]
  simp [alwaysTrue, Environment.deterministic]

theorem twoWorlds_historyProbability_falses (n : ℕ) :
    twoWorlds.historyProbability (falses (n + 1)) = 1 / 2 := by
  simp [WeightedMixture.historyProbability, tsum_fintype, twoWorlds,
    alwaysFalse_falses, alwaysTrue_falses]

/-- **Before any evidence**, the blend predicts what the prior says: ½. -/
theorem prediction_before_evidence :
    twoWorlds.combine.probability [] () false = 1 / 2 := by
  rw [WeightedMixture.combine_probability]
  have h0 : twoWorlds.historyProbability [] = 1 := by
    rw [WeightedMixture.historyProbability, tsum_fintype, Fintype.sum_bool]
    simp only [twoWorlds, Environment.historyProbability_nil, mul_one]
    exact ENNReal.add_halves 1
  have h1 := twoWorlds_historyProbability_falses 0
  rw [falses_succ] at h1
  simp only [falses] at h1
  rw [h0]
  simpa using h1

/-- **After any evidence**, the refuted world carries no posterior weight. -/
theorem posterior_alwaysTrue_falses (n : ℕ) :
    twoWorlds.posterior (falses (n + 1)) true = 0 :=
  WeightedMixture.posterior_eq_zero_of_historyProbability_eq_zero twoWorlds
    (by simpa [twoWorlds] using alwaysTrue_falses n)

/-- **After any evidence**, the blend predicts `false` with certainty. A blend
with fixed prior weights would still say ½ here. -/
theorem prediction_after_evidence (n : ℕ) :
    twoWorlds.combine.probability (falses (n + 1)) () false = 1 := by
  rw [WeightedMixture.combine_probability, ← falses_succ,
    twoWorlds_historyProbability_falses, twoWorlds_historyProbability_falses]
  exact ENNReal.div_self (by norm_num) (by norm_num)

end UAI.LearningExample
