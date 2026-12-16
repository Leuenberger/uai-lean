/-
# Learning, step 2: discount functions and the value function

Leike's value function (Def. 4.10) for an arbitrary summable discount function.

## Discounting

A **discount function** `γ : ℕ → ℝ` is nonnegative and summable (Leike,
Def. 4.3). The reward received at step `k` is weighted by `γ k`. The total
weight still ahead at time `t` is the normalizer

    Γ t = γ t + γ (t + 1) + γ (t + 2) + ...

Nothing more is assumed: `Γ t` may be zero, as with a finite horizon, and the
effective horizon may grow without bound, as with `γ k = 1 / (k + 1)²`. The
geometric discount `γ k = γᵏ` of the rest of this development is one instance.

## The value of a policy

Steps are counted from `0`, so after a history of length `t` the next reward
is the one received at step `t`. The value of policy `π` in environment `ν`
after history `h` of length `t` is the normalized expected discounted sum of
the rewards still to come:

    V(h) = (1 / Γ t) · ∑ⱼ γ (t + j) · E[reward at step t + j | h]

and `V(h) = 0` when `Γ t = 0`, as Leike specifies. Real division by zero
returns zero, so the formula below already does this.

When `ν` is a semimeasure, the expected reward at step `t + j` counts only the
probability of reaching that step; missing mass earns nothing. This is the
reading under which Leike's recursive identity (the Bellman equation, his
p. 57) holds, and `tail_mul_value` proves that identity.
-/

import UAI.Learning.HistoryDistribution
import UAI.Setup.Rewards
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Basic

namespace UAI

open scoped ENNReal BigOperators

/-- A **discount function** (Leike 2016, Def. 4.3): nonnegative weights with a
finite total. -/
structure DiscountFunction where
  /-- The weight of the reward received at step `k`. -/
  weight : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ weight k
  summable : Summable weight

namespace DiscountFunction

variable (γ : DiscountFunction)

/-- The discount normalizer `Γ t = ∑_{k ≥ t} γ k`: all the weight still ahead at
time `t`. -/
noncomputable def tail (t : ℕ) : ℝ := ∑' j, γ.weight (t + j)

theorem summable_shift (t : ℕ) : Summable fun j => γ.weight (t + j) := by
  simpa [add_comm] using (summable_nat_add_iff t).2 γ.summable

theorem tail_nonneg (t : ℕ) : 0 ≤ γ.tail t :=
  tsum_nonneg fun _ => γ.nonneg _

/-- `Γ t = γ t + Γ (t + 1)`. -/
theorem tail_eq (t : ℕ) : γ.tail t = γ.weight t + γ.tail (t + 1) := by
  rw [tail, (γ.summable_shift t).tsum_eq_zero_add, tail]
  simp only [add_zero]
  congr 1
  exact tsum_congr fun _ => by rw [add_assoc, add_comm 1]

/-- Geometric discounting `γ k = rᵏ` with `0 ≤ r < 1`. -/
noncomputable def geometric (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : DiscountFunction where
  weight k := r ^ k
  nonneg k := pow_nonneg h0 k
  summable := summable_geometric_of_lt_one h0 h1

end DiscountFunction

section Value

variable {A E : Type*} [Fintype A] [Fintype E] [HasReward E]

/-- The reward carried by the last percept of a history (zero for the empty
history). -/
def lastReward (x : History A E) : ℝ :=
  match x.getLast? with
  | some y => reward y.2
  | none => 0

omit [Fintype A] [Fintype E] in
theorem lastReward_nonneg (hb : RewardsInUnitInterval E) (x : History A E) :
    0 ≤ lastReward x := by
  unfold lastReward
  split
  · exact hb.nonneg _
  · exact le_rfl

omit [Fintype A] [Fintype E] in
theorem lastReward_le_one (hb : RewardsInUnitInterval E) (x : History A E) :
    lastReward x ≤ 1 := by
  unfold lastReward
  split
  · exact hb.le_one _
  · exact zero_le_one

omit [Fintype A] [Fintype E] in
@[simp] theorem lastReward_singleton (y : A × E) : lastReward [y] = reward y.2 := rfl

omit [Fintype A] [Fintype E] in
theorem lastReward_cons_of_ne_nil (y : A × E) {x : History A E} (hx : x ≠ []) :
    lastReward (y :: x) = lastReward x := by
  simp [lastReward, List.getLast?_cons, List.getLast?_eq_some_getLast hx]

/-- `E[reward at step |h| + j | h]`: the expected reward `j + 1` steps after
history `h`, under policy `π` in environment `ν`. -/
noncomputable def expectedReward (ν : Environment A E) (π : StochasticPolicy A E)
    (h : History A E) (j : ℕ) : ℝ :=
  pathSum (j + 1) fun x => contWeight ν π h x * lastReward x

theorem expectedReward_nonneg (hb : RewardsInUnitInterval E) (ν : Environment A E)
    (π : StochasticPolicy A E) (h : History A E) (j : ℕ) :
    0 ≤ expectedReward ν π h j :=
  pathSum_nonneg fun x => mul_nonneg (contWeight_nonneg ν π h x) (lastReward_nonneg hb x)

theorem expectedReward_le_one (hb : RewardsInUnitInterval E) (ν : Environment A E)
    (π : StochasticPolicy A E) (h : History A E) (j : ℕ) :
    expectedReward ν π h j ≤ 1 :=
  calc expectedReward ν π h j ≤ pathSum (j + 1) (contWeight ν π h) :=
        pathSum_mono fun x =>
          mul_le_of_le_one_right (contWeight_nonneg ν π h x) (lastReward_le_one hb x)
    _ ≤ 1 := pathSum_contWeight_le_one ν π _ h

/-- The expected reward one step ahead. -/
theorem expectedReward_zero (ν : Environment A E) (π : StochasticPolicy A E)
    (h : History A E) :
    expectedReward ν π h 0 = ∑ y, stepWeight ν π h y * reward y.2 := by
  simp [expectedReward, pathSum_succ]

/-- The expected reward `j + 2` steps ahead, by first averaging over the next
step. -/
theorem expectedReward_succ (ν : Environment A E) (π : StochasticPolicy A E)
    (h : History A E) (j : ℕ) :
    expectedReward ν π h (j + 1)
      = ∑ y, stepWeight ν π h y * expectedReward ν π (h ++ [y]) j := by
  rw [expectedReward, pathSum_succ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [expectedReward, ← pathSum_mul_left]
  unfold pathSum
  refine Finset.sum_congr rfl fun v _ => ?_
  have hne : List.ofFn v ≠ [] := by simp
  dsimp only
  rw [contWeight_cons, lastReward_cons_of_ne_nil y hne, mul_assoc]

/-- The discounted sum of expected rewards still to come, before
normalization. -/
noncomputable def discountedSum (γ : DiscountFunction) (ν : Environment A E)
    (π : StochasticPolicy A E) (h : History A E) : ℝ :=
  ∑' j, γ.weight (h.length + j) * expectedReward ν π h j

theorem summable_discountedSum (hb : RewardsInUnitInterval E) (γ : DiscountFunction)
    (ν : Environment A E) (π : StochasticPolicy A E) (h : History A E) :
    Summable fun j => γ.weight (h.length + j) * expectedReward ν π h j :=
  Summable.of_nonneg_of_le
    (fun j => mul_nonneg (γ.nonneg _) (expectedReward_nonneg hb ν π h j))
    (fun j => mul_le_of_le_one_right (γ.nonneg _) (expectedReward_le_one hb ν π h j))
    (γ.summable_shift h.length)

theorem discountedSum_nonneg (hb : RewardsInUnitInterval E) (γ : DiscountFunction)
    (ν : Environment A E) (π : StochasticPolicy A E) (h : History A E) :
    0 ≤ discountedSum γ ν π h :=
  tsum_nonneg fun j => mul_nonneg (γ.nonneg _) (expectedReward_nonneg hb ν π h j)

theorem discountedSum_le_tail (hb : RewardsInUnitInterval E) (γ : DiscountFunction)
    (ν : Environment A E) (π : StochasticPolicy A E) (h : History A E) :
    discountedSum γ ν π h ≤ γ.tail h.length :=
  Summable.tsum_le_tsum
    (fun j => mul_le_of_le_one_right (γ.nonneg _) (expectedReward_le_one hb ν π h j))
    (summable_discountedSum hb γ ν π h) (γ.summable_shift h.length)

/-- **The value of policy `π` in environment `ν` after history `h`** (Leike,
Def. 4.10, infinite horizon): the expected discounted sum of the rewards still
to come, normalized by the discount weight still ahead. Zero when no discount
weight is left. -/
noncomputable def value (γ : DiscountFunction) (ν : Environment A E)
    (π : StochasticPolicy A E) (h : History A E) : ℝ :=
  discountedSum γ ν π h / γ.tail h.length

theorem value_nonneg (hb : RewardsInUnitInterval E) (γ : DiscountFunction)
    (ν : Environment A E) (π : StochasticPolicy A E) (h : History A E) :
    0 ≤ value γ ν π h :=
  div_nonneg (discountedSum_nonneg hb γ ν π h) (γ.tail_nonneg _)

/-- Values lie between `0` and `1` (Leike, Remark 4.11). -/
theorem value_le_one (hb : RewardsInUnitInterval E) (γ : DiscountFunction)
    (ν : Environment A E) (π : StochasticPolicy A E) (h : History A E) :
    value γ ν π h ≤ 1 :=
  div_le_one_of_le₀ (discountedSum_le_tail hb γ ν π h) (γ.tail_nonneg _)

/-- Undoing the normalization. -/
theorem tail_mul_value (hb : RewardsInUnitInterval E) (γ : DiscountFunction)
    (ν : Environment A E) (π : StochasticPolicy A E) (h : History A E) :
    γ.tail h.length * value γ ν π h = discountedSum γ ν π h := by
  by_cases hΓ : γ.tail h.length = 0
  · rw [hΓ, zero_mul]
    exact le_antisymm (discountedSum_nonneg hb γ ν π h)
      (hΓ ▸ discountedSum_le_tail hb γ ν π h)
  · exact mul_div_cancel₀ _ hΓ

/-- **The Bellman equation** (Leike, p. 57). With `t` the length of `h`,

    Γ t · V(h) = ∑ over next steps y of  P(y | h) · (γ t · r(y) + Γ (t + 1) · V(h y)).

This is the recursive identity Leike's value function satisfies, which pins the
definition above to his. -/
theorem bellman (hb : RewardsInUnitInterval E) (γ : DiscountFunction)
    (ν : Environment A E) (π : StochasticPolicy A E) (h : History A E) :
    γ.tail h.length * value γ ν π h
      = ∑ y, stepWeight ν π h y
          * (γ.weight h.length * reward y.2
            + γ.tail (h.length + 1) * value γ ν π (h ++ [y])) := by
  have hlen : ∀ y : A × E, (h ++ [y]).length = h.length + 1 := by simp
  have hnext : ∀ y : A × E,
      γ.tail (h.length + 1) * value γ ν π (h ++ [y]) = discountedSum γ ν π (h ++ [y]) := by
    intro y
    rw [← tail_mul_value hb, hlen]
  simp only [hnext, tail_mul_value hb]
  rw [discountedSum, (summable_discountedSum hb γ ν π h).tsum_eq_zero_add]
  simp only [add_zero, expectedReward_zero, expectedReward_succ, Finset.mul_sum]
  have hs : ∀ y : A × E, Summable fun j =>
      γ.weight (h.length + (j + 1)) * (stepWeight ν π h y * expectedReward ν π (h ++ [y]) j) := by
    intro y
    have := (summable_discountedSum hb γ ν π (h ++ [y])).mul_left (stepWeight ν π h y)
    refine this.congr fun j => ?_
    rw [hlen, add_assoc, add_comm 1 j]
    ring
  rw [Summable.tsum_finsetSum (fun y _ => hs y), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [discountedSum, hlen, mul_add, ← tsum_mul_left]
  congr 1
  · ring
  · refine tsum_congr fun j => ?_
    rw [add_assoc, add_comm 1 j]
    ring

/-- **Values are as close as the expected rewards.** If, at every future step,
the expected rewards under `ρ` and `μ` differ by at most `B`, then so do the
values, whatever the discount function. -/
theorem abs_value_sub_value_le (hb : RewardsInUnitInterval E) (γ : DiscountFunction)
    (ρ μ : Environment A E) (π : StochasticPolicy A E) (h : History A E) {B : ℝ}
    (hB : ∀ j, |expectedReward ρ π h j - expectedReward μ π h j| ≤ B) :
    |value γ ρ π h - value γ μ π h| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hsρ := summable_discountedSum hb γ ρ π h
  have hsμ := summable_discountedSum hb γ μ π h
  have hsΓ : Summable fun j => γ.weight (h.length + j) * B :=
    (γ.summable_shift h.length).mul_right B
  have hdiff : discountedSum γ ρ π h - discountedSum γ μ π h
      = ∑' j, γ.weight (h.length + j)
          * (expectedReward ρ π h j - expectedReward μ π h j) := by
    rw [discountedSum, discountedSum, ← hsρ.tsum_sub hsμ]
    exact tsum_congr fun j => by ring
  have hsd : Summable fun j => γ.weight (h.length + j)
      * (expectedReward ρ π h j - expectedReward μ π h j) :=
    (hsρ.sub hsμ).congr fun j => by ring
  have hbound : |discountedSum γ ρ π h - discountedSum γ μ π h| ≤ B * γ.tail h.length := by
    rw [hdiff, DiscountFunction.tail, ← tsum_mul_left]
    refine abs_le.2 ⟨?_, ?_⟩
    · rw [← tsum_neg]
      refine Summable.tsum_le_tsum (fun j => ?_) (hsΓ.neg.congr fun j => by ring) hsd
      have := (abs_le.1 (hB j)).1
      have hγ := γ.nonneg (h.length + j)
      nlinarith
    · refine Summable.tsum_le_tsum (fun j => ?_) hsd (hsΓ.congr fun j => by ring)
      have := (abs_le.1 (hB j)).2
      have hγ := γ.nonneg (h.length + j)
      nlinarith
  rw [value, value, ← sub_div, abs_div, abs_of_nonneg (γ.tail_nonneg _)]
  exact div_le_of_le_mul₀ (γ.tail_nonneg _) hB0 hbound

end Value

end UAI
