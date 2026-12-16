/-
# Learning, step 3: how far apart two predictors are

Fix a policy `π` and two environments: the true one `μ` and the agent's model
`ρ`. After a history `h`, each predicts a distribution over the next `n` steps.
This file measures how much those two predictions overlap and shows that
overlap controls the gap between the values the two environments assign.

## The affinity

The **affinity** of two distributions `p` and `q` over the same finite set is

    ∑ₓ √(p x) · √(q x).

It is at most `1` (Cauchy–Schwarz), and it is `1` exactly when `p = q`. It is
the Bhattacharyya coefficient, and `1 − affinity` is the squared Hellinger
distance up to a factor. `affinity n h` below is the affinity of the two
predictions for the next `n` steps after `h`.

Predicting further ahead can only make the predictions overlap less, so
`affinity n h` decreases in `n` (`affinity_succ_le`). Its limit,
`limitAffinity h`, measures how well the two predictions after `h` agree about
the entire infinite future.

## Why this is enough for every discount function

`abs_value_sub_value_le_limitAffinity` bounds the value gap by
`2 · √(2 · (1 − limitAffinity h))`, a quantity that does not involve the
discount function at all. Leike reaches the same point through total variation
and the Blackwell–Dubins theorem (his Lemma 4.17 and Theorem 3.25). The
affinity route stays inside finite sums; `Learning/Convergence.lean` then shows
that the limit affinity tends to `1` along the true history.
-/

import UAI.Learning.Value
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace UAI

open scoped ENNReal BigOperators
open Filter Topology

variable {A E : Type*} [Fintype A] [Fintype E]

section Affinity

variable (μ ρ : Environment A E) (π : StochasticPolicy A E)

/-- The affinity of the one-step predictions of `μ` and `ρ` after `h`, at the
step `y`. -/
noncomputable def stepAffinity (h : History A E) (y : A × E) : ℝ :=
  √(stepWeight μ π h y) * √(stepWeight ρ π h y)

/-- **The affinity of the two `n`-step predictions after `h`.** -/
noncomputable def affinity (n : ℕ) (h : History A E) : ℝ :=
  pathSum n fun x => √(contWeight μ π h x) * √(contWeight ρ π h x)

theorem stepAffinity_nonneg (h : History A E) (y : A × E) :
    0 ≤ stepAffinity μ ρ π h y :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

@[simp] theorem affinity_zero (h : History A E) : affinity μ ρ π 0 h = 1 := by
  simp [affinity]

theorem affinity_succ (n : ℕ) (h : History A E) :
    affinity μ ρ π (n + 1) h
      = ∑ y, stepAffinity μ ρ π h y * affinity μ ρ π n (h ++ [y]) := by
  rw [affinity, pathSum_succ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [affinity, stepAffinity, ← pathSum_mul_left]
  unfold pathSum
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [contWeight_cons]
  rw [Real.sqrt_mul (stepWeight_nonneg _ _ _ _), Real.sqrt_mul (stepWeight_nonneg _ _ _ _)]
  ring

theorem affinity_nonneg (n : ℕ) (h : History A E) : 0 ≤ affinity μ ρ π n h :=
  pathSum_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The affinity is at most one, by Cauchy–Schwarz. -/
theorem affinity_le_one (n : ℕ) (h : History A E) : affinity μ ρ π n h ≤ 1 :=
  calc affinity μ ρ π n h
      ≤ √(pathSum n (contWeight μ π h)) * √(pathSum n (contWeight ρ π h)) :=
        pathSum_sqrt_mul_sqrt_le n (contWeight_nonneg μ π h) (contWeight_nonneg ρ π h)
    _ ≤ 1 * 1 := by
        gcongr
        · exact Real.sqrt_le_one.mpr (pathSum_contWeight_le_one μ π n h)
        · exact Real.sqrt_le_one.mpr (pathSum_contWeight_le_one ρ π n h)
    _ = 1 := one_mul 1

/-- The one-step affinities after `h` sum to at most one. -/
theorem sum_stepAffinity_le_one (h : History A E) :
    ∑ y, stepAffinity μ ρ π h y ≤ 1 := by
  simpa [affinity_succ] using affinity_le_one μ ρ π 1 h

/-- **Looking further ahead, the predictions overlap less.** -/
theorem affinity_succ_le (n : ℕ) (h : History A E) :
    affinity μ ρ π (n + 1) h ≤ affinity μ ρ π n h := by
  induction n generalizing h with
  | zero => simpa using affinity_le_one μ ρ π 1 h
  | succ n ih =>
    rw [affinity_succ, affinity_succ]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ih _) (stepAffinity_nonneg μ ρ π h y)

theorem affinity_antitone (h : History A E) : Antitone fun n => affinity μ ρ π n h :=
  antitone_nat_of_succ_le fun n => affinity_succ_le μ ρ π n h

/-- **The limit affinity**: how well the two predictions after `h` agree about
the whole infinite future. -/
noncomputable def limitAffinity (h : History A E) : ℝ :=
  ⨅ n, affinity μ ρ π n h

theorem bddBelow_affinity (h : History A E) :
    BddBelow (Set.range fun n => affinity μ ρ π n h) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact affinity_nonneg μ ρ π n h⟩

theorem tendsto_affinity (h : History A E) :
    Tendsto (fun n => affinity μ ρ π n h) atTop (𝓝 (limitAffinity μ ρ π h)) :=
  tendsto_atTop_ciInf (affinity_antitone μ ρ π h) (bddBelow_affinity μ ρ π h)

theorem limitAffinity_le (n : ℕ) (h : History A E) :
    limitAffinity μ ρ π h ≤ affinity μ ρ π n h :=
  ciInf_le (bddBelow_affinity μ ρ π h) n

theorem limitAffinity_nonneg (h : History A E) : 0 ≤ limitAffinity μ ρ π h :=
  le_ciInf fun n => affinity_nonneg μ ρ π n h

theorem limitAffinity_le_one (h : History A E) : limitAffinity μ ρ π h ≤ 1 := by
  simpa using limitAffinity_le μ ρ π 0 h

/-- The limit affinity after `h` is the average, over the next step, of the
limit affinities one step later. -/
theorem limitAffinity_eq_sum (h : History A E) :
    limitAffinity μ ρ π h
      = ∑ y, stepAffinity μ ρ π h y * limitAffinity μ ρ π (h ++ [y]) := by
  have h1 : Tendsto (fun n => affinity μ ρ π (n + 1) h) atTop (𝓝 (limitAffinity μ ρ π h)) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_affinity μ ρ π h)
  have h2 : Tendsto (fun n => affinity μ ρ π (n + 1) h) atTop
      (𝓝 (∑ y, stepAffinity μ ρ π h y * limitAffinity μ ρ π (h ++ [y]))) := by
    simp only [affinity_succ]
    exact tendsto_finsetSum _ fun y _ => (tendsto_affinity μ ρ π _).const_mul _
  exact tendsto_nhds_unique h1 h2

end Affinity

/-! ### From affinity to value -/

section Bound

variable {μ ρ : Environment A E} {π : StochasticPolicy A E}

/-- `|a − b| = |√a − √b| · (√a + √b)` for nonnegative `a`, `b`. -/
private theorem abs_sub_eq_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| = √((√a - √b) ^ 2) * √((√a + √b) ^ 2) := by
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)]
  have hfac : a - b = (√a - √b) * (√a + √b) := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √a + √b)]

/-- **Expectations under the two predictions differ by at most
`2 · √(2 · (1 − affinity))`**, for any quantity between `0` and `1` that depends
on the next `n` steps. -/
theorem abs_pathSum_sub_le (μ ρ : Environment A E) (π : StochasticPolicy A E) (n : ℕ)
    (h : History A E) {F : History A E → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) :
    |pathSum n (fun x => contWeight ρ π h x * F x)
        - pathSum n (fun x => contWeight μ π h x * F x)|
      ≤ 2 * √(2 * (1 - affinity μ ρ π n h)) := by
  set p := contWeight μ π h
  set q := contWeight ρ π h
  have hp : ∀ x, 0 ≤ p x := contWeight_nonneg μ π h
  have hq : ∀ x, 0 ≤ q x := contWeight_nonneg ρ π h
  have hsp : pathSum n p ≤ 1 := pathSum_contWeight_le_one μ π n h
  have hsq : pathSum n q ≤ 1 := pathSum_contWeight_le_one ρ π n h
  have hα := affinity_le_one μ ρ π n h
  have hαdef : affinity μ ρ π n h = pathSum n (fun x => √(p x) * √(q x)) := rfl
  -- The squared Hellinger sum and its companion.
  have hminus : pathSum n (fun x => (√(q x) - √(p x)) ^ 2)
      = pathSum n q + pathSum n p - 2 * affinity μ ρ π n h := by
    rw [hαdef, ← pathSum_mul_left, ← pathSum_add_fun, ← pathSum_sub_fun]
    unfold pathSum
    refine Finset.sum_congr rfl fun v _ => ?_
    nlinarith [Real.sq_sqrt (hp (List.ofFn v)), Real.sq_sqrt (hq (List.ofFn v))]
  have hplus : pathSum n (fun x => (√(q x) + √(p x)) ^ 2)
      = pathSum n q + pathSum n p + 2 * affinity μ ρ π n h := by
    rw [hαdef, ← pathSum_mul_left, ← pathSum_add_fun, ← pathSum_add_fun]
    unfold pathSum
    refine Finset.sum_congr rfl fun v _ => ?_
    nlinarith [Real.sq_sqrt (hp (List.ofFn v)), Real.sq_sqrt (hq (List.ofFn v))]
  calc |pathSum n (fun x => q x * F x) - pathSum n (fun x => p x * F x)|
      = |pathSum n (fun x => (q x - p x) * F x)| := by
        rw [← pathSum_sub_fun]; congr 1; unfold pathSum
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ pathSum n (fun x => |(q x - p x) * F x|) := abs_pathSum_le n _
    _ ≤ pathSum n (fun x => |q x - p x|) := pathSum_mono fun x => by
        rw [abs_mul, abs_of_nonneg (hF0 x)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hF1 x)
    _ = pathSum n (fun x => √((√(q x) - √(p x)) ^ 2) * √((√(q x) + √(p x)) ^ 2)) := by
        unfold pathSum
        exact Finset.sum_congr rfl fun v _ => abs_sub_eq_sqrt (hq _) (hp _)
    _ ≤ √(pathSum n (fun x => (√(q x) - √(p x)) ^ 2))
          * √(pathSum n (fun x => (√(q x) + √(p x)) ^ 2)) :=
        pathSum_sqrt_mul_sqrt_le n (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    _ ≤ √(2 * (1 - affinity μ ρ π n h)) * √(2 ^ 2) := by
        rw [hminus, hplus]
        gcongr
        · linarith
        · linarith
    _ = 2 * √(2 * (1 - affinity μ ρ π n h)) := by
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

variable [HasReward E]

/-- **Expected rewards differ by at most `2 · √(2 · (1 − limit affinity))`**, at
every future step. -/
theorem abs_expectedReward_sub_le (hb : RewardsInUnitInterval E)
    (μ ρ : Environment A E) (π : StochasticPolicy A E) (h : History A E) (j : ℕ) :
    |expectedReward ρ π h j - expectedReward μ π h j|
      ≤ 2 * √(2 * (1 - limitAffinity μ ρ π h)) := by
  refine (abs_pathSum_sub_le μ ρ π (j + 1) h (lastReward_nonneg hb)
    (lastReward_le_one hb)).trans ?_
  gcongr
  exact limitAffinity_le μ ρ π (j + 1) h

/-- **The value gap is controlled by the limit affinity**, whatever the
discount function:

    |V^π_ρ(h) − V^π_μ(h)| ≤ 2 · √(2 · (1 − limitAffinity h)). -/
theorem abs_value_sub_value_le_limitAffinity (hb : RewardsInUnitInterval E)
    (γ : DiscountFunction) (μ ρ : Environment A E) (π : StochasticPolicy A E)
    (h : History A E) :
    |value γ ρ π h - value γ μ π h| ≤ 2 * √(2 * (1 - limitAffinity μ ρ π h)) :=
  abs_value_sub_value_le hb γ ρ μ π h (abs_expectedReward_sub_le hb μ ρ π h)

end Bound

end UAI
