/-
# Learning, step 1: stochastic policies and the history distribution

The learning results in this folder follow Jan Leike's thesis *Nonparametric
General Reinforcement Learning* (2016), Chapter 4, at his level of generality:

* policies may be **stochastic**: after each history, a probability
  distribution over actions (`StochasticPolicy`);
* the true environment is a **measure** (`Environment.IsMeasure`), while the
  agent's model may be any semimeasure, such as a Bayes mixture over a class
  that contains semimeasures;
* discounting is by an arbitrary **summable discount function**
  (`Learning/Value.lean`).

This file sets up the history distribution `ν^π` (Leike, Def. 4.1): the
probability that policy `π` interacting with environment `ν` produces a given
history. Everything here is a finite product or a finite sum.

## Why real numbers here

The rest of the development keeps probabilities in `ℝ≥0∞`. The learning proofs
subtract probabilities and take square roots of them, so this file converts the
one-step probabilities to reals once (`stepWeight`) and works in `ℝ` from then
on. Each converted number lies in `[0, 1]`, so the conversion loses nothing.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ENNReal.BigOperators
import UAI.Setup.Environments

namespace UAI

open scoped ENNReal BigOperators

/-! ### Stochastic policies -/

/-- A **stochastic policy** (Leike 2016, §4.1): after each history, a
probability distribution over the next action. -/
structure StochasticPolicy (A E : Type*) [Fintype A] where
  /-- The probability of taking action `a` after history `h`. -/
  prob : History A E → A → ℝ≥0∞
  /-- After every history the action probabilities sum to one. -/
  sum_prob : ∀ h, ∑ a, prob h a = 1

namespace StochasticPolicy

variable {A E : Type*} [Fintype A]

theorem prob_le_one (π : StochasticPolicy A E) (h : History A E) (a : A) :
    π.prob h a ≤ 1 :=
  calc π.prob h a ≤ ∑ a', π.prob h a' :=
        Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a)
    _ = 1 := π.sum_prob h

theorem prob_ne_top (π : StochasticPolicy A E) (h : History A E) (a : A) :
    π.prob h a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (π.prob_le_one h a)

/-- A deterministic policy, viewed as a stochastic one that puts all its
probability on a single action. -/
noncomputable def ofDeterministic [DecidableEq A] (f : History A E → A) :
    StochasticPolicy A E where
  prob h a := if a = f h then 1 else 0
  sum_prob h := by simp

end StochasticPolicy

/-! ### Measures among environments -/

/-- An environment is a **measure** when no probability goes missing: after
every history and action, the percept probabilities sum to exactly one.

Leike's environments in Chapter 4 are measures in this sense (they map to
`ΔE`). The on-policy convergence theorem needs this of the *true* environment
only. -/
def Environment.IsMeasure {A E : Type*} [Fintype E] (ν : Environment A E) :
    Prop :=
  ∀ (h : History A E) (a : A), ∑ e, ν.probability h a e = 1

/-! ### Sums over continuations

`pathSum n F` adds up `F x` over every list `x` of length `n`. With `X = A × E`
these lists are the possible next `n` steps of an interaction. -/

section PathSum

variable {X : Type*} [Fintype X]

/-- The sum of `F` over all lists of length `n`. -/
def pathSum (n : ℕ) (F : List X → ℝ) : ℝ :=
  ∑ v : Fin n → X, F (List.ofFn v)

@[simp] theorem pathSum_zero (F : List X → ℝ) : pathSum 0 F = F [] := by
  simp [pathSum]

/-- Split off the first element. -/
theorem pathSum_succ (n : ℕ) (F : List X → ℝ) :
    pathSum (n + 1) F = ∑ y, pathSum n (fun x => F (y :: x)) := by
  unfold pathSum
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ]

/-- Split a path of length `m + n` into its first `m` and its last `n`
elements. -/
theorem pathSum_add (m n : ℕ) (F : List X → ℝ) :
    pathSum (m + n) F = pathSum m (fun u => pathSum n (fun v => F (u ++ v))) := by
  induction m generalizing F with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, pathSum_succ, pathSum_succ]
    simp only [ih, List.cons_append]

theorem pathSum_add_fun (n : ℕ) (F G : List X → ℝ) :
    pathSum n (fun x => F x + G x) = pathSum n F + pathSum n G :=
  Finset.sum_add_distrib

theorem pathSum_sub_fun (n : ℕ) (F G : List X → ℝ) :
    pathSum n (fun x => F x - G x) = pathSum n F - pathSum n G :=
  Finset.sum_sub_distrib _ _

theorem pathSum_mul_left (n : ℕ) (c : ℝ) (F : List X → ℝ) :
    pathSum n (fun x => c * F x) = c * pathSum n F :=
  (Finset.mul_sum _ _ _).symm

theorem pathSum_mono {n : ℕ} {F G : List X → ℝ} (hFG : ∀ x, F x ≤ G x) :
    pathSum n F ≤ pathSum n G :=
  Finset.sum_le_sum fun _ _ => hFG _

theorem pathSum_nonneg {n : ℕ} {F : List X → ℝ} (hF : ∀ x, 0 ≤ F x) :
    0 ≤ pathSum n F :=
  Finset.sum_nonneg fun _ _ => hF _

theorem abs_pathSum_le (n : ℕ) (F : List X → ℝ) :
    |pathSum n F| ≤ pathSum n (fun x => |F x|) :=
  Finset.abs_sum_le_sum_abs _ _

/-- **Cauchy–Schwarz** for path sums. -/
theorem pathSum_sqrt_mul_sqrt_le (n : ℕ) {F G : List X → ℝ}
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) :
    pathSum n (fun x => √(F x) * √(G x)) ≤ √(pathSum n F) * √(pathSum n G) :=
  Real.sum_sqrt_mul_sqrt_le _ (fun _ => hF _) (fun _ => hG _)

end PathSum

/-! ### One step of interaction -/

section Weights

variable {A E : Type*} [Fintype A] [Fintype E]

/-- The probability that, after history `h`, policy `π` takes action `y.1` and
environment `ν` replies with percept `y.2`. -/
noncomputable def stepWeight (ν : Environment A E) (π : StochasticPolicy A E)
    (h : History A E) (y : A × E) : ℝ :=
  (π.prob h y.1).toReal * (ν.probability h y.1 y.2).toReal

theorem stepWeight_nonneg (ν : Environment A E) (π : StochasticPolicy A E)
    (h : History A E) (y : A × E) : 0 ≤ stepWeight ν π h y :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Summing a step weight over percepts leaves the action probability times the
environment's total, at most one. -/
private theorem sum_stepWeight_eq (ν : Environment A E) (π : StochasticPolicy A E)
    (h : History A E) :
    ∑ y, stepWeight ν π h y
      = ∑ a, (π.prob h a).toReal * (∑ e, ν.probability h a e).toReal := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_sum (fun e _ => ν.probability_ne_top h a e), Finset.mul_sum]
  rfl

omit [Fintype E] in
/-- A policy's action probabilities, as reals, sum to one. -/
theorem sum_policy_toReal (π : StochasticPolicy A E) (h : History A E) :
    ∑ a, (π.prob h a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => π.prob_ne_top h a), π.sum_prob h,
    ENNReal.toReal_one]

theorem sum_stepWeight_le_one (ν : Environment A E) (π : StochasticPolicy A E)
    (h : History A E) : ∑ y, stepWeight ν π h y ≤ 1 := by
  rw [sum_stepWeight_eq]
  calc ∑ a, (π.prob h a).toReal * (∑ e, ν.probability h a e).toReal
      ≤ ∑ a, (π.prob h a).toReal * 1 := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact ν.totalProbabilityAtMostOne h a)
    _ = 1 := by simp [sum_policy_toReal]

theorem sum_stepWeight_eq_one {ν : Environment A E} (hν : ν.IsMeasure)
    (π : StochasticPolicy A E) (h : History A E) : ∑ y, stepWeight ν π h y = 1 := by
  simp [sum_stepWeight_eq, hν h, sum_policy_toReal]

/-! ### Many steps of interaction -/

/-- The probability that, after history `p`, the interaction continues with
exactly the steps recorded in `x`: the product of the step weights along `x`. -/
noncomputable def contWeight (ν : Environment A E) (π : StochasticPolicy A E) :
    History A E → History A E → ℝ
  | _, [] => 1
  | p, y :: x => stepWeight ν π p y * contWeight ν π (p ++ [y]) x

@[simp] theorem contWeight_nil (ν : Environment A E) (π : StochasticPolicy A E)
    (p : History A E) : contWeight ν π p [] = 1 := rfl

@[simp] theorem contWeight_cons (ν : Environment A E) (π : StochasticPolicy A E)
    (p : History A E) (y : A × E) (x : History A E) :
    contWeight ν π p (y :: x) = stepWeight ν π p y * contWeight ν π (p ++ [y]) x :=
  rfl

theorem contWeight_nonneg (ν : Environment A E) (π : StochasticPolicy A E) :
    ∀ (p x : History A E), 0 ≤ contWeight ν π p x
  | _, [] => zero_le_one
  | p, y :: x => mul_nonneg (stepWeight_nonneg ν π p y) (contWeight_nonneg ν π _ x)

/-- **Chain rule**: continuing by `u` and then by `v` multiplies the two
continuation weights. -/
theorem contWeight_append (ν : Environment A E) (π : StochasticPolicy A E) :
    ∀ (p u v : History A E),
      contWeight ν π p (u ++ v) = contWeight ν π p u * contWeight ν π (p ++ u) v
  | p, [], v => by simp
  | p, y :: u, v => by
      simp only [List.cons_append, contWeight_cons, contWeight_append ν π (p ++ [y]) u v,
        List.append_assoc, List.cons_append, List.nil_append, mul_assoc]

/-- The continuations of any fixed length carry total weight at most one. -/
theorem pathSum_contWeight_le_one (ν : Environment A E) (π : StochasticPolicy A E)
    (n : ℕ) (p : History A E) : pathSum n (contWeight ν π p) ≤ 1 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pathSum_succ]
    simp only [contWeight_cons, pathSum_mul_left]
    calc ∑ y, stepWeight ν π p y * pathSum n (contWeight ν π (p ++ [y]))
        ≤ ∑ y, stepWeight ν π p y * 1 :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (ih _) (stepWeight_nonneg ν π p y)
      _ ≤ 1 := by simpa using sum_stepWeight_le_one ν π p

/-- In a measure, the continuations of any fixed length carry total weight
exactly one. -/
theorem pathSum_contWeight_eq_one {ν : Environment A E} (hν : ν.IsMeasure)
    (π : StochasticPolicy A E) (n : ℕ) (p : History A E) :
    pathSum n (contWeight ν π p) = 1 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pathSum_succ]
    simp only [contWeight_cons, pathSum_mul_left, ih, mul_one]
    exact sum_stepWeight_eq_one hν π p

/-- **The history distribution** `ν^π(h)` (Leike, Def. 4.1): the probability
that policy `π` interacting with environment `ν` produces history `h`. -/
noncomputable def historyWeight (ν : Environment A E) (π : StochasticPolicy A E)
    (h : History A E) : ℝ :=
  contWeight ν π [] h

theorem historyWeight_nonneg (ν : Environment A E) (π : StochasticPolicy A E)
    (h : History A E) : 0 ≤ historyWeight ν π h :=
  contWeight_nonneg ν π [] h

theorem historyWeight_append (ν : Environment A E) (π : StochasticPolicy A E)
    (h x : History A E) :
    historyWeight ν π (h ++ x) = historyWeight ν π h * contWeight ν π h x := by
  simp [historyWeight, contWeight_append]

/-! ### Separating the agent from the world

`ν^π(h)` is the product of the agent's action probabilities and the world's
percept probabilities. Only the second factor depends on `ν`; this is what lets
the dominance of a Bayes mixture, stated for environments alone, pass to the
history distributions. -/

/-- The product of the policy's action probabilities along `x`, after `p`. -/
noncomputable def policyWeight (π : StochasticPolicy A E) :
    History A E → History A E → ℝ
  | _, [] => 1
  | p, y :: x => (π.prob p y.1).toReal * policyWeight π (p ++ [y]) x

omit [Fintype E] in
theorem policyWeight_nonneg (π : StochasticPolicy A E) :
    ∀ (p x : History A E), 0 ≤ policyWeight π p x
  | _, [] => zero_le_one
  | _, _ :: x => mul_nonneg ENNReal.toReal_nonneg (policyWeight_nonneg π _ x)

theorem contWeight_eq_policyWeight_mul (ν : Environment A E)
    (π : StochasticPolicy A E) :
    ∀ (p x : History A E),
      contWeight ν π p x = policyWeight π p x * (ν.continuationProbability p x).toReal
  | p, [] => by simp [policyWeight, Environment.continuationProbability]
  | p, (a, e) :: x => by
      rw [contWeight_cons, contWeight_eq_policyWeight_mul ν π (p ++ [(a, e)]) x]
      simp only [policyWeight, Environment.continuationProbability, stepWeight,
        ENNReal.toReal_mul, History.extend]
      ring

/-- **Dominance passes to history distributions.** If `ρ` assigns every history
at least `c` times the probability that `μ` does, then the same holds for the
history distributions under any policy. -/
theorem historyWeight_dominated {μ ρ : Environment A E} {c : ℝ≥0∞}
    (hdom : ∀ h, c * μ.historyProbability h ≤ ρ.historyProbability h)
    (π : StochasticPolicy A E) (h : History A E) :
    c.toReal * historyWeight μ π h ≤ historyWeight ρ π h := by
  simp only [historyWeight, contWeight_eq_policyWeight_mul]
  have hle : (c * μ.historyProbability h).toReal ≤ (ρ.historyProbability h).toReal :=
    ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (ρ.historyProbability_le_one h)) (hdom h)
  rw [ENNReal.toReal_mul] at hle
  calc c.toReal * (policyWeight π [] h * (μ.continuationProbability [] h).toReal)
      = policyWeight π [] h * (c.toReal * (μ.historyProbability h).toReal) := by
        simp only [Environment.historyProbability]; ring
    _ ≤ policyWeight π [] h * (ρ.historyProbability h).toReal :=
        mul_le_mul_of_nonneg_left hle (policyWeight_nonneg π [] h)
    _ = policyWeight π [] h * (ρ.continuationProbability [] h).toReal := rfl

end Weights

end UAI
