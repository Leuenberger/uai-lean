/-
# Learning, step 6: optimal policies exist

Leike's AIXI is "a policy that is optimal for the Bayes mixture `ξ`" (his
Def. 4.12): one whose value after every history equals the optimal value
`V*_ξ = sup_π V^π_ξ`. He notes, citing Lattimore and Hutter (2014, Thm. 10),
that such a policy exists for every summable discount function when there are
finitely many actions and percepts. This file proves that, for every
environment, semimeasures included, with a deterministic optimal policy
(`isOptimalPolicy_optimalPolicy`).

## The argument

Work with the unnormalized value `S^π(h)` (`discountedSum`) and its supremum
over policies, `S*(h)` (`optimalSum`). Let `Q*(h, a)` be the value of taking
action `a` and then continuing optimally (`qValue`).

1. **Bellman optimality**: `S*(h) = max_a Q*(h, a)`. One direction is the
   Bellman equation of every policy. For the other, splice together nearly
   optimal policies, one for each possible next step (`StochasticPolicy.patch`).
   This works because the value of a policy after `h` depends only on what it
   does after `h` (`discountedSum_congr`).
2. **Greedy is optimal**: take a maximizing action after every history. Its
   shortfall `S* − S^{π*}` after `h` satisfies the same one-step recursion with
   no reward, so it is at most `Γ(t + m)` for every `m`. That tail goes to zero
   because the discount function is summable.

No contraction argument and no fixed-point theorem: the effective horizon may be
unbounded, and the argument never uses it.
-/

import UAI.Learning.Value

namespace UAI

open scoped ENNReal BigOperators
open Filter Topology

variable {A E : Type*} [Fintype A] [Fintype E] [HasReward E]

/-! ### Optimal values and optimal policies -/

/-- The optimal value `V*_ν(h) = sup_π V^π_ν(h)` (Leike, Def. 4.10). -/
noncomputable def optimalValue (γ : DiscountFunction) (ν : Environment A E)
    (h : History A E) : ℝ :=
  ⨆ π : StochasticPolicy A E, value γ ν π h

/-- A policy is **optimal** in environment `ν` when it attains the optimal value
after every history (Leike, Def. 4.12). AIXI is an optimal policy for the
universal mixture. -/
def IsOptimalPolicy (γ : DiscountFunction) (ν : Environment A E)
    (π : StochasticPolicy A E) : Prop :=
  ∀ h, value γ ν π h = optimalValue γ ν h

/-! ### Building policies piece by piece -/

namespace StochasticPolicy

omit [Fintype E] [HasReward E] in
/-- After each history `h`, follow the policy `F h`. -/
def piecewise (F : History A E → StochasticPolicy A E) : StochasticPolicy A E where
  prob h := (F h).prob h
  sum_prob h := (F h).sum_prob h

instance [Nonempty A] : Nonempty (StochasticPolicy A E) := by
  classical exact ⟨ofDeterministic fun _ => Classical.arbitrary A⟩

open Classical in
/-- **Splicing policies.** Take action `a` after `h`; once the next step `y` has
happened, follow `next y`. -/
noncomputable def patch (h : History A E) (a : A) (next : A × E → StochasticPolicy A E) :
    StochasticPolicy A E :=
  piecewise fun h' =>
    if h' = h then ofDeterministic fun _ => a
    else match (h'.drop h.length).head? with
      | some y => next y
      | none => ofDeterministic fun _ => a

omit [Fintype E] [HasReward E] in
open Classical in
theorem patch_prob_self (h : History A E) (a : A) (next : A × E → StochasticPolicy A E)
    (b : A) : (patch h a next).prob h b = if b = a then 1 else 0 := by
  simp [patch, piecewise, ofDeterministic]

omit [Fintype E] [HasReward E] in
theorem patch_prob_extend (h : History A E) (a : A) (next : A × E → StochasticPolicy A E)
    (y : A × E) (x : History A E) :
    (patch h a next).prob ((h ++ [y]) ++ x) = (next y).prob ((h ++ [y]) ++ x) := by
  simp [patch, piecewise]

end StochasticPolicy

/-! ### The Bellman equation, unnormalized -/

omit [Fintype A] [HasReward E] in
theorem sum_probability_toReal_le_one (ν : Environment A E) (h : History A E) (a : A) :
    ∑ e, (ν.probability h a e).toReal ≤ 1 := by
  rw [← ENNReal.toReal_sum (fun e _ => ν.probability_ne_top h a e)]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact ν.totalProbabilityAtMostOne h a)

/-- **Bellman equation** for the unnormalized value: average over the policy's
action, then over the environment's percept, of the reward now plus the value
afterwards. -/
theorem discountedSum_bellman (hb : RewardsInUnitInterval E) (γ : DiscountFunction)
    (ν : Environment A E) (π : StochasticPolicy A E) (h : History A E) :
    discountedSum γ ν π h
      = ∑ a, (π.prob h a).toReal * ∑ e, (ν.probability h a e).toReal
          * (γ.weight h.length * reward e + discountedSum γ ν π (h ++ [(a, e)])) := by
  have hB := bellman hb γ ν π h
  rw [tail_mul_value hb] at hB
  rw [hB, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hl : (h ++ [(a, e)]).length = h.length + 1 := by simp
  rw [← hl, tail_mul_value hb, stepWeight]
  ring

omit [Fintype E] [HasReward E] in
/-- A deterministic choice collapses the average over actions. -/
theorem sum_prob_mul_of_deterministic {π : StochasticPolicy A E} {h : History A E} {a : A}
    [DecidableEq A] (hπ : ∀ b, π.prob h b = if b = a then 1 else 0) (F : A → ℝ) :
    ∑ b, (π.prob h b).toReal * F b = F a := by
  rw [Finset.sum_eq_single a]
  · simp [hπ]
  · intro b _ hba; simp [hπ, hba]
  · intro h; exact absurd (Finset.mem_univ a) h

/-! ### Locality: the value after `h` depends only on behaviour after `h` -/

omit [HasReward E] in
theorem contWeight_congr (ν : Environment A E) {π π' : StochasticPolicy A E} :
    ∀ {h : History A E}, (∀ x, π.prob (h ++ x) = π'.prob (h ++ x)) →
      ∀ x, contWeight ν π h x = contWeight ν π' h x
  | _, _, [] => rfl
  | h, hπ, y :: x => by
      have h0 : π.prob h = π'.prob h := by simpa using hπ []
      have hstep : stepWeight ν π h y = stepWeight ν π' h y := by
        simp only [stepWeight, h0]
      have hrest : ∀ x', π.prob ((h ++ [y]) ++ x') = π'.prob ((h ++ [y]) ++ x') := by
        intro x'; simpa using hπ (y :: x')
      rw [contWeight_cons, contWeight_cons, hstep, contWeight_congr ν hrest x]

theorem discountedSum_congr (γ : DiscountFunction) (ν : Environment A E)
    {π π' : StochasticPolicy A E} {h : History A E}
    (hπ : ∀ x, π.prob (h ++ x) = π'.prob (h ++ x)) :
    discountedSum γ ν π h = discountedSum γ ν π' h := by
  have hc := contWeight_congr ν hπ
  unfold discountedSum expectedReward
  simp only [hc]

/-! ### The optimal unnormalized value -/

section Optimal

variable (γ : DiscountFunction) (ν : Environment A E)

/-- `S*(h) = sup_π S^π(h)`. -/
noncomputable def optimalSum (h : History A E) : ℝ :=
  ⨆ π : StochasticPolicy A E, discountedSum γ ν π h

variable {γ ν}

theorem bddAbove_discountedSum (hb : RewardsInUnitInterval E) (h : History A E) :
    BddAbove (Set.range fun π : StochasticPolicy A E => discountedSum γ ν π h) :=
  ⟨γ.tail h.length, by rintro _ ⟨π, rfl⟩; exact discountedSum_le_tail hb γ ν π h⟩

theorem discountedSum_le_optimalSum (hb : RewardsInUnitInterval E)
    (π : StochasticPolicy A E) (h : History A E) :
    discountedSum γ ν π h ≤ optimalSum γ ν h :=
  le_ciSup (bddAbove_discountedSum hb h) π

variable [Nonempty A]

theorem optimalSum_le_tail (hb : RewardsInUnitInterval E) (h : History A E) :
    optimalSum γ ν h ≤ γ.tail h.length :=
  ciSup_le fun π => discountedSum_le_tail hb γ ν π h

theorem optimalSum_nonneg (hb : RewardsInUnitInterval E) (h : History A E) :
    0 ≤ optimalSum γ ν h := by
  obtain ⟨π⟩ := (inferInstance : Nonempty (StochasticPolicy A E))
  exact (discountedSum_nonneg hb γ ν π h).trans (discountedSum_le_optimalSum hb π h)

variable (γ ν)

/-- `Q*(h, a)`: take action `a` after `h`, then continue optimally. -/
noncomputable def qValue (h : History A E) (a : A) : ℝ :=
  ∑ e, (ν.probability h a e).toReal
    * (γ.weight h.length * reward e + optimalSum γ ν (h ++ [(a, e)]))

variable {γ ν}

omit [Nonempty A] in
/-- Bellman optimality, upper half: no policy beats acting by `Q*`. -/
theorem discountedSum_le_sum_qValue (hb : RewardsInUnitInterval E)
    (π : StochasticPolicy A E) (h : History A E) :
    discountedSum γ ν π h ≤ ∑ a, (π.prob h a).toReal * qValue γ ν h a := by
  rw [discountedSum_bellman hb]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  linarith [discountedSum_le_optimalSum (γ := γ) (ν := ν) hb π (h ++ [(a, e)])]

/-- Bellman optimality, lower half: every `Q*(h, a)` is achievable, up to any
`ε`, by splicing nearly optimal policies. -/
theorem qValue_le_optimalSum (hb : RewardsInUnitInterval E) (h : History A E) (a : A) :
    qValue γ ν h a ≤ optimalSum γ ν h := by
  classical
  refine le_of_forall_sub_le fun ε hε => ?_
  have hex : ∀ y : A × E, ∃ π : StochasticPolicy A E,
      optimalSum γ ν (h ++ [y]) - ε < discountedSum γ ν π (h ++ [y]) :=
    fun y => exists_lt_of_lt_ciSup (by linarith : optimalSum γ ν (h ++ [y]) - ε
      < optimalSum γ ν (h ++ [y]))
  choose next hnext using hex
  set π' := StochasticPolicy.patch h a next
  have hloc : ∀ y, discountedSum γ ν π' (h ++ [y]) = discountedSum γ ν (next y) (h ++ [y]) :=
    fun y => discountedSum_congr γ ν fun x => StochasticPolicy.patch_prob_extend h a next y x
  have hπ'S : discountedSum γ ν π' h
      = ∑ e, (ν.probability h a e).toReal
          * (γ.weight h.length * reward e + discountedSum γ ν (next (a, e)) (h ++ [(a, e)])) := by
    rw [discountedSum_bellman hb, sum_prob_mul_of_deterministic
      (StochasticPolicy.patch_prob_self h a next)]
    simp only [hloc]
  have hν := sum_probability_toReal_le_one ν h a
  calc qValue γ ν h a - ε
      ≤ qValue γ ν h a - ∑ e, (ν.probability h a e).toReal * ε := by
        have : ∑ e, (ν.probability h a e).toReal * ε ≤ ε := by
          rw [← Finset.sum_mul]; nlinarith
        linarith
    _ = ∑ e, (ν.probability h a e).toReal
          * (γ.weight h.length * reward e + (optimalSum γ ν (h ++ [(a, e)]) - ε)) := by
        rw [qValue, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
    _ ≤ discountedSum γ ν π' h := by
        rw [hπ'S]
        refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        linarith [hnext (a, e)]
    _ ≤ optimalSum γ ν h := discountedSum_le_optimalSum hb π' h

variable (γ ν)

/-- An action maximizing `Q*(h, ·)`. -/
noncomputable def greedyAction (h : History A E) : A :=
  Classical.choose (Finset.exists_max_image Finset.univ (qValue γ ν h) Finset.univ_nonempty)

theorem qValue_le_greedyAction (h : History A E) (a : A) :
    qValue γ ν h a ≤ qValue γ ν h (greedyAction γ ν h) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (qValue γ ν h) Finset.univ_nonempty)).2 a
    (Finset.mem_univ a)

variable {γ ν}

/-- **Bellman optimality**: `S*(h) = max_a Q*(h, a)`. -/
theorem optimalSum_eq_qValue (hb : RewardsInUnitInterval E) (h : History A E) :
    optimalSum γ ν h = qValue γ ν h (greedyAction γ ν h) := by
  refine le_antisymm (ciSup_le fun π => ?_) (qValue_le_optimalSum hb h _)
  refine (discountedSum_le_sum_qValue hb π h).trans ?_
  calc ∑ a, (π.prob h a).toReal * qValue γ ν h a
      ≤ ∑ a, (π.prob h a).toReal * qValue γ ν h (greedyAction γ ν h) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (qValue_le_greedyAction γ ν h a) ENNReal.toReal_nonneg
    _ = qValue γ ν h (greedyAction γ ν h) := by
        rw [← Finset.sum_mul, sum_policy_toReal, one_mul]

variable (γ ν)

/-- **The optimal policy**: after every history, take a greedy action. For the
Bayes mixture of a class this is Leike's Bayes-optimal agent; for the universal
mixture it is AIXI with discount function `γ`. -/
noncomputable def optimalPolicy : StochasticPolicy A E := by
  classical exact StochasticPolicy.ofDeterministic (greedyAction γ ν)

variable {γ ν}

theorem optimalPolicy_prob [DecidableEq A] (h : History A E) (b : A) :
    (optimalPolicy γ ν).prob h b = if b = greedyAction γ ν h then 1 else 0 := by
  unfold optimalPolicy StochasticPolicy.ofDeterministic
  simp only
  congr 1

theorem discountedSum_optimalPolicy (hb : RewardsInUnitInterval E) (h : History A E) :
    discountedSum γ ν (optimalPolicy γ ν) h
      = ∑ e, (ν.probability h (greedyAction γ ν h) e).toReal
          * (γ.weight h.length * reward e
            + discountedSum γ ν (optimalPolicy γ ν) (h ++ [(greedyAction γ ν h, e)])) := by
  classical
  rw [discountedSum_bellman hb, sum_prob_mul_of_deterministic (optimalPolicy_prob h)]

/-- The greedy policy's shortfall after `h` is at most the discount weight
remaining `m` steps later, for every `m`. -/
theorem optimalSum_sub_le_tail (hb : RewardsInUnitInterval E) (m : ℕ) :
    ∀ h : History A E,
      optimalSum γ ν h - discountedSum γ ν (optimalPolicy γ ν) h ≤ γ.tail (h.length + m) := by
  induction m with
  | zero =>
    intro h
    rw [add_zero]
    linarith [optimalSum_le_tail (γ := γ) (ν := ν) hb h,
      discountedSum_nonneg hb γ ν (optimalPolicy γ ν) h]
  | succ m ih =>
    intro h
    set a := greedyAction γ ν h
    have hstep : optimalSum γ ν h - discountedSum γ ν (optimalPolicy γ ν) h
        = ∑ e, (ν.probability h a e).toReal
            * (optimalSum γ ν (h ++ [(a, e)])
              - discountedSum γ ν (optimalPolicy γ ν) (h ++ [(a, e)])) := by
      rw [optimalSum_eq_qValue hb h, discountedSum_optimalPolicy hb h, qValue,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    have hT := γ.tail_nonneg (h.length + (m + 1))
    rw [hstep]
    calc ∑ e, (ν.probability h a e).toReal
          * (optimalSum γ ν (h ++ [(a, e)])
            - discountedSum γ ν (optimalPolicy γ ν) (h ++ [(a, e)]))
        ≤ ∑ e, (ν.probability h a e).toReal * γ.tail (h.length + (m + 1)) := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have := ih (h ++ [(a, e)])
          simpa [add_assoc, add_comm 1 m] using this
      _ ≤ γ.tail (h.length + (m + 1)) := by
          rw [← Finset.sum_mul]
          nlinarith [sum_probability_toReal_le_one ν h a]

omit [Fintype A] [Fintype E] [HasReward E] [Nonempty A] in
/-- The discount weight still ahead goes to zero. -/
theorem DiscountFunction.tendsto_tail (γ : DiscountFunction) (t : ℕ) :
    Tendsto (fun m => γ.tail (t + m)) atTop (𝓝 0) := by
  have h := tendsto_sum_nat_add fun j => γ.weight (t + j)
  refine h.congr fun m => ?_
  unfold DiscountFunction.tail
  exact tsum_congr fun k => by rw [add_assoc, add_comm k m]

/-- **The greedy policy attains the optimal unnormalized value.** -/
theorem discountedSum_optimalPolicy_eq (hb : RewardsInUnitInterval E) (h : History A E) :
    discountedSum γ ν (optimalPolicy γ ν) h = optimalSum γ ν h := by
  have hgap : optimalSum γ ν h - discountedSum γ ν (optimalPolicy γ ν) h ≤ 0 :=
    ge_of_tendsto' (γ.tendsto_tail h.length) fun m => optimalSum_sub_le_tail hb m h
  linarith [discountedSum_le_optimalSum (γ := γ) (ν := ν) hb (optimalPolicy γ ν) h]

/-- **Optimal policies exist** (Lattimore and Hutter 2014, Thm. 10, cited by
Leike in §4.1.2). For every environment, semimeasures included, and every
summable discount function, the greedy policy is optimal: it attains the
optimal value after every history. -/
theorem isOptimalPolicy_optimalPolicy (hb : RewardsInUnitInterval E) :
    IsOptimalPolicy γ ν (optimalPolicy γ ν) := by
  intro h
  have hbdd : BddAbove (Set.range fun π : StochasticPolicy A E => value γ ν π h) :=
    ⟨1, by rintro _ ⟨π, rfl⟩; exact value_le_one hb γ ν π h⟩
  refine le_antisymm (le_ciSup hbdd _) (ciSup_le fun π => ?_)
  unfold value
  refine div_le_div_of_nonneg_right ?_ (γ.tail_nonneg _)
  rw [discountedSum_optimalPolicy_eq hb h]
  exact discountedSum_le_optimalSum hb π h

theorem exists_isOptimalPolicy (hb : RewardsInUnitInterval E) :
    ∃ π, IsOptimalPolicy γ ν π :=
  ⟨optimalPolicy γ ν, isOptimalPolicy_optimalPolicy hb⟩

end Optimal

end UAI
