/-
# Learning, step 5: the law of an infinite interaction

`Learning/Convergence.lean` states its almost-sure results for any measure on
infinite interactions that gives each finite history its probability under the
history distribution `μ^π` (`IsTrajectoryMeasure`). This file shows such a
measure exists, so those results are not vacuous.

The construction is the Ionescu-Tulcea theorem, available in Mathlib as
`ProbabilityTheory.Kernel.trajMeasure`: start with the distribution of the first
step, then repeatedly draw the next step from a kernel that reads the history so
far. Here that kernel is "the policy picks an action, then the environment picks
a percept". It is a probability distribution because the environment is a
measure; a semimeasure would leave the next step undefined with positive
probability.
-/

import UAI.Learning.Convergence
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace UAI

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Finset

variable {A E : Type*} [Fintype A] [Fintype E]

section Construction

variable (μ : Environment A E) (hμ : μ.IsMeasure) (π : StochasticPolicy A E)

/-- The distribution of the next step after history `h`: the policy picks an
action, then the environment a percept. -/
noncomputable def stepPMF (h : History A E) : PMF (A × E) :=
  PMF.ofFintype (fun y => π.prob h y.1 * μ.probability h y.1 y.2) <| by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hμ h, mul_one]
    exact π.sum_prob h

theorem stepPMF_apply (h : History A E) (y : A × E) :
    stepPMF μ hμ π h y = ENNReal.ofReal (stepWeight μ π h y) := by
  rw [stepPMF, PMF.ofFintype_apply, stepWeight, ← ENNReal.toReal_mul, ENNReal.ofReal_toReal]
  exact ENNReal.mul_ne_top (π.prob_ne_top h y.1) (μ.probability_ne_top h y.1 y.2)

/-- Read the history recorded in the first `n + 1` coordinates. -/
def histOf (n : ℕ) (z : Π _ : Iic n, A × E) : History A E :=
  List.ofFn fun i : Fin (n + 1) => z ⟨i, mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩

variable [MeasurableSpace A] [MeasurableSpace E]
  [MeasurableSingletonClass A] [MeasurableSingletonClass E]

/-- The kernel that draws step `n + 1` given steps `0, …, n`. -/
noncomputable def stepKernel (n : ℕ) : Kernel (Π _ : Iic n, A × E) (A × E) where
  toFun z := (stepPMF μ hμ π (histOf n z)).toMeasure
  measurable' := measurable_of_countable _

instance (n : ℕ) : IsMarkovKernel (stepKernel μ hμ π n) :=
  ⟨fun _ => PMF.toMeasure.isProbabilityMeasure _⟩

/-- **The law of the interaction between `π` and `μ`**: the distribution of the
infinite sequence of action–percept steps. -/
noncomputable def trajectoryMeasure : Measure (ℕ → A × E) :=
  Kernel.trajMeasure (X := fun _ => A × E) (stepPMF μ hμ π []).toMeasure
    (stepKernel μ hμ π)

instance : IsProbabilityMeasure (trajectoryMeasure μ hμ π) := by
  unfold trajectoryMeasure; infer_instance

end Construction

/-! ### Every finite history gets its history-distribution probability -/

section Cylinders

omit [Fintype A] [Fintype E] in
theorem histOf_frestrictLe (n : ℕ) (ω : ℕ → A × E) :
    histOf n (Preorder.frestrictLe n ω) = pathPrefix ω (n + 1) := rfl

omit [Fintype A] [Fintype E] in
theorem histOf_injective (n : ℕ) : Function.Injective (histOf (A := A) (E := E) n) := by
  intro z₁ z₂ h
  have h' := List.ofFn_injective h
  funext i
  obtain ⟨i, hi⟩ := i
  exact congrFun h' ⟨i, Nat.lt_succ_of_le (mem_Iic.1 hi)⟩

omit [Fintype A] [Fintype E] in
theorem histOf_succ (n : ℕ) (z : Π _ : Iic (n + 1), A × E) :
    histOf (n + 1) z
      = histOf n (Preorder.frestrictLe₂ (π := fun _ => A × E) n.le_succ z)
          ++ [z ⟨n + 1, mem_Iic.2 le_rfl⟩] := by
  rw [histOf, List.ofFn_succ', List.concat_eq_append]
  rfl

omit [Fintype A] [Fintype E] in
/-- Every history of length `n + 1` is read off some point. -/
theorem exists_histOf {n : ℕ} (h : History A E) (hlen : h.length = n + 1) :
    ∃ z, histOf n z = h :=
  ⟨fun i => h[(i : ℕ)]'(by have := mem_Iic.1 i.2; omega), by
    apply List.ext_getElem
    · simp [histOf, hlen]
    · intro k _ _
      simp only [histOf, List.getElem_ofFn]⟩

variable (μ : Environment A E) (hμ : μ.IsMeasure) (π : StochasticPolicy A E)
variable [MeasurableSpace A] [MeasurableSpace E]
  [MeasurableSingletonClass A] [MeasurableSingletonClass E]

/-- **Finite-dimensional marginals.** The probability that the first `n + 1`
steps are the ones recorded in `z` is their history-distribution probability. -/
theorem trajectoryMeasure_frestrictLe (n : ℕ) (z : Π _ : Iic n, A × E) :
    trajectoryMeasure μ hμ π (Preorder.frestrictLe (π := fun _ => A × E) n ⁻¹' {z})
      = ENNReal.ofReal (historyWeight μ π (histOf n z)) := by
  unfold trajectoryMeasure
  induction n with
  | zero =>
    rw [← Measure.map_apply (Preorder.measurable_frestrictLe 0) (measurableSet_singleton z),
      Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      MeasurableEquiv.map_apply]
    have hpre : (MeasurableEquiv.piUnique (fun _ : Iic (0 : ℕ) => A × E)).symm ⁻¹' {z}
        = {z default} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro rfl; rfl
      · rintro rfl; funext i; rw [Subsingleton.elim i default]; rfl
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply]
    congr 1
    have hdef : (default : Iic (0 : ℕ)) = ⟨0, mem_Iic.2 le_rfl⟩ := Subsingleton.elim _ _
    simp [histOf, historyWeight, hdef]
  | succ n ih =>
    set z₀ := Preorder.frestrictLe₂ (π := fun _ => A × E) n.le_succ z
    set y := z ⟨n + 1, mem_Iic.2 le_rfl⟩
    have hset : Preorder.frestrictLe (π := fun _ => A × E) (n + 1) ⁻¹' {z}
        = (fun x : ℕ → A × E => (Preorder.frestrictLe n x, x (n + 1))) ⁻¹' ({z₀} ×ˢ {y}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext i
        obtain ⟨i, hi⟩ := i
        rcases Nat.lt_or_ge i (n + 1) with hlt | hge
        · have := congrFun h1 ⟨i, mem_Iic.2 (Nat.lt_succ_iff.1 hlt)⟩
          exact this
        · have hi' : i = n + 1 := le_antisymm (mem_Iic.1 hi) hge
          subst hi'
          exact h2
    rw [hset, ← Measure.map_apply (by fun_prop)
        ((measurableSet_singleton _).prod (measurableSet_singleton _)),
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_singleton,
      Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton _),
      ih, histOf_succ, historyWeight_append]
    change (stepPMF μ hμ π (histOf n z₀)).toMeasure {y} * _ = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply,
      ← ENNReal.ofReal_mul (stepWeight_nonneg μ π _ _), mul_comm]
    simp only [contWeight_cons, contWeight_nil, mul_one]
    rfl

/-- **The trajectory measure is the law of the interaction**: it gives every
finite history `h` the probability `μ^π(h)`. -/
theorem isTrajectoryMeasure_trajectoryMeasure :
    IsTrajectoryMeasure (trajectoryMeasure μ hμ π) μ π := by
  intro h
  rcases Nat.eq_zero_or_eq_succ_pred h.length with h0 | hs
  · have hnil : h = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    have hcyl : cylinder ([] : History A E) = Set.univ := by
      ext ω; simp [cylinder, pathPrefix]
    rw [hcyl, measure_univ]
    simp [historyWeight]
  · obtain ⟨n, hn⟩ : ∃ n, h.length = n + 1 := ⟨_, hs⟩
    obtain ⟨z, rfl⟩ := exists_histOf h hn
    have hcyl : cylinder (histOf n z)
        = Preorder.frestrictLe (π := fun _ => A × E) n ⁻¹' {z} := by
      ext ω
      simp only [cylinder, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hn, ← histOf_frestrictLe]
      exact (histOf_injective _).eq_iff
    rw [hcyl, trajectoryMeasure_frestrictLe]

end Cylinders


end UAI
