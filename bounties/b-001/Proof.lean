import TokenSwap

namespace B001H
open TokenSwap

theorem prod2 (a b x y z s : Nat) (h1 : a * x ≤ y * s) (h2 : b * x ≤ z * s) :
    a * b * x ^ 2 ≤ y * z * s ^ 2 := by
  have h := Nat.mul_le_mul h1 h2
  have e1 : a * b * x ^ 2 = (a * x) * (b * x) := by
    rw [Nat.pow_two]; simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : y * z * s ^ 2 = (y * s) * (z * s) := by
    rw [Nat.pow_two]; simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, e2]; exact h

theorem depStep (E u S l : Nat) (hE : 0 < E) (hl : l ≤ u * S / E) : E * (S + l) ≤ (E + u) * S := by
  have := (Nat.le_div_iff_mul_le hE).1 hl
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm E l]
  omega

theorem wdStep (E m S : Nat) : E * (S - m) ≤ (E - m * E / S) * S := by
  have := Nat.div_mul_le_self (m * E) S
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm E m]
  omega

theorem depCase (vA oA vB oB L u1 u2 : Nat) (hoA : oA ≤ vA) (hoB : oB ≤ vB)
    (hA : 0 < vA - oA) (hB : 0 < vB - oB) :
    (vA - oA) * (vB - oB) *
        (L + min (u1 * (L + MINIMUM_LIQUIDITY) / (vA - oA)) (u2 * (L + MINIMUM_LIQUIDITY) / (vB - oB))
          + MINIMUM_LIQUIDITY) ^ 2 ≤
      (vA + u1 - oA) * (vB + u2 - oB) * (L + MINIMUM_LIQUIDITY) ^ 2 := by
  have ex : L + min (u1 * (L + MINIMUM_LIQUIDITY) / (vA - oA)) (u2 * (L + MINIMUM_LIQUIDITY) / (vB - oB))
      + MINIMUM_LIQUIDITY = (L + MINIMUM_LIQUIDITY) +
        min (u1 * (L + MINIMUM_LIQUIDITY) / (vA - oA)) (u2 * (L + MINIMUM_LIQUIDITY) / (vB - oB)) := by
    omega
  have ea : vA + u1 - oA = (vA - oA) + u1 := by omega
  have eb : vB + u2 - oB = (vB - oB) + u2 := by omega
  rw [ex, ea, eb]
  apply prod2
  · exact depStep _ _ _ _ hA (Nat.min_le_left _ _)
  · exact depStep _ _ _ _ hB (Nat.min_le_right _ _)

theorem wdCase (vA oA vB oB L m : Nat) (hm : m ≤ L) :
    (vA - oA) * (vB - oB) * (L - m + MINIMUM_LIQUIDITY) ^ 2 ≤
      (vA - m * (vA - oA) / (L + MINIMUM_LIQUIDITY) - oA) *
        (vB - m * (vB - oB) / (L + MINIMUM_LIQUIDITY) - oB) * (L + MINIMUM_LIQUIDITY) ^ 2 := by
  have ex : L - m + MINIMUM_LIQUIDITY = (L + MINIMUM_LIQUIDITY) - m := by omega
  rw [ex, Nat.sub_right_comm vA, Nat.sub_right_comm vB]
  apply prod2
  · exact wdStep _ _ _
  · exact wdStep _ _ _

end B001H

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le; have oB := hp.owedB_le; have eA := hp.effectiveA_pos
  have eB := hp.effectiveB_pos
  simp only [Pool.effectiveA, Pool.effectiveB] at eA eB
  cases hs with
  | deposit w w' a b m h =>
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals (try subst pool')
    all_goals simp only [Pool.effectiveA, Pool.effectiveB]
    all_goals exact B001H.depCase _ _ _ _ _ _ _ oA oB eA eB
  | withdraw w w' a ma mb h =>
    unfold withdrawLiquidity at h
    ok_facts h
    all_goals (try subst pool')
    simp only [Pool.effectiveA, Pool.effectiveB]
    apply B001H.wdCase
    assumption
  | swap w w' d i m h =>
    unfold swapTokens feeSplit swapOutput at h
    cases d <;> simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;> ok_facts h
    all_goals (try subst pool')
    all_goals simp only [Pool.effectiveA, Pool.effectiveB]
    all_goals exact Nat.mul_le_mul_right _ (by assumption)
  | claim w w' h =>
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    all_goals
      obtain ⟨rfl, -⟩ := h
      simp only [Pool.effectiveA, Pool.effectiveB]
      apply Nat.le_of_eq
      congr 1
      try (congr 1 <;> omega)
