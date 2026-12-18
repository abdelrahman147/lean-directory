import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  have key : ∀ (a r S m : Nat), m ≤ a * S / r →
      min m (S + m) * (r + a) / (S + m) ≤ a := by
    intro a r S m hm
    have hmin : min m (S + m) = m := Nat.min_eq_left (Nat.le_add_left m S)
    rw [hmin]
    apply Nat.div_le_of_le_mul
    have h1 : m * r ≤ a * S :=
      Nat.le_trans (Nat.mul_le_mul_right r hm) (Nat.div_mul_le_self (a * S) r)
    have h2 : a * S = S * a := Nat.mul_comm a S
    rw [Nat.mul_add, Nat.add_mul]
    omega
  by_cases hs : p.shares = 0
  · obtain ⟨h0, h1⟩ := hempty hs
    have e : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := Nat.sqrt (a0 * a1) },
          Nat.sqrt (a0 * a1)) := by
      simp [addLiq, hs]
    rw [e]
    simp only [removeLiq, Nat.min_self, h0, h1, Nat.zero_add]
    constructor
    · apply Nat.div_le_of_le_mul; exact Nat.le_refl _
    · apply Nat.div_le_of_le_mul; exact Nat.le_refl _
  · have e : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1,
                  shares := p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) },
          min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) := by
      simp [addLiq, hs]
    rw [e]
    simp only [removeLiq]
    constructor
    · exact key a0 p.r0 p.shares _ (Nat.min_le_left _ _)
    · exact key a1 p.r1 p.shares _ (Nat.min_le_right _ _)
