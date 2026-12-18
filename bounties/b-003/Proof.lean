import LeanBunker.Model.Trace

namespace B003H

open LeanBunker.Model

/-- Every set approval bit belongs to a present slot whose current key has a signature the
    oracle accepts at the current nonce over the pending hash. -/
def ApprovalsBacked {T : Sorts} (o : Oracle T) (s : State T) : Prop :=
  ∀ i : Slot, s.approvals i = true → s.present i = true ∧
    ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true

theorem backed_step {T : Sorts} (o : Oracle T) (s s' : State T) (x : Instr T)
    (hs : ApprovalsBacked o s) (h : step o s x = .ok s') : ApprovalsBacked o s' := by
  cases x with
  | addKey c sg idx raw =>
    obtain ⟨-, -, -, hi, k, -, hp, -, rfl⟩ := step_addKey_ok h
    intro j hj
    obtain ⟨hpj, σ, hv⟩ := hs j hj
    have hne : j ≠ ⟨idx, hi⟩ := by
      intro e; subst e; rw [hp] at hpj; cases hpj
    refine ⟨?_, σ, ?_⟩
    · simp only [setBit, hne, ↓reduceIte]; exact hpj
    · simp only [setKey, hne, ↓reduceIte]; exact hv
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    exact hs
  | propose hash idx σ =>
    obtain ⟨-, hi, -, hp, hval, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨-, hph, -, rfl⟩ | ⟨-, rfl⟩
    · intro j hj
      by_cases e : j = ⟨idx, hi⟩
      · subst e
        refine ⟨hp, σ, ?_⟩
        simp only [hph]; exact hval
      · simp only [setBit, e, ↓reduceIte] at hj
        exact hs j hj
    · intro j hj
      simp only [onlyBit, decide_eq_true_eq] at hj
      subst hj
      exact ⟨hp, σ, hval⟩
  | approve idx σ =>
    obtain ⟨-, -, hi, -, hp, -, hval, rfl⟩ := step_approve_ok h
    intro j hj
    by_cases e : j = ⟨idx, hi⟩
    · subst e
      exact ⟨hp, σ, hval⟩
    · simp only [setBit, e, ↓reduceIte] at hj
      exact hs j hj
  | execute b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_execute_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hr
    intro j hj
    simp [noBits] at hj
  | executeWithSigs es b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_executeWithSigs_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hr
    intro j hj
    simp [noBits] at hj

theorem backed_reachable {T : Sorts} (o : Oracle T) (s : State T) (hr : Reachable o s) :
    ApprovalsBacked o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  have h0 : ApprovalsBacked o s0 := by
    unfold init at hi
    split at hi
    · cases hi
      intro j hj
      simp [noBits] at hj
    · cases hi
  exact runs_preserves (ApprovalsBacked o) o (fun s s' i hs h => backed_step o s s' i hs h)
    tr s0 h0

end B003H

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, -, hh, q, hnd, hlen, hq⟩ := I1_execute_needs_quorum o s s' action ctx h
  have hb := B003H.backed_reachable o s hr
  refine ⟨q, hnd, hlen, fun i hi => ?_⟩
  obtain ⟨ha, hp, hk⟩ := hq i hi
  obtain ⟨-, σ, hv⟩ := hb i ha
  exact ⟨hp, hk, σ, by rw [hh]; exact hv⟩
