import ProtectedTransfer

open LeanSVM LeanSVM.CPI ProtectedTransfer ProtectedTransfer.Verify

namespace B006H


theorem bit_cong (x y : UInt8) (i j : Nat) (hxy : x = y) (hij : i = j) :
    x.toBitVec.getLsbD i = y.toBitVec.getLsbD j := by
  subst hxy; subst hij; rfl

theorem readU64_bit (s : SvmState) (a : UInt64) (k j : Nat) (hk : k < 8) (hj : j < 8) :
    (s.readU64 a).toBitVec.getLsbD (8 * k + j) = (s.mem (a + UInt64.ofNat k)).toBitVec.getLsbD j := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
      UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_or, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  all_goals simp
  all_goals simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_false, Bool.not_true, Bool.and_true,
      BitVec.getLsbD_of_ge]
  all_goals exact bit_cong _ _ _ _ (by rw [UInt64.add_assoc]; rfl) (by omega)

theorem byte_of_word (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) (k : Nat)
    (hk : k < 8) : s.mem (a + UInt64.ofNat k) = s.mem (b + UInt64.ofNat k) := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [← readU64_bit s a k j hk hj, ← readU64_bit s b k j hk hj, h]



theorem load8_ok {p : Ptr} {s s1 : SvmState} {b : UInt8} (h : rawLoadU8 p s = .ok b s1) :
    b = s.readU8 p ∧ s1 = s := by
  unfold rawLoadU8 at h; cases h; exact ⟨rfl, rfl⟩

theorem load64_ok {p : Ptr} {s s1 : SvmState} {b : UInt64} (h : rawLoadU64 p s = .ok b s1) :
    b = s.readU64 p ∧ s1 = s := by
  unfold rawLoadU64 at h; cases h; exact ⟨rfl, rfl⟩

theorem nextCursor_ok {acc v : Ptr} {s s1 : SvmState} (h : AccountView.nextCursor acc s = .ok v s1) :
    s1 = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨_, s2, h1, h2⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := load8_ok h1
  split at h2
  · obtain ⟨_, s3, h3, h4⟩ := bind_ok h2
    obtain ⟨_, rfl⟩ := load64_ok h3
    exact (pure_ok h4).2
  · exact (pure_ok h2).2

theorem requireNonDup_ok {acc : Ptr} {e : UInt64} {s s1 : SvmState} {u : Unit}
    (h : AccountView.requireNonDup acc e s = .ok u s1) : s1 = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨_, s2, h1, h2⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := load8_ok h1
  exact (require_ok h2).2

theorem isSigner_ok {acc : Ptr} {s s1 : SvmState} {b : Bool} (h : AccountView.isSigner acc s = .ok b s1) :
    (b = true → s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0) ∧ s1 = s := by
  unfold AccountView.isSigner at h
  obtain ⟨_, s2, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := load8_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  refine ⟨fun hb => ?_, rfl⟩
  simpa using hb

theorem isWritable_ok {acc : Ptr} {s s1 : SvmState} {b : Bool} (h : AccountView.isWritable acc s = .ok b s1) :
    s1 = s := by
  unfold AccountView.isWritable at h
  obtain ⟨_, s2, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := load8_ok h1
  exact (pure_ok h2).2

theorem pubkeyEq_ok {p1 p2 : Ptr} {s s1 : SvmState} {b : Bool} (h : pubkeyEq p1 p2 s = .ok b s1) :
    s1 = s ∧ (b = true → s.readU64 p1 = s.readU64 p2 ∧ s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
      s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧ s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) := by
  unfold pubkeyEq at h
  obtain ⟨_, s2, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := load64_ok h1
  obtain ⟨_, s3, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, rfl⟩ := load64_ok h3
  split at h4
  · obtain ⟨rfl, rfl⟩ := pure_ok h4
    exact ⟨rfl, fun hb => absurd hb (by decide)⟩
  rename_i e0
  obtain ⟨_, s4, h5, h6⟩ := bind_ok h4
  obtain ⟨rfl, rfl⟩ := load64_ok h5
  obtain ⟨_, s5, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := load64_ok h7
  split at h8
  · obtain ⟨rfl, rfl⟩ := pure_ok h8
    exact ⟨rfl, fun hb => absurd hb (by decide)⟩
  rename_i e1
  obtain ⟨_, s6, h9, h10⟩ := bind_ok h8
  obtain ⟨rfl, rfl⟩ := load64_ok h9
  obtain ⟨_, s7, h11, h12⟩ := bind_ok h10
  obtain ⟨rfl, rfl⟩ := load64_ok h11
  split at h12
  · obtain ⟨rfl, rfl⟩ := pure_ok h12
    exact ⟨rfl, fun hb => absurd hb (by decide)⟩
  rename_i e2
  obtain ⟨_, s8, h13, h14⟩ := bind_ok h12
  obtain ⟨rfl, rfl⟩ := load64_ok h13
  obtain ⟨_, s9, h15, h16⟩ := bind_ok h14
  obtain ⟨rfl, rfl⟩ := load64_ok h15
  obtain ⟨rfl, rfl⟩ := pure_ok h16
  refine ⟨rfl, fun hb => ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using e0
  · simpa using e1
  · simpa using e2
  · simpa using hb



theorem settle_gen {f : AccountView → AccountView → AccountView → UInt8 → Bool → SolanaM Unit}
    {rd : SolanaM UInt64} {cr : AccountView → UInt64 → SolanaM Unit}
    {v r t : AccountView} {op : UInt8} {ok : Bool} {s s' : SvmState}
    (hop : op = opCancel ∨ op = opReclaim) (h : f v r t op ok s = .ok () s')
    (hf : f = fun vault toRecip toSender op senderOk => do
      let now ← rd
      let releaseAt ← AccountView.readDataU64 vault offRelAt
      let amount ← AccountView.readDataU64 vault offAmount
      let lam ← AccountView.lamports vault
      let (r, s) ← payoutStep op senderOk now releaseAt amount lam
      AccountView.writeDataU64 vault offMagic 0
      AccountView.setLamports vault 0
      cr toRecip r
      cr toSender s) : ok = true := by
  subst hf
  obtain ⟨_, _, _, h2⟩ := bind_ok h
  obtain ⟨_, _, _, h4⟩ := bind_ok h2
  obtain ⟨_, _, _, h6⟩ := bind_ok h4
  obtain ⟨_, _, _, h8⟩ := bind_ok h6
  obtain ⟨⟨_, _⟩, _, h9, _⟩ := bind_ok h8
  obtain ⟨_, _, hc | hc | hc⟩ := payoutStep_ok h9
  · exact hc.2.1
  · rcases hop with rfl | rfl
    · exact absurd hc.2.1 (by decide)
    · exact absurd hc.2.1 (by decide)
  · exact hc.2.2.2.1


theorem checkVault_gen {f : AccountView → Ptr → SolanaM Unit} {v p : Ptr} {s s1 : SvmState} {u : Unit}
    (h : f v p s = .ok u s1)
    (hf : f = fun vault progId => do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
      SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount) :
    s1 = s := by
  subst hf
  obtain ⟨_, s2, h1, h2⟩ := bind_ok h
  have e1 := requireNonDup_ok h1; subst e1
  obtain ⟨_, s3, h3, h4⟩ := bind_ok h2
  have e3 := isWritable_ok h3; subst e3
  obtain ⟨_, s4, h5, h6⟩ := bind_ok h4
  have e5 := (require_ok h5).2; subst e5
  obtain ⟨_, s5, h7, h8⟩ := bind_ok h6
  have e7 := (pubkeyEq_ok h7).1; subst e7
  obtain ⟨_, s6, h9, h10⟩ := bind_ok h8
  have e9 := (require_ok h9).2; subst e9
  obtain ⟨_, s7, h11, h12⟩ := bind_ok h10
  have e11 := (load64_ok h11).2; subst e11
  obtain ⟨_, s8, h13, h14⟩ := bind_ok h12
  have e13 := (require_ok h13).2; subst e13
  obtain ⟨_, s9, h15, h16⟩ := bind_ok h14
  have e15 := (load64_ok h15).2; subst e15
  exact (require_ok h16).2

theorem split_k (k : UInt64) (c : Nat) (hc : c ≤ k.toNat) :
    k = UInt64.ofNat c + UInt64.ofNat (k.toNat - c) := by
  apply UInt64.toNat_inj.mp
  have hk := k.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
  have h1 : c % 2 ^ 64 = c := Nat.mod_eq_of_lt (by omega)
  have h2 : (k.toNat - c) % 2 ^ 64 = k.toNat - c := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bytes32 (s : SvmState) (P Q : UInt64) (w0 : s.readU64 P = s.readU64 Q)
    (w1 : s.readU64 (P + 8) = s.readU64 (Q + 8)) (w2 : s.readU64 (P + 16) = s.readU64 (Q + 16))
    (w3 : s.readU64 (P + 24) = s.readU64 (Q + 24)) (k : UInt64) (hk : k < 32) :
    s.readU8 (P + k) = s.readU8 (Q + k) := by
  have hn : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
  unfold SvmState.readU8
  rcases Nat.lt_or_ge k.toNat 8 with h0 | h0
  · have e := byte_of_word s P Q w0 k.toNat h0
    rwa [UInt64.ofNat_toNat] at e
  rcases Nat.lt_or_ge k.toNat 16 with h1 | h1
  · have e := byte_of_word s (P + 8) (Q + 8) w1 (k.toNat - 8) (by omega)
    rw [split_k k 8 h0, ← UInt64.add_assoc, ← UInt64.add_assoc]
    exact e
  rcases Nat.lt_or_ge k.toNat 24 with h2 | h2
  · have e := byte_of_word s (P + 16) (Q + 16) w2 (k.toNat - 16) (by omega)
    rw [split_k k 16 h1, ← UInt64.add_assoc, ← UInt64.add_assoc]
    exact e
  · have e := byte_of_word s (P + 24) (Q + 24) w3 (k.toNat - 24) (by omega)
    rw [split_k k 24 h2, ← UInt64.add_assoc, ← UInt64.add_assoc]
    exact e

end B006H

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  unfold cancel at h
  obtain ⟨vault, s1, h1, h2⟩ := bind_ok h
  have e1 := B006H.nextCursor_ok h1; subst s1
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  have e3 := B006H.requireNonDup_ok h3; subst s2
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  have e5 := B006H.checkVault_gen h5 rfl; subst s3
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  have e7 := B006H.isWritable_ok h7; subst s4
  obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
  have e9 := (require_ok h9).2; subst s5
  obtain ⟨isS, s6, h11, h12⟩ := bind_ok h10
  obtain ⟨e11, hw⟩ := B006H.pubkeyEq_ok h11; subst s6
  obtain ⟨sg, s7, h13, h14⟩ := bind_ok h12
  obtain ⟨hsg, e13⟩ := B006H.isSigner_ok h13; subst s7
  have hok := B006H.settle_gen hop h14 rfl
  rw [Bool.and_eq_true] at hok
  obtain ⟨w0, w1, w2, w3⟩ := hw hok.1
  exact ⟨hsg hok.2, vault, h1, B006H.bytes32 s _ _ w0 w1 w2 w3⟩
