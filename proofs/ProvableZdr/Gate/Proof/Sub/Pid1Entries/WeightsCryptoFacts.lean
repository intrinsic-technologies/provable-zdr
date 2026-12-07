import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsOpenSpans
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsReadyResult

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option maxRecDepth 100000
local instance : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0

open Lean Parser.Tactic in
local macro "unfold_named " moduleName:ident constName:ident loc:location : tactic =>
  `(tactic| unfold $(mkIdent (mkPrivateNameCore moduleName.getId constName.getId)) $loc:location)

/-- Equal BSS byte ranges yield the same 64-bit operand for the header comparison. -/
private theorem loadPair {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    {a b : BitVec 64} (loA : 0x408000 ≤ a.toNat) (hiA : a.toNat + 8 ≤ 0x554728)
    (loB : 0x408000 ≤ b.toNat) (hiB : b.toNat + 8 ≤ 0x554728)
    (bytes : ∀ i < 8, Control.gateByte s (a.toNat + i) = Control.gateByte s (b.toNat + i)) :
    memLoad s.external a 64 = memLoad s.external b 64 := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  change i < 8 at hi
  have left := Receive.weights_bss_word_byte inv.endpoint.refined.machine sel a (memLoad s.external a 64) rfl i hi (by omega) (by omega)
  have right := Receive.weights_bss_word_byte inv.endpoint.refined.machine sel b (memLoad s.external b 64) rfl i hi (by omega) (by omega)
  rw [bytes i hi] at left
  rw [← storedByte_memLoad s.external a (n := 64) i hi]
  exact Option.some.inj (left.symm.trans right)

private abbrev HeaderBytes (s : KernelState) := ∀ i < 256,
  Control.gateByte s (0x4510c0 + i) = some (Receive.expectedHeaderByte i)

private theorem headerProbe {h s w base f g} (inv : Invariant installed h s w) (sel : Control.selected s)
    (hs : Receive.HeaderState base f g h s) :
    (s.RIP = 0x406771 → HeaderBytes s → condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false) ∧
    (s.RIP = 0x40678e → s.regValue .rax = 0) := by
  cases hs with
  | setup _ _ _ _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | memsetPre _ _ _ _ _ _ _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | memsetAlign _ _ _ _ _ _ _ _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | memsetWords _ _ _ _ _ _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | memsetPost _ _ _ _ _ _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | fillHeader _ _ _ _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | memcmpPre _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | memcmpLoop _ _ hdr _ _ _ _ _ _ _ k hk _ pc st =>
    constructor
    · intro ip match0
      unfold_named ProvableZdr.Gate.Contracts.Receive.WeightsHeader ProvableZdr.Gate.Proof.Receive.MemcmpLoopState at st
      rw [ip] at st
      obtain ⟨_, a0, a8, b0, b8, cond⟩ := st
      have pair {a b : BitVec 64} {off : Nat}
          (addrA : a.toNat = 0x4510c0 + off) (addrB : b.toNat = 0x447bb0 + off) (endAt : off + 8 ≤ 256) :
          memLoad s.external a 64 = memLoad s.external b 64 := by
        apply loadPair inv sel (by omega) (by omega) (by omega) (by omega)
        intro i hi
        rw [addrA, addrB, Nat.add_assoc, Nat.add_assoc]
        exact (match0 _ (by omega)).trans (hdr _ (by omega)).symm
      rw [cond, a0, b0, a8, b8]
      have aN : ((0x4510c0 : BitVec 64) + BitVec.ofNat 64 (16*k)).toNat = 0x4510c0 + 16*k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; change (0x4510c0 + _ % _) % _ = _; omega
      have bN : ((0x447bb0 : BitVec 64) + BitVec.ofNat 64 (16*k)).toNat = 0x447bb0 + 16*k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; change (0x447bb0 + _ % _) % _ = _; omega
      have p0 := pair aN bN (by omega)
      have p8 := pair (a := 0x4510c0 + BitVec.ofNat 64 (16*k) + 8)
        (b := 0x447bb0 + BitVec.ofNat 64 (16*k) + 8) (off := 16*k+8)
        (by rw [BitVec.toNat_add, aN]; change (_ + 8) % 2^64 = _; omega)
        (by rw [BitVec.toNat_add, bN]; change (_ + 8) % 2^64 = _; omega) (by omega)
      simpa using And.intro p0 p8
    · intro ip; rw [ip] at pc; exact absurd pc (by decide)
  | memcmpTail _ _ _ _ _ _ pc _ _ zero =>
    exact ⟨fun ip => by rw [ip] at pc; exact absurd pc (by decide), zero⟩
  | cmpBytes _ _ _ _ _ _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | memcmpMismatch _ _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | memcmpEpilogue _ _ _ _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | postMemcmp _ _ _ _ pc => constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)

structure CryptoPoints (s : KernelState) : Prop where
  setup : s.RIP = 0x401395 → CryptoBridge.Solo pid1 s
  caller : s.RIP = 0x401398 → ∃ kw j chunk, j < chunkCount ∧
    bytesAt s 0x5510d8 (littleBytes 4 j) ∧ Receive.WeightsCaller s kw j chunk
  compare : s.RIP = 0x406771 → bytesAt s 0x5510d8 (littleBytes 4 0) ∧
    (HeaderBytes s → condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false)
  equalTail : s.RIP = 0x40678e → s.regValue .rax = 0

theorem cryptoPoints (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (site : siteAt h s = .weights) : CryptoPoints s := by
  obtain ⟨p, base, carrier⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsControlFacts
    ProvableZdr.Gate.Proof.Pid1Entries.Weights.carrierAt) entry inv site
  have hidden {task : LinuxUser.Task} {entry : SyscallEntry} (found : s.external.task? pid1 = some task)
      (phase : task.phase = .syscall entry) : False := Sub.Pid1Stack.noCarries_of_selected sel found (.inl phase)
  cases carrier with
  | prologue solo noChild mem file mon pc st =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | preCrypto solo noChild f_phase f_rec stk phCont recCont rbx rsp mem file mon pc st =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
    · exact solo
    · unfold_named ProvableZdr.Gate.Contracts.Receive.WeightsControl ProvableZdr.Gate.Proof.Receive.PreCryptoState at st
      rw [ip] at st
      obtain ⟨hnonce, _, hrdi, hrsi, hr9, hrcx, hrdx, hr8, _⟩ := st
      obtain ⟨kw, keys, j, chunk, fd, file0, kwSz, jBnd, len, _⟩ := p
      obtain ⟨kwAt, chunkAt, indexAt, _⟩ := mem
      have bound : chunkSize j ≤ 1048576 := by unfold chunkSize; split <;> decide
      exact ⟨kw, j, chunk, jBnd, indexAt, kwSz, kwAt, hnonce, chunkAt, len,
        congrArg BitVec.toNat hrdi, congrArg BitVec.toNat hrsi, congrArg BitVec.toNat hrdx,
        congrArg BitVec.toNat hrcx, congrArg BitVec.toNat hr8, by
          change (s.regValue .r9).toNat = chunk.size; rw [hr9, BitVec.toNat_ofNat]; change chunk.size % 2^64 = chunk.size; apply Nat.mod_eq_of_lt; omega⟩
  | crypto solo noChild f_crypto f_phase f_rec stk phCont recCont preHist postHist callE histEq
      callInfo callPC callAfterRIP callAfterSel callRbx callR14 callR15 callR8 callR9 callRspBefore
      callRspAfter callArgs inside c r n path live jAt fdMem file mon =>
    have form := c.cert.covered live solo.current
    obtain ⟨_, site0, _⟩ := c.formBytes form
    have no := (privconst% ProvableZdr.Gate.Contracts.Receive.WeightsControl ProvableZdr.Gate.Proof.Receive.crypto_site_not_reached) ((c.active live solo.current).1.rip ▸ site0)
    change ReleasePC.reached s.RIP.toNat = false at no
    constructor <;> intro ip <;> rw [ip] at no <;> exact absurd no (by decide +kernel)
  | postCryptoFail solo noChild f_phase f_rec stk phCont recCont pc raxNz zfFalse =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | postCryptoOk plain solo noChild f_phase f_rec stk phCont recCont gcmOk plainSize rbx r14 rsp
      mem file mon pc st =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | header plain solo noChild f_phase f_rec phCont recCont jZero gcmOk plainSize mem file mon hs =>
    have range := (privconst% ProvableZdr.Gate.Contracts.Receive.WeightsControl ProvableZdr.Gate.Proof.Receive.export_header_rip) hs
    constructor <;> intro ip
    · rw [ip] at range; exact absurd range (by decide)
    · rw [ip] at range; exact absurd range (by decide)
    · obtain ⟨_, indexAt, _⟩ := mem
      exact ⟨jZero ▸ indexAt, (headerProbe inv sel hs).1 ip⟩
    · exact (headerProbe inv sel hs).2 ip
  | writeLoop plain fb solo noChild f_phase f_rec phCont recCont plainSize fbLt rbx r14 r15 mem
      file mon pc st =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | writePending plain fb noChild f_wr f_phase f_rec stk phCont recCont plainSize fbLt task entry
      curS found phaseS setupS procReady domNone fromIssue nr1 arg1 arg2 arg3 ctxRbx ctxR12 ctxR14
      ctxR15 ctxRsp slotBytes fdBytes plainAt jAt file mon =>
    exact (hidden found phaseS).elim
  | writePostErr solo noChild f_phase f_rec phCont recCont pc st =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | writePostOk plain fb n solo noChild f_phase f_rec phCont recCont plainSize fbLt nPos nLe rbx
      r12 mem file monPost pc st =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | afterWriteNotLast j solo noChild f_phase f_rec stk phCont recCont jLt rbx pc st =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | afterWriteLast solo noChild f_phase f_rec phCont recCont lastChunk rbx file monPhase monFull
      pc st =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | closePending noChild f_cl f_phase f_rec stk phCont recCont lastChunk task entry curS found
      phaseS setupS procReady domNone fromIssue nr3 arg1 ctxRsp slotBytes file monPhase monFull =>
    exact (hidden found phaseS).elim
  | closePost solo noChild f_cl f_phase f_rec stk phCont recCont pc rsp slot =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | phaseDone solo noChild f_phase f_rec stk phCont recCont pc =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | recordDone solo noChild f_rec stk recCont pc =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | wipe solo noChild f_wipe f_rec stk wipeCont recCont pc =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)
  | mainDone solo noChild stk pc =>
    constructor <;> intro ip <;> rw [ip] at pc <;> exact absurd pc (by decide)

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
