import ProvableZdr.Gate.Proof.Sub.Pid1Entries.OpenReturnCut

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs
open CallSetup Census WriteCensus CryptoBridge Sub.Kept

local instance : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
set_option maxRecDepth 100000

/-- The certified WEIGHTS AES return and the parser's decision for that invocation. -/
def OpenDecision (h : List Edge) (s : KernelState) : Prop :=
  (monAt installed h).session.phase = .sending fail .paused ∨
  success s ∧ ∃ j plain, j < chunkCount ∧ bytesAt s 0x5510d8 (littleBytes 4 j) ∧ bytesAt s 0x4510c0 plain ∧
    plain.size = chunkSize j ∧ (j ≠ 0 ∨ plain.extract 0 Llama2c.hdrLen = octets Llama2c.header)

private theorem keepIndex {pre post e u w kw j chunk} (inv : Invariant installed (pre ++ e :: post) u w)
    (call : CryptoCall .aesGcm e 0x40139d) (pc : e.before.RIP = 0x401398)
    (args : Receive.WeightsCaller e.before kw j chunk) (atIdx : bytesAt e.before 0x5510d8 (littleBytes 4 j))
    (first : ∀ x ∈ post, ¬ (ParentUser x.before ∧ x.before.RIP.toNat = 0x40139d ∧ reg x.before .rsp = reg e.before .rsp)) :
    bytesAt u 0x5510d8 (littleBytes 4 j) := by
  obtain ⟨v, arch⟩ := inv.prefix pre.length e (by simp)
  have atCall : Invariant installed pre e.before v := by simpa using arch
  have target : e.after.RIP.toNat = 0x30001240 := by
    have table : ∀ row ∈ ReleasePC.cryptoCalls, row.1 = 0x401398 → row.2.1 = 0x30001240 := by decide +kernel
    exact table _ call.call (congrArg BitVec.toNat pc)
  have sp : reg e.before .rsp = 0x4479d0 := by
    rw [(call_stack atCall.endpoint.refined.machine call).1]; simp [pc]
  have spA : reg e.after .rsp = 0x4479c8 := by
    have k := call.stack; change reg e.after .rsp + 8 = reg e.before .rsp at k; omega
  have pushed := call_preserves_buffer atCall.endpoint.refined.machine call (by rw [sp]; decide)
    (by rw [Receive.littleBytes4_size]; decide) atIdx
  have push := call_push atCall.endpoint.refined.machine call
  have outPtr := (push.registers .r8 (by decide)).trans args.dataPtr
  have outLen := (push.registers .r9 (by decide)).trans args.dataLen
  have out : CryptoImage.aesGcm.output e.after = (0x4510c0,chunk.size) := by
    simpa only [CryptoImage.output, target, reduceCtorEq, Nat.reduceEqDiff, ite_false, Nat.add_zero] using Prod.ext outPtr outLen
  obtain ⟨c⟩ := Crypto.AtCall.invocation .openGcm Crypto.LateCalls.gcmOpen atCall.reached atCall
    (by rw [pc]; decide) call target Crypto.aesGcmCertificate
  have sz := args.size
  have limit : chunkSize j ≤ 1048576 := by unfold chunkSize; split <;> decide
  have apart : ∀ i < 4, ¬ c.wrapper.writeFootprint (CryptoImage.aesGcm.output e.after)
      (reg e.after .rsp) (reg e.before .rsp) (0x5510d8+i) := by
    intro i hi
    rw [out,sp,spA]
    simpa only [Nat.add_sub_cancel_left] using Receive.crypto_outside_footprint c.wrapper
      (outLo := 0x4510c0) (outHi := 0x4510c0 + chunk.size) (a := 0x5510d8+i)
      (by omega) (by omega) (by omega) (.inr (by omega))
  have trace := (last_segment inv.reached).2
  have kept : memory u pid1 0x5510d8 4 = memory e.after pid1 0x5510d8 4 := by
    rcases c.caller_memory_until_return (Refined.soloAtCryptoCall atCall call) trace 0x5510d8 4 (by decide)
      apart with ⟨keep, _⟩ | ⟨front, rest, z, split, part, done, keep⟩
    · exact keep.2
    · have atZ : z = u := by
        cases rest with
        | nil =>
          rw [List.append_nil] at split
          subst split
          exact (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyFrame ProvableZdr.Gate.Proof.Pid1Entries.edges_end) part trace
        | cons x xs =>
          rw [split] at trace first
          have before := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyFrame ProvableZdr.Gate.Proof.Pid1Entries.edges_split) trace part
          obtain ⟨ref,_⟩ := done.user
          have user : ParentUser z := ⟨ref.selected, by rw [← Option.some_get ref.present]; exact ref.user⟩
          exact (first x (by simp) ⟨before ▸ user, before ▸ ((congrArg BitVec.toNat done.pc).trans c.returnPC),
            before ▸ congrArg BitVec.toNat (done.sp.trans c.returnSP)⟩).elim
      subst atZ
      exact keep.2
  unfold bytesAt at pushed ⊢
  rw [Receive.littleBytes4_size] at pushed ⊢
  rwa [kept]

theorem decisionAtReturn (entry : Receive.WeightsEntry) {h s w i u es w'}
    (inv : Invariant installed h s w) (external : Control.LiveCrypto h s) (selected : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) (pc : u.RIP.toNat = 0x40139d)
    (chainH : 0x401398 :: chain <+: callSites h)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w') :
    OpenDecision (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨cut⟩ := openCut (callPc := 0x401398) (retPc := 0x40139d) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) inv external selected step pc chainH
  have addr : cut.call.before.RIP = 0x401398 := BitVec.eq_of_toNat_eq cut.pc
  rcases openAtCall entry cut.source (cryptoCall_selected cut.issued) addr cut.caller with failed | ⟨kw,j,chunk,pt,bnd,jAt,args,opened⟩
  · exact .inl (cut.phase _ _ failed)
  · have size := open_chunk_size opened
    have exactOpen := (Receive.certified_weights_open (cut.split ▸ after) cut.issued addr cut.first cut.returned
      Crypto.LateCalls.gcmOpen args bnd pt size).mp opened
    exact .inr ⟨exactOpen.1, j, pt, bnd, keepIndex (cut.split ▸ after) cut.issued addr args jAt cut.first,
      exactOpen.2.1, size, exactOpen.2.2⟩

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
