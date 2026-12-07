import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ArgumentRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkBody

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86Proofs Census Extra Extra.ChildTrack

private abbrev slotAt (s : KernelState) (j : Fin 13) : BitVec 64 :=
  s.regValue .rsp + BitVec.ofNat 64 (0x1e0 + 8*j.val)

private theorem slot_at_stack {s : KernelState} (j : Fin 13) (sp : s.regValue .rsp = 0x4479d0) :
    slotAt s j = BitVec.ofNat 64 (slotAddress j) := by
  unfold slotAt; rw [sp]
  exact (by decide +kernel : ∀ i : Fin 13, (0x4479d0 : BitVec 64) + BitVec.ofNat 64 (0x1e0 + 8*i.val) =
    BitVec.ofNat 64 (slotAddress i)) j

private def SlotEffect (s u : KernelState) (pc next : Nat) : Prop :=
  argvDepth next = 0 ∨ (argvDepth next = argvDepth pc ∧ u.external = s.external) ∨
    ∃ j : Fin 13, j.val = argvDepth pc ∧ argvDepth next = j.val+1 ∧
      u.external = memStore s.external (slotAt s j) (BitVec.ofNat 64 (slotValue j)) ∧
      memLoad u.external (slotAt s j) 64 = BitVec.ofNat 64 (slotValue j)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
private theorem classify {s u : KernelState} {addr site} (found : postBody? addr = some site) (i : StepInputs)
    (effect : (site.row.effect (attemptState s i.bits)).Holds s u)
    (write : u.external = (applyWrites s (site.row.effect (attemptState s i.bits)).writes).external) :
    SlotEffect s u addr (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat := by
  unfold postBody? at found
  split at found <;> cases found
  all_goals first
    | exact Or.inl (by decide +kernel)
    | exact Or.inr (.inl ⟨by decide +kernel,write⟩)
    | refine Or.inr (.inr ⟨⟨_,by decide +kernel⟩,rfl,by decide +kernel,?_,?_⟩)
      · dsimp only [F4011a0P13.row4045fe,F4011a0P13.row40460a,F4011a0P13.row404616,F4011a0P13.row404622,F4011a0P13.row40462e,F4011a0P13.row40463a,F4011a0P13.row404646,F4011a0P13.row404652,F4011a0P13.row40465e,F4011a0P13.row40466a,F4011a0P13.row404676,F4011a0P13.row404682,F4011a0P13.row40468e,
          FastEffectSite.ofPhaseRspStore,movM64Imm32Effect,storeEffect,storeAddrAt,applyWrites,
          List.foldl,Write.apply,Operand.write,AddrMode.addr] at write
        exact write
      · exact effect.writes

theorem ArgRow.body {s u : KernelState} {addr site tid} (found : postBody? addr = some site) (i : StepInputs)
    (old : ArgRow s tid (Extra.ChildTrack.live s)) (ref : KernelData.UserExecution u.external tid)
    (mem : ForkMemory u tid) (pc : s.RIP.toNat = addr) (sp : s.regValue .rsp = 0x4479d0)
    (rip : u.RIP = site.row.pc + BitVec.ofNat 64 site.row.bytes.length)
    (effect : (site.row.effect (attemptState s i.bits)).Holds s u)
    (write : u.external = (applyWrites s (site.row.effect (attemptState s i.bits)).writes).external) :
    ArgRow u tid (Extra.ChildTrack.live u) := by
  have next := congrArg BitVec.toNat rip
  refine ⟨?_,?_,?_⟩
  · change ArgvSlots u tid (argvDepth u.RIP.toNat)
    rw [next]
    have prior : ArgvSlots s tid (argvDepth addr) := pc ▸ old.slots
    rcases classify found i effect write with off | ⟨same,frame⟩ | ⟨j,before,after_,store,value⟩
    · rw [off]; exact fun k h => (Nat.not_lt_zero k.val h).elim
    · rw [same]; exact prior.of_reads (fun _ => by simp only [taskByte,frame])
    · rw [after_]
      rw [slot_at_stack j sp] at store value
      apply ArgvSlots.write_next j (before ▸ prior) store
      let a := BitVec.ofNat 64 (slotAddress j)
      have eq : a.toNat = slotAddress j := (by decide +kernel : ∀ k : Fin 13, (BitVec.ofNat 64 (slotAddress k)).toNat = slotAddress k) j
      have bits : (BitVec.ofNat 64 (slotValue j)).toNat = slotValue j := (by decide +kernel : ∀ k : Fin 13,
        (BitVec.ofNat 64 (slotValue k)).toNat = slotValue k) j
      have low : a.toNat + 8 ≤ AddressSpace.userAddressLimit := by
        rw [eq]; exact (by decide +kernel : ∀ k : Fin 13, slotAddress k+8 ≤ AddressSpace.userAddressLimit) j
      have inside : ∀ n < 8, Pid1BssAddress (a.toNat+n) := by
        rw [eq]; exact fun n hn => (by decide +kernel : ∀ k : Fin 13, ∀ b : Fin 8, Pid1BssAddress (slotAddress k+b.val)) j ⟨n,hn⟩
      have word := taskBytes_of_operand (a := a) (n := 8) ref (BitVec.ofNat 64 (slotValue j)) low
        ⟨by rw [eq]; exact (by decide +kernel : ∀ k : Fin 13, slotAddress k+8 ≤ LinuxUserProofs.Memory.userLimit) j,mem.access ref _ (.inl rfl) inside⟩ value
      simpa only [eq,bits] using word
  · intro use
    change u.RIP.toNat ∈ argvUses at use
    have h := next ▸ use
    have lea : u.regValue .rsi = s.regValue .rsp + 0x1e0 := by
      unfold postBody? at found
      split at found <;> cases found <;> first | exact absurd h (by decide +kernel) | exact effect.writes
    rw [sp] at lea; exact lea
  · intro use
    change u.RIP.toNat ∈ envUses at use
    have h := next ▸ use
    unfold postBody? at found
    split at found <;> cases found <;> exact absurd h (by decide +kernel)

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
