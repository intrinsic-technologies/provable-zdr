import ProvableZdr.Gate.Contracts.Receive.LoadTable
import ProvableZdr.Gate.Contracts.Receive.LoadSchedule
import ProvableZdr.Gate.Contracts.Receive.WeightsHeader
import ProvableZdr.Gate.Contracts.Receive.MemcpyCalleeRegs
import ProvableZdr.Gate.Proof.Crypto.History
import ProvableZdr.Gate.Proof.ReceiveWeightsOpenFd
import P256.Proofs.SecretKeyFromBytes.Encoding
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Branch.Triple
import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
import ProvableZdr.Gate.Proof.Files.CreateDispatch
import ProvableZdr.Gate.Proof.Files.OpenTables

/-! # Infrastructure for the LOAD receive site: `.rodata`, jumps, `memcpy`, crypto calls, and `open`

Provides all building blocks used by `LoadSym` and `LoadControl`:
* `.rodata` readability & byte readback (`gateRodata_byte`, `gateRodata_bytesAt`, `gateRodata_memcpy_got`),
* Generic single-step theorem for `loadJumps` (`loadJump_step`),
* Direct/indirect `memcpy` calls (`load_memcpy_got_call`, `load_memcpy_r12_call`), callee-saved
  preservation across `Memcpy.Row` (`memcpy_row_step`, `memcpy_ret_step`), and verified 65-byte
  copy origins for the four LOAD `memcpy` sites,
* Generic crypto-call entry (`crypto_call_enters`) and `LiveCrypto` advance/return (`crypto_call_step`),
* (the creating-open non-EINTR return `create_reply_not_eintr` is in `LoadMemcpy`, which
  needs `LoadCreateKernel`),
* HPKE size and round-trip lemmas (`sec1_reencode_eq`, `be12_xor_zero`, `dh_size_32`,
  `labeledExtract_size_32`, `labeledExpand_size_le32`). -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.Platform LinuxUser.Machine Loader Elf CryptoBridge
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup
open ProvableZdr.Gate.Contracts.Wire

local instance : X86.Machine.Bindings := Platform.Profile.bindings 0

/-! ### `.rodata` readability and byte readback (`0x407000..0x407318`) -/

private def rodataSeg : LoadSegment := ⟨4, 0x2a000, 0x407000, 0x318, 0x318, 4096⟩

private theorem rodataSeg_mem : rodataSeg ∈ Qemu.image.loads :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem gateRodata_byte {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {off : Nat} (hi : off < 0x318) :
    Control.gateByte s (0x407000 + off) = some (Qemu.image.byte (0x2a000 + off)) := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨sp, _, _, vm, _, _, _, _, read⟩ := m.images.segment rodataSeg_mem (show off < rodataSeg.memsz from hi)
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  have huser : AddressSpace.isUserAddress (0x407000 + off) = true := by
    unfold AddressSpace.isUserAddress AddressSpace.userAddressLimit BackingStore.pageSize
    exact decide_eq_true (by omega)
  simp only [Control.gateByte, ht, hsp, huser, bind, Option.bind, ↓reduceIte]
  exact read (by decide) hi

theorem gateRodata_bytesAt {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {off : Nat} {bs : ByteArray} (hi : off + bs.size ≤ 0x318)
    (matchBytes : ∀ i : Fin bs.size, Qemu.image.byte (0x2a000 + (off + i.val)) = bs.data[i.val]'i.isLt) :
    bytesAt s (0x407000 + off) bs := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  apply bytesAt_of_observed_bytes ht hsp
  intro i
  have ilt : i.val < bs.size := i.isLt
  rw [Nat.add_assoc, gateRodata_byte m active (by omega), matchBytes ⟨i.val, ilt⟩]
  rfl

theorem gateRodata_accessible {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {addr : BitVec 64} {len : Nat}
    (lo : 0x407000 ≤ addr.toNat) (hi : addr.toNat + len ≤ 0x407318) :
    LinuxUserProofs.Accessible .Memory_Read s.external addr len := by
  intro j hj
  obtain ⟨ref, _, _⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have off : addr.toNat + j - 0x407000 < rodataSeg.memsz := by change _ < 0x318; omega
  obtain ⟨space, mp, bp, vm, mapped, back, perms, _, _⟩ := m.images.segment rodataSeg_mem off
  have eqAddr : rodataSeg.vaddr + (addr.toNat + j - 0x407000) = addr.toNat + j := by
    change 0x407000 + _ = _; omega
  rw [eqAddr] at mapped
  have curSp : LinuxUserProofs.Memory.space s.external = space := by
    unfold LinuxUserProofs.Memory.space
    simp only [KernelData.currentSpace?, KernelData.currentTask?, active.1, ht,
      Option.bind_some, m.images.taskSpace ref.task ht, vm, Option.getD_some]
  refine ⟨mp, by rw [curSp]; exact mapped, ?_⟩
  have hread : mp.permissions.read = true := by
    rw [perms]; simp [rodataSeg, LoadSegment.permissions, Loader.PF_R]
  have hpage : (mp.pagePermissions).allows .read = true := by
    unfold AddressSpace.Mapping.pagePermissions
    rw [back]
    cases hk : mp.kind <;> cases hfs : mp.fileState <;> simp [hread, AddressSpace.Permissions.allows]
  simpa [LinuxUser.Machine.Platform.access] using hpage

theorem dataReadable_of_rodata {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (tsc : BitVec 64) (pf : Bool) (i : StepInputs)
    {addr : BitVec 64} {len : Nat}
    (lo : 0x407000 ≤ addr.toNat) (hi : addr.toNat + len ≤ 0x407318) :
    letI : Bindings := Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    DataReadable (attemptState s i.bits) addr len := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  refine ⟨?_, ?_⟩
  · change addr.toNat + len ≤ LinuxUserProofs.Memory.userLimit
    unfold LinuxUserProofs.Memory.userLimit; omega
  · exact gateRodata_accessible m active lo hi

theorem gateRodata_memByte {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {off : Nat} (hi : off < 0x318) :
    memByte s.external (BitVec.ofNat 64 (0x407000 + off)) = Qemu.image.byte (0x2a000 + off) := by
  have gb := gateRodata_byte m active hi
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  have hcur : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, ht, hsp]
  have hnat : (BitVec.ofNat 64 (0x407000 + off)).toNat = 0x407000 + off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have huser : AddressSpace.isUserAddress (0x407000 + off) = true := by
    unfold AddressSpace.isUserAddress AddressSpace.userAddressLimit BackingStore.pageSize
    exact decide_eq_true (by omega)
  rw [memByte_kernel _ _ (by rw [hnat]; unfold LinuxUserProofs.Memory.userLimit; omega), hcur, hnat]
  unfold Control.gateByte at gb
  simp only [ht, hsp, huser, bind, Option.bind, ↓reduceIte, AddressSpace.readByte?] at gb
  unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
  cases hres : sp.resolve (0x407000 + off) with
  | none => simp [hres] at gb
  | some loc =>
    rcases loc with ⟨mp, pg, o⟩
    simp only [hres] at gb ⊢
    cases hallow : mp.permissions.allows .read <;> simp [hallow] at gb
    exact gb

theorem gateRodata_memcpy_got {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    memLoad s.external 0x4072e8 64 = 0x4067f0 := by
  apply memLoad_eq_of_memByte (by decide)
  intro j hj
  have hadd : (0x4072e8 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (0x407000 + (0x2e8 + j)) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (0x4072e8 : BitVec 64).toNat = 0x4072e8 := rfl
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hj' : j < 8 := hj
    omega
  rw [hadd, gateRodata_memByte m active (by have : j < 8 := hj; omega)]
  have hj' : j < 8 := hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-! ### Generic single-step execution for `loadJumps` -/

def jumpNextPC (pc : BitVec 64) (fl : StatusFlags) : JumpForm → BitVec 64
  | .jmp8 d => branchTarget pc 2 (d.signExtend 64)
  | .jmp32 d => branchTarget pc 5 (d.signExtend 64)
  | .jcc8 cc d => if condHolds cc fl then branchTarget pc 2 (d.signExtend 64) else pc + 2
  | .jcc32 cc d => if condHolds cc fl then branchTarget pc 6 (d.signExtend 64) else pc + 6

private theorem loadJump_targets_low :
    loadJumps.all (fun r => decide ((r.2.target r.1).toNat < 0x407000)) = true := by
  decide +kernel

theorem loadJump_step {pc : BitVec 64} {jf : JumpForm}
    (mem : (pc, jf) ∈ loadJumps)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.external = s.external ∧
    StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS ∧
    (∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    u.RIP = jumpNextPC pc (StatusFlags.ofRFLAGS s.RFLAGS) jf := by
  have hchk := List.all_eq_true.mp loadJumps_ok (pc, jf) mem
  have htgt : (jf.target pc).toNat < 0x407000 :=
    of_decide_eq_true (List.all_eq_true.mp loadJump_targets_low (pc, jf) mem)
  simp only [checkLoadJump, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hchunk⟩, hfit⟩, hsingle⟩, hfree⟩, hbytes⟩ := hchk
  have hcode : ∀ x ∈ codeRange pc jf.bytes, x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) (pc.toNat - 0x400000) jf.bytes.length hbytes hchunk hfit
    apply BitVec.eq_of_toNat_eq
    have haddr : Img.textSection.address.toNat = 0x400000 := rfl
    rw [BitVec.toNat_add, haddr, BitVec.toNat_ofNat]
    have hm1 : (pc.toNat - 0x400000) % 2 ^ 64 = pc.toNat - 0x400000 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, Nat.add_sub_of_le hlo]
    exact Nat.mod_eq_of_lt (by have := pc.isLt; omega)
  have hshort : jf.bytes.length < 2 ^ 32 := by omega
  have hpos : 0 < jf.bytes.length := refusalFree_ne_nil hfree
  have hhi' : pc.toNat < 0x407000 := by omega
  obtain ⟨task, live, _⟩ := m.user active
  have ready := (m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi')).ready (atPC ▸ hsingle) i
  have fetch := m.fetch active hcode
  obtain ⟨enc, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP jf.bytes) s from atPC ▸ fetch)
    hpos hshort
  have allow := refusal_of_codeAt s jf.bytes hfree enc low
  have hlim : (jf.target pc).toNat < LinuxUserProofs.Memory.userLimit := by
    unfold LinuxUserProofs.Memory.userLimit; omega
  letI : Bindings := Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  cases jf with
  | jmp8 d =>
    obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live ready
      (jmp_rel8_effect_step_data pc d hlim) (jmp_rel8_effect_exact_data pc d hlim)
      fetch atPC allow
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have extEq : v.external = s.external := back
    refine ⟨rfl, ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩, extEq,
      holds.agrees.agree .flags (by simp [jmpEffect, Effect.components]) rfl,
      fun r => holds.agrees.agree (.reg r) (by simp [jmpEffect, Effect.components]) rfl, holds.rip⟩
  | jmp32 d =>
    obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live ready
      (jmp_rel32_effect_step_data pc d hlim) (jmp_rel32_effect_exact_data pc d hlim)
      fetch atPC allow
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have extEq : v.external = s.external := back
    refine ⟨rfl, ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩, extEq,
      holds.agrees.agree .flags (by simp [jmpEffect, Effect.components]) rfl,
      fun r => holds.agrees.agree (.reg r) (by simp [jmpEffect, Effect.components]) rfl, holds.rip⟩
  | jcc8 cc d =>
    obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live ready
      (jcc_rel8_effect_step pc cc d) (jcc_rel8_effect_exact pc cc d)
      fetch ⟨atPC, fun _ => hlim⟩ allow
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have extEq : v.external = s.external := back
    refine ⟨rfl, ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩, extEq,
      holds.agrees.agree .flags (by simp [jccEffect, branchEffect, Effect.components]) rfl,
      fun r => holds.agrees.agree (.reg r) (by simp [jccEffect, branchEffect, Effect.components]) rfl, holds.rip⟩
  | jcc32 cc d =>
    obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live ready
      (jcc_rel32_effect_step pc cc d) (jcc_rel32_effect_exact pc cc d)
      fetch ⟨atPC, fun _ => hlim⟩ allow
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have extEq : v.external = s.external := back
    refine ⟨rfl, ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩, extEq,
      holds.agrees.agree .flags (by simp [jccEffect, branchEffect, Effect.components]) rfl,
      fun r => holds.agrees.agree (.reg r) (by simp [jccEffect, branchEffect, Effect.components]) rfl, holds.rip⟩

/-! ### Indirect `memcpy` calls (`0x401f30`, `0x40267c`, `0x40342c`, `0x403444`) -/

private theorem call_got_target_eq {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : BitVec 64) (disp : BitVec 32)
    (addrEq : (AddrMode.rip disp).addr s (pc + BitVec.ofNat 64 (callMemLen (.rip disp))) = 0x4072e8) :
    callMemPtr pc (.rip disp) s = 0x4067f0 := by
  change memLoad s.external ((AddrMode.rip disp).addr s (pc + BitVec.ofNat 64 (callMemLen (.rip disp)))) 64 = 0x4067f0
  rw [addrEq]
  exact gateRodata_memcpy_got m active

/-- Both GOT-indirect `memcpy` calls (`0x401f30` and `0x40267c`) push their 6-byte continuation
at `[rsp - 8]`, enter `0x4067f0`, preserve all non-`rsp` GPRs, and push a call-stack frame. -/
theorem load_memcpy_got_call {pc : BitVec 64} {disp : BitVec 32}
    (which : (pc = 0x401f30 ∧ disp = 0x53b2) ∨ (pc = 0x40267c ∧ disp = 0x4c66))
    {h s u i es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (rsp : s.regValue .rsp = 0x4479d0)
    (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = 0x4067f0 ∧
    u.regValue .rsp = 0x4479c8 ∧
    memLoad u.external 0x4479c8 64 = pc + 6 ∧
    (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem 0x4479c8 : Operand 64), pc + 6⟩)} ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, []⟩, 6⟩ :: callStack h := by
  have hcode : ∀ x ∈ codeRange pc (encodeCallM64 (.rip disp)), x ∈ Img.code := by
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0x1f30 6 <;> decide +kernel
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0x267c 6 <;> decide +kernel
  have haddr : ∀ st : KernelState, (AddrMode.rip disp).addr st (pc + BitVec.ofNat 64 (callMemLen (.rip disp))) = 0x4072e8 := by
    intro st; rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [AddrMode.addr, callMemLen, AddrMode.tail]
  have hlo : 0x400000 ≤ pc.toNat := by rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hhi : pc.toNat < 0x407000 := by rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hsingle : pc.toNat ∉ ReleasePC.repeatString := by rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hfree : refusalFree (encodeCallM64 (.rip disp)) = true := by rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hshort : (encodeCallM64 (.rip disp)).length < 2 ^ 32 := by rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hlen : gateCallLength pc.toNat = some 6 := by rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  obtain ⟨task, live, _⟩ := m.user active
  have ready := (m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)).ready (atPC ▸ hsingle) i
  have fetch := m.fetch active hcode
  obtain ⟨enc, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP (encodeCallM64 (.rip disp))) s from atPC ▸ fetch)
    (refusalFree_ne_nil hfree) hshort
  have allow := refusal_of_codeAt s _ hfree enc low
  have htgt : callMemPtr pc (.rip disp) (attemptState s i.bits) = 0x4067f0 :=
    call_got_target_eq m active pc disp (haddr _)
  letI : Bindings := Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have hpushAddr : pushAddr (attemptState s i.bits) = 0x4479c8 := by
    change s.regValue .rsp - 8 = 0x4479c8; rw [rsp]; decide
  have hpre : DataCallMemPre pc (.rip disp) (attemptState s i.bits) := by
    refine ⟨⟨⟨atPC, ?_⟩, ?_⟩, ?_⟩
    · rw [hpushAddr]; exact dataWritable_of_bss m active _ _ _ (by decide) (by decide)
    · rw [htgt]; change (0x4067f0 : BitVec 64).toNat < LinuxUserProofs.Memory.userLimit
      unfold LinuxUserProofs.Memory.userLimit; decide
    · rw [haddr]; exact dataReadable_of_rodata m active _ _ _ (by decide) (by decide)
  obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live ready
    (call_m64_effect_step_data pc (.rip disp) trivial rfl rfl)
    (call_m64_effect_exact_data pc (.rip disp) trivial rfl rfl)
    fetch hpre allow
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have ord : Ordinary pid1 s i v := ordinary_of_accepted_effect task live ready
    (call_m64_effect_step_data pc (.rip disp) trivial rfl rfl) fetch hpre allow step
  have extEq : v.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem 0x4479c8 : Operand 64), pc + 6⟩)} := by
    have h1 := applyWrites_byteStores s (callEffect (callMemPtr pc (.rip disp)) (pc + BitVec.ofNat 64 (callMemLen (.rip disp))) (attemptState s i.bits)).writes
    have hreg : writeBytes ⟨(Operand.reg 4 : Operand 64), (0x4479c8 : BitVec 64)⟩ = [] := rfl
    have hlen6 : callMemLen (.rip disp) = 6 := rfl
    have hflat : (callEffect (callMemPtr pc (.rip disp)) (pc + BitVec.ofNat 64 (callMemLen (.rip disp))) (attemptState s i.bits)).writes.flatMap writeBytes =
        writeBytes ⟨(Operand.mem 0x4479c8 : Operand 64), pc + 6⟩ := by
      simp only [callEffect, pushEffect, hpushAddr, hlen6, List.flatMap_cons, List.flatMap_nil,
        hreg, List.append_nil, List.nil_append]
      rfl
    rw [back, h1, hflat]
  have selV : Control.selected v := ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩
  have hrspV : v.regValue .rsp = 0x4479c8 := by
    have w := holds.writes.1; change v.regValue .rsp = pushAddr (attemptState s i.bits) at w; rwa [hpushAddr] at w
  have hslotV : memLoad v.external 0x4479c8 64 = pc + 6 := by
    have w := holds.writes.2; change memLoad v.external (pushAddr (attemptState s i.bits)) 64 = pc + 6 at w; rwa [hpushAddr] at w
  refine ⟨rfl, selV, holds.rip.trans htgt, hrspV, hslotV,
    fun r hr => holds.agrees.agree (.reg r) (by
      simp only [callEffect, pushEffect, Effect.components, List.map, Write.component, Operand.component,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((h | h) | h)
      · exact hr (Component.reg.inj h)
      · cases h
      · cases h) rfl,
    extEq, callStack_push active ord (atPC ▸ hlen)⟩

/-- Both `call *%r12` `memcpy` calls (`0x40342c` and `0x403444`) push their 3-byte continuation
at `[rsp - 8]`, enter `0x4067f0`, preserve all non-`rsp` GPRs, and push a call-stack frame. -/
theorem load_memcpy_r12_call {pc : BitVec 64}
    (which : pc = 0x40342c ∨ pc = 0x403444)
    {h s u i es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (rsp : s.regValue .rsp = 0x4479d0) (r12 : s.regValue .r12 = 0x4067f0)
    (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = 0x4067f0 ∧
    u.regValue .rsp = 0x4479c8 ∧
    memLoad u.external 0x4479c8 64 = pc + 3 ∧
    (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem 0x4479c8 : Operand 64), pc + 3⟩)} ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, []⟩, 3⟩ :: callStack h := by
  have hcode : ∀ x ∈ codeRange pc [0x41, 0xff, 0xd4], x ∈ Img.code := by
    rcases which with rfl | rfl
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0x342c 3 <;> decide +kernel
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0x3444 3 <;> decide +kernel
  have hlo : 0x400000 ≤ pc.toNat := by rcases which with rfl | rfl <;> decide
  have hhi : pc.toNat < 0x407000 := by rcases which with rfl | rfl <;> decide
  have hsingle : pc.toNat ∉ ReleasePC.repeatString := by rcases which with rfl | rfl <;> decide
  have hlen : gateCallLength pc.toNat = some 3 := by rcases which with rfl | rfl <;> decide +kernel
  obtain ⟨task, live, _⟩ := m.user active
  have ready := (m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)).ready (atPC ▸ hsingle) i
  have fetch := m.fetch active hcode
  obtain ⟨enc, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP [0x41, 0xff, 0xd4]) s from atPC ▸ fetch)
    (by decide) (by decide)
  have allow := refusal_of_codeAt s [0x41, 0xff, 0xd4] (by decide) enc low
  letI : Bindings := Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have hpushAddr : pushAddr (attemptState s i.bits) = 0x4479c8 := by
    change s.regValue .rsp - 8 = 0x4479c8; rw [rsp]; decide
  have hr12Eq : (Operand.reg (gprNumber 0 (rexB (0x41 : UInt8).toBitVec) (modrmRm 0xd4)) : Operand 64).read
      (attemptState s i.bits) = 0x4067f0 := by
    change s.regValue .r12 = 0x4067f0; exact r12
  have hpre : DataCallPre pc (fun st : KernelState =>
      (Operand.reg (gprNumber 0 (rexB (0x41 : UInt8).toBitVec) (modrmRm 0xd4)) : Operand 64).read st)
      (attemptState s i.bits) := by
    refine ⟨⟨atPC, ?_⟩, ?_⟩
    · rw [hpushAddr]; exact dataWritable_of_bss m active _ _ _ (by decide) (by decide)
    · dsimp only; rw [hr12Eq]; change (0x4067f0 : BitVec 64).toNat < LinuxUserProofs.Memory.userLimit
      unfold LinuxUserProofs.Memory.userLimit; decide
  obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live ready
    (call_r64_rex_effect_step_data pc 0x41 0xd4 (by decide) (by decide) (by decide))
    (call_r64_rex_effect_exact_data pc 0x41 0xd4 (by decide) (by decide) (by decide))
    fetch hpre allow
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have ord : Ordinary pid1 s i v := ordinary_of_accepted_effect task live ready
    (call_r64_rex_effect_step_data pc 0x41 0xd4 (by decide) (by decide) (by decide)) fetch hpre allow step
  have extEq : v.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem 0x4479c8 : Operand 64), pc + 3⟩)} := by
    have h1 := applyWrites_byteStores s (callEffect (fun st : KernelState =>
      (Operand.reg (gprNumber 0 (rexB (0x41 : UInt8).toBitVec) (modrmRm 0xd4)) : Operand 64).read st)
      (pc + BitVec.ofNat 64 3) (attemptState s i.bits)).writes
    have hreg : writeBytes ⟨(Operand.reg 4 : Operand 64), (0x4479c8 : BitVec 64)⟩ = [] := rfl
    have hflat : (callEffect (fun st : KernelState =>
      (Operand.reg (gprNumber 0 (rexB (0x41 : UInt8).toBitVec) (modrmRm 0xd4)) : Operand 64).read st)
      (pc + BitVec.ofNat 64 3) (attemptState s i.bits)).writes.flatMap writeBytes =
        writeBytes ⟨(Operand.mem 0x4479c8 : Operand 64), pc + 3⟩ := by
      simp only [callEffect, pushEffect, hpushAddr, List.flatMap_cons, List.flatMap_nil,
        hreg, List.append_nil, List.nil_append]
      rfl
    rw [back, h1, hflat]
  have selV : Control.selected v := ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩
  have hrspV : v.regValue .rsp = 0x4479c8 := by
    have w := holds.writes.1; change v.regValue .rsp = pushAddr (attemptState s i.bits) at w; rwa [hpushAddr] at w
  have hslotV : memLoad v.external 0x4479c8 64 = pc + 3 := by
    have w := holds.writes.2; change memLoad v.external (pushAddr (attemptState s i.bits)) 64 = pc + 3 at w; rwa [hpushAddr] at w
  refine ⟨rfl, selV, holds.rip.trans hr12Eq, hrspV, hslotV,
    fun r hr => holds.agrees.agree (.reg r) (by
      simp only [callEffect, pushEffect, Effect.components, List.map, Write.component, Operand.component,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((h | h) | h)
      · exact hr (Component.reg.inj h)
      · cases h
      · cases h) rfl,
    extEq, callStack_push active ord (atPC ▸ hlen)⟩

/-! ### `memcpy` callee-saved register preservation and 65-byte verified origins -/

/-- Executing `ret` at `0x40681e` (`memcpy` return) pops the return address from `[rsp]`,
advances `rsp` by 8, keeps `external` and all non-`rsp` GPRs unchanged, and pops `callStack`. -/
theorem memcpy_ret_step {h s u i es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x40681e) (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧
    u.RIP = memLoad s.external (s.regValue .rsp) 64 ∧
    u.regValue .rsp = s.regValue .rsp + 8 ∧
    u.external = s.external ∧
    (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = (callStack h).tail := by
  have gate := m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)
  have site : s.RIP ∈ retGuardRows.map RetGuardRow.pc := by rw [pc]; decide +kernel
  obtain ⟨r, _, atPC⟩ := List.mem_map.mp site
  have pre := r.pre gate atPC.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have text : ∀ x ∈ codeRange s.RIP [0xc3], x ∈ Img.code := by
    rw [pc]
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x681e 1 <;> decide +kernel
  have fetch := m.fetch active text
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready (by rw [pc]; decide) i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have ord : Ordinary pid1 s i v := ordinary_of_accepted_effect task live (gate.ready (by rw [pc]; decide) i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    fetch pre (refusal_of_codeAt s [0xc3] (by decide) code low) step
  have extEq : v.external = s.external := by
    simpa [retEffect, applyWrites, Write.apply, Operand.write] using back
  refine ⟨rfl, ⟨by rw [extEq]; exact active.1, by rw [extEq]; exact active.2⟩,
    holds.rip, holds.writes, extEq, fun q hq => holds.agrees.agree (.reg q) (by
      simp only [retEffect, Effect.components, List.map, Write.component, Operand.component,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact hq (Component.reg.inj h)
      · cases h) rfl,
    by rw [callStack_snoc, stackChange_of_retPC active ord (by rw [pc]; decide +kernel)]; rfl⟩

/-- Entry `Memcpy.Row` for a concrete copy `memcpy(dst, src, n)`. -/
def loadMemcpyEntry (src dst n : Nat) (ax cx r8 : BitVec 64) : Memcpy.Row :=
  ⟨.plain .save, ⟨ax, cx, BitVec.ofNat 64 n, BitVec.ofNat 64 src, BitVec.ofNat 64 dst, r8⟩, false⟩

/-- Boundedness check: every `rep movs` iteration stays inside `[dst, dst + n)` and BSS. -/
def memcpyWithin (dst n : Nat) (r : Memcpy.Row) : Bool :=
  match r.op with
  | .moves p => decide (r.regs.cx ≠ 0 → dst ≤ r.regs.di.toNat ∧ r.regs.di.toNat + p.width ≤ dst + n)
  | _ => true

def memcpyBounded (dst n : Nat) : Nat → Memcpy.Row → Bool
  | 0, r => match r.op with | .ret => true | _ => false
  | k + 1, r => match r.op with
    | .ret => true
    | _ => r.safe && memcpyWithin dst n r && memcpyBounded dst n k r.next

theorem memcpyBounded_step {dst n k} {r : Memcpy.Row} (more : r.op ≠ .ret)
    (ok : memcpyBounded dst n (k + 1) r = true) :
    r.safe = true ∧ memcpyWithin dst n r = true ∧ memcpyBounded dst n k r.next = true := by
  cases op : r.op <;> simp_all [memcpyBounded, Bool.and_eq_true, and_assoc]

theorem memcpy_origin_outside {dst n} :
    ∀ (k : Nat) (r : Memcpy.Row), memcpyBounded dst n k r = true →
      ∀ a : Nat, (a < dst ∨ dst + n ≤ a) → Memcpy.origin k r a = a
  | 0, _, _, _, _ => rfl
  | k + 1, r, ok, a, out => by
    cases hop : r.op with
    | ret => simp [Memcpy.origin, hop]
    | plain o =>
      obtain ⟨_, _, hnext⟩ := memcpyBounded_step (by simp [hop]) ok
      simp only [Memcpy.origin, hop, Memcpy.Row.prior]
      exact memcpy_origin_outside k r.next hnext a out
    | moves p =>
      obtain ⟨_, hwin, hnext⟩ := memcpyBounded_step (by simp [hop]) ok
      have ih := memcpy_origin_outside k r.next hnext a out
      simp only [Memcpy.origin, hop, ih, Memcpy.Row.prior]
      have hwb : r.regs.cx ≠ 0 → dst ≤ r.regs.di.toNat ∧ r.regs.di.toNat + p.width ≤ dst + n :=
        of_decide_eq_true (by simpa only [memcpyWithin, hop] using hwin)
      split
      · next hit =>
        obtain ⟨nz, h1, h2⟩ := hit
        obtain ⟨lo, hi⟩ := hwb nz
        omega
      · rfl

/-- `Memcpy.Row.next` after the first instruction `.save` does not depend on entry `ax`, `cx`, `r8`
once `.leadCount` overwrites `cx` and `.low` overwrites `r8` (from `ax := di`). -/
theorem memcpyBounded_indep (dst n : Nat) (src : Nat) (ax cx r8 : BitVec 64) (k : Nat) :
    memcpyBounded dst n (k + 7) (loadMemcpyEntry src dst n ax cx r8) =
    memcpyBounded dst n (k + 7) (loadMemcpyEntry src dst n 0 0 0) :=
  rfl

theorem memcpyOrigin_indep (dst n src : Nat) (ax cx r8 : BitVec 64) (k a : Nat) :
    Memcpy.origin (k + 7) (loadMemcpyEntry src dst n ax cx r8) a =
    Memcpy.origin (k + 7) (loadMemcpyEntry src dst n 0 0 0) a :=
  rfl

/-- All four 65-byte `memcpy` sites in LOAD are bounded and copy `[src, src+65)` to `[dst, dst+65)`. -/
def loadMemcpySites : List (Nat × Nat) :=
  [(0x447bb8, 0x447a50), (0x447bb8, 0x447ac8), (0x4510c0, 0x447bb0), (0x447ac8, 0x447bf1)]

theorem loadMemcpySites_bounded :
    loadMemcpySites.all (fun p => memcpyBounded p.2 65 40 (loadMemcpyEntry p.1 p.2 65 0 0 0)) = true := by
  decide +kernel

theorem loadMemcpySites_origin :
    loadMemcpySites.all (fun p =>
      (List.range 65).all (fun j =>
        decide (Memcpy.origin 40 (loadMemcpyEntry p.1 p.2 65 0 0 0) (p.2 + j) = p.1 + j))) = true := by
  decide +kernel

/-- Single-step advance for any non-ret `Memcpy.Row`: advances the row, keeps `Solo`, `callStack`,
`es = []`, `nsmRequests`, all callee-saved registers, and transports `Memcpy.origin` byte specs. -/
theorem memcpy_row_step {h s u i es} (m : Control.MachineControl h s) (solo : Solo pid1 s)
    {dst n k : Nat} {r : Memcpy.Row} (mat : r.Matches s) (notRet : r.op ≠ .ret)
    (ok : memcpyBounded dst n (k + 1) r = true)
    (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Solo pid1 u ∧ r.next.Matches u ∧ memcpyBounded dst n k r.next = true ∧
    MemcpyCalleeRegs s u ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h ∧
    ∀ a v, Control.gateByte s (Memcpy.origin (k + 1) r a) = some v →
      Control.gateByte u (Memcpy.origin k r.next a) = some v := by
  obtain ⟨safe, _, hnext⟩ := memcpyBounded_step notRet ok
  obtain ⟨matU, soloU, keepByte⟩ := Memcpy.row_run m solo r mat notRet safe run
  have active : Control.selected s := by
    obtain ⟨t, ht, hu⟩ := solo.user
    exact ⟨solo.current, by simp [ht, hu, Task.Phase.isUser]⟩
  have hkeepStk : gateKeepsFrames s.RIP.toNat = true := by
    rw [mat.1]
    cases op : r.op with
    | ret => exact (notRet op).elim
    | plain o => cases o <;> decide +kernel
    | moves p => cases p <;> decide +kernel
  have stkEq : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
    rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s, .run i, u, es⟩) hkeepStk]; rfl
  have ⟨esNil, hcal, hnsm⟩ : es = [] ∧ MemcpyCalleeRegs s u ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
    cases hop : r.op with
    | ret => exact (notRet hop).elim
    | plain o =>
      have ip : s.RIP = o.pc := by simpa [hop, Memcpy.Instruction.pc] using mat.1
      obtain ⟨es0, cal0⟩ := memcpy_plain_step_callee m active o ip i run
      have ext0 := (memcpy_plain_step m active o ip i run).2.1
      exact ⟨es0, cal0, by rw [ext0]⟩
    | moves p =>
      have ip : s.RIP = p.pc := by simpa [hop, Memcpy.Instruction.pc] using mat.1
      obtain ⟨es0, cal0⟩ := memcpy_rep_step_callee m active p ip i run
      have ext0 := (memcpy_step_stores m active p ip i run).2
      exact ⟨es0, cal0, by rw [ext0]⟩
  refine ⟨esNil, soloU, matU, hnext, hcal, hnsm, stkEq, fun a v hgb => ?_⟩
  apply keepByte _ v
  have horig : Memcpy.origin (k + 1) r a = r.prior (Memcpy.origin k r.next a) := by
    cases hop : r.op <;> simp_all [Memcpy.origin]
  rwa [← horig]

/-! ### Generic crypto-call entry and `LiveCrypto` step -/

/-- Any direct 5-byte crypto call from gate text enters `LiveCrypto` cleanly, returning
its `CryptoCall`, `CertifiedInvocation`, and entry `Path` + `live` witness. -/
theorem crypto_call_enters {callPC targetPC : BitVec 64} {im : CryptoImage} {w : CryptoBridge.Wrapper}
    {retPC : Nat}
    (wImage : w.text = im.text)
    (wEntry : targetPC.toNat = w.text.base + w.offset)
    (notReached : ReleasePC.reached targetPC.toNat = false)
    (direct : gateCallLength callPC.toNat = some 5)
    (branch : relativeBranchAt callPC.toNat = some targetPC)
    (retUnique : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = callPC.toNat → r.2.2 = retPC)
    (inGate : 0x400000 ≤ callPC.toNat ∧ callPC.toNat < 0x407000)
    {h s ws i u es w'}
    (inv : Invariant installed h s ws) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (active : Control.selected s) (atPC : s.RIP = callPC)
    (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = targetPC ∧
    u.regValue .rsp = s.regValue .rsp - 8 ∧
    (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
    u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add s.RIP 5⟩)} ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, []⟩, 5⟩ :: callStack h ∧
    CryptoCall im ⟨s, .run i, u, []⟩ retPC ∧
    ∃ (c : CertifiedInvocation im ⟨s, .run i, u, []⟩ retPC) (r : RamState) (n : Nat),
      LinuxUserProofs.Bridge.Path c.boundary n r c.final ∧ c.live r u := by
  obtain ⟨esNil, selU, ripU, spU, _, kp, ext, stkEq⟩ :=
    direct_call_with_slot (dest := targetPC) inv.endpoint.refined.machine active
      (atPC ▸ direct) (atPC ▸ branch) step
  subst esNil
  have notGate : ¬ Control.GateInstruction u := by
    intro gate
    obtain ⟨loc, located, _⟩ := gate.location
    rw [ripU] at located
    simp [Control.locate, notReached, guard, bind, Option.bind, Alternative.failure] at located
  have liveU : Control.LiveCrypto (h ++ [⟨s, .run i, u, []⟩]) u :=
    (invU.endpoint.refined.machine.control selU).resolve_left notGate
  obtain ⟨preC, callC, suffixC, imC, retC, histC, issuedC, cCert, edgesC, noRetC, rC, nC, pathC, liveC⟩ := liveU
  have sufEmpty : suffixC = [] := Classical.byContradiction fun nonEmpty => by
    have lastEdge : ⟨s, .run i, u, []⟩ ∈ suffixC := by
      cases hs : suffixC.reverse with
      | nil => exact (nonEmpty (List.reverse_eq_nil_iff.mp hs)).elim
      | cons last rest =>
        have eqSuf : suffixC = rest.reverse ++ [last] := by simpa using congrArg List.reverse hs
        rw [eqSuf] at histC
        have eqLast : last = ⟨s, .run i, u, []⟩ := by
          have h1 : h ++ [⟨s, .run i, u, []⟩] = (preC ++ callC :: rest.reverse) ++ [last] := by
            simpa [List.append_assoc] using histC
          exact (List.append_singleton_inj.mp h1).2.symm
        rw [eqSuf, eqLast]; simp
    have res := CryptoBridge.interval cCert.cert
      (I := fun k => (∃ r', cCert.live r' k) ∨ (k.external.current = some pid1 ∧ k.RIP = cCert.boundary.rip ∧ k.regValue .rsp = cCert.boundary.rsp))
      (fun l => .inl ⟨_, l⟩) (fun d => .inr ⟨let ⟨ref, _⟩ := d.user; ref.selected, d.pc, d.sp⟩)
      cCert.path cCert.entry edgesC
    rcases res with ⟨allAt, _⟩ | ⟨preI, postI, wI, eqI, trI, doneI, _⟩
    · have atE := allAt ⟨s, .run i, u, []⟩ lastEdge
      rcases atE.1 with ⟨rBefore, liveBefore⟩ | ⟨_, ripB, spB⟩
      · obtain ⟨bytes, site, _⟩ := cCert.formBytes (cCert.cert.covered liveBefore active.1)
        have ipEq : rBefore.RIP = s.RIP := (cCert.active liveBefore active.1).1.rip
        rw [ipEq, atPC] at site
        obtain ⟨idx, bnd, eqn, _, _⟩ := site
        cases imC with
        | p256 =>
          change callPC.toNat = 0x100000 + idx at eqn
          have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
          change idx < CryptoBridge.p256Text.lengths.size at bnd; omega
        | aesGcm =>
          change callPC.toNat = 0x30000000 + idx at eqn; omega
        | hkdf =>
          change callPC.toNat = 0x20000000 + idx at eqn; omega
      · have prevOrStart : s = callC.after ∨ ∃ prev ∈ suffixC, prev.after = s := by
          have go {a xs b} (tr : CryptoBridge.Edges pid1 (fun _ _ _ => True) a xs b)
              {x} (mem : x ∈ xs) : x.before = a ∨ ∃ prev ∈ xs, prev.after = x.before := by
            induction tr with
            | nil => cases mem
            | @cons k d v e' tail b' st al rest ih =>
              rcases List.mem_cons.mp mem with rfl | later
              · exact .inl rfl
              · rcases ih later with eqV | ⟨pr, hp, eqP⟩
                · exact .inr ⟨⟨k, d, v, e'⟩, List.mem_cons_self, eqV.symm⟩
                · exact .inr ⟨pr, List.mem_cons_of_mem _ hp, eqP⟩
          exact go edgesC lastEdge
        rcases prevOrStart with eqStart | ⟨prev, memPrev, eqPrev⟩
        · exact cCert.inside cCert.entry (eqStart ▸ active.1) ⟨eqStart ▸ ripB, eqStart ▸ spB⟩
        · exact noRetC prev memPrev (eqPrev ▸ active.1) ⟨eqPrev ▸ ripB, eqPrev ▸ spB⟩
    · have doneSel : wI.external.current = some pid1 := let ⟨ref, _⟩ := doneI.user; ref.selected
      have preNonEmpty : preI ≠ [] := by
        intro empty; subst empty; cases trI
        exact cCert.inside cCert.entry doneSel ⟨doneI.pc, doneI.sp⟩
      cases hr : preI.reverse with
      | nil => exact (preNonEmpty (List.reverse_eq_nil_iff.mp hr)).elim
      | cons lastP initP =>
        have eqPre : preI = initP.reverse ++ [lastP] := by simpa using congrArg List.reverse hr
        have memLast : lastP ∈ suffixC := by rw [eqI, eqPre]; simp
        have eqAfter : lastP.after = wI := by
          have go {a xs b} (tr : CryptoBridge.Edges pid1 (fun _ _ _ => True) a xs b)
              {init : List Edge} {last : Edge} (eq : xs = init ++ [last]) : last.after = b := by
            induction tr generalizing init with
            | nil => simp at eq
            | @cons k d v e' tail b' st al rest ih =>
              cases init with
              | nil => simp at eq; rcases eq with ⟨rfl, rfl⟩; cases rest; rfl
              | cons _ init' => simp at eq; exact ih eq.2
          exact go trI eqPre
        exact noRetC lastP memLast (eqAfter ▸ doneSel) ⟨eqAfter ▸ doneI.pc, eqAfter ▸ doneI.sp⟩
  subst sufEmpty
  have eqCall : callC = ⟨s, .run i, u, []⟩ := (List.append_singleton_inj.mp histC).2.symm
  subst eqCall
  have eqRet : retC = retPC := by
    have hmem := issuedC.call
    dsimp only at hmem
    rw [atPC] at hmem
    exact retUnique _ hmem rfl
  subst eqRet
  have eqIm : imC = im := by
    obtain ⟨w', hwText, hwEntry⟩ := issuedC.image
    dsimp only at hwEntry; rw [ripU, wEntry] at hwEntry
    have hwEq : w' = w := by
      cases w' <;> cases w <;> first | rfl | (exfalso; revert hwEntry; decide +kernel)
    subst hwEq
    have hbase := congrArg (·.base) (hwText.symm.trans wImage)
    cases imC <;> cases im <;> first | rfl | (exfalso; revert hbase; decide +kernel)
  subst eqIm
  exact ⟨rfl, selU, ripU, spU, kp, ext, stkEq, issuedC, cCert, rC, nC, pathC, liveC⟩

private theorem crypto_site_not_reached' {im : CryptoImage} {pc : Nat} {bytes : List UInt8}
    (site : im.text.Site pc bytes) : ReleasePC.reached pc = false := by
  cases h : ReleasePC.reached pc with
  | false => rfl
  | true =>
    exfalso
    have bnds := reached_bounds h
    obtain ⟨i, bound, eqn, _, _⟩ := site
    cases im with
    | p256 =>
      change pc = 0x100000 + i at eqn
      change i < CryptoBridge.p256Text.lengths.size at bound
      have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
      omega
    | aesGcm => change pc = 0x30000000 + i at eqn; omega
    | hkdf => change pc = 0x20000000 + i at eqn; omega

expose_eqn ProvableZdr.Gate.Contracts.CallSetup.CallStack ProvableZdr.Gate.Proof.CallSetup.returnsToCaller as load_returnsToCaller_eq

/-- Byte preservation outside `c.wrapper.writeFootprint` on one `LiveCrypto` step. -/
theorem crypto_frame_gateByte {im : CryptoImage} {callE : Edge} {retPC : Nat}
    {c : CertifiedInvocation im callE retPC} {r s i u}
    (live : c.live r s) (ord : Ordinary pid1 s i u) (solo : Solo pid1 s)
    {a : Nat} (hi : a < LinuxUserProofs.Memory.userLimit)
    (out : ¬ c.wrapper.writeFootprint (im.output callE.after)
      (callE.after.regValue .rsp).toNat (callE.before.regValue .rsp).toNat a) :
    Control.gateByte u a = Control.gateByte s a := by
  have frame := c.ownFrame live ord
  obtain ⟨ref, _⟩ := (c.active live solo.current).2
  have ht : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have hsp : s.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have hcurS : LinuxUserProofs.Memory.space s.external = ref.space := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, solo.current, ht, hsp]
  have htab : u.external = { s.external with backing := u.external.backing } := frame.tables
  have htkEq : u.external.tasks = s.external.tasks := by rw [htab]
  have hspEq : u.external.spaces = s.external.spaces := by rw [htab]
  have hcurEq : u.external.current = s.external.current := by rw [htab]
  have htU : u.external.task? pid1 = some ref.task := by
    simpa only [KernelData.task?, htkEq] using ht
  have hspU : u.external.space? ref.task.space = some ref.space := by
    simpa only [KernelData.space?, hspEq] using hsp
  have hcurU : LinuxUserProofs.Memory.space u.external = ref.space := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, hcurEq, solo.current, htU, hspU]
  have hbt := frame.bytes (BitVec.ofNat 64 a) (by
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold LinuxUserProofs.Memory.userLimit at hi; omega)])
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold LinuxUserProofs.Memory.userLimit at hi; omega),
      hcurU, hcurS] at hbt
  unfold Control.gateByte
  simp only [htU, hspU, ht, hsp, bind, Option.bind]
  split
  · unfold AddressSpace.readByte?
    cases hres : ref.space.resolve a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨mp, pg, off⟩
      simp only [LinuxUserProofs.Memory.byte, LinuxUserProofs.Memory.location, hres,
        Option.map_some] at hbt
      simp only [bind, Option.bind, hbt]
  · rfl

/-- One step inside a `LiveCrypto` invocation: either stays inside (advancing `Path` & `live`,
preserving `callStack`, `nsmRequests`, `Solo`, and every `gateByte` outside `writeFootprint`)
OR finishes the invocation at `u.RIP = retPC`, `u.regValue .rsp = callE.before.regValue .rsp`,
popping `callStack`, preserving all 6 SysV callee-saved registers, and giving `returned` + `insideU`
for `Crypto.AtCall.resultOfHistory`. -/
theorem crypto_live_step {im : CryptoImage} {callE : Edge} {retPC : Nat}
    {h s i u es} (step : Engine.step P s (.run i) = .next u es)
    (solo : Solo pid1 s) (sel : Control.selected s)
    (retReached : ReleasePC.reached retPC = true)
    (callAfterSel : callE.after.external.current = some pid1)
    {c : CertifiedInvocation im callE retPC} {r : RamState} {n : Nat}
    (path : LinuxUserProofs.Bridge.Path c.boundary n r c.final)
    (live : c.live r s)
    {postHist : List Edge}
    (inside : ∀ edge ∈ postHist, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = retPC ∧
      reg edge.before .rsp = reg callE.before .rsp)) :
    es = [] ∧ Solo pid1 u ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
    (∀ a < LinuxUserProofs.Memory.userLimit,
      ¬ c.wrapper.writeFootprint (im.output callE.after)
          (callE.after.regValue .rsp).toNat (callE.before.regValue .rsp).toNat a →
      Control.gateByte u a = Control.gateByte s a) ∧
    (∀ edge ∈ postHist ++ [⟨s, .run i, u, es⟩], ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = retPC ∧
      reg edge.before .rsp = reg callE.before .rsp)) ∧
    ((∃ r' n', LinuxUserProofs.Bridge.Path c.boundary n' r' c.final ∧ c.live r' u ∧
        callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h) ∨
     (u.RIP.toNat = retPC ∧ u.regValue .rsp = callE.before.regValue .rsp ∧
      ParentUser u ∧
      (∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue g = callE.after.regValue g) ∧
      callStack (h ++ [⟨s, .run i, u, es⟩]) = (callStack h).tail)) := by
  have form := c.cert.covered live solo.current
  have sNotReached : ReleasePC.reached s.RIP.toNat = false := by
    obtain ⟨_, site, _⟩ := c.formBytes form
    exact crypto_site_not_reached' ((c.active live solo.current).1.rip ▸ site)
  have sNotStop : (s.RIP.toNat == 0x400083) = false := by
    cases hst : (s.RIP.toNat == 0x400083)
    · rfl
    · have eq : s.RIP.toNat = 0x400083 := beq_iff_eq.mp hst
      rw [eq] at sNotReached
      exact nomatch ((by decide +kernel : ReleasePC.reached 0x400083 = true).symm.trans sNotReached)
  have sNotCall : gateCallLength s.RIP.toNat = none := by
    simp [gateCallLength, sNotReached, guard, Alternative.failure]
  have notAtRetS : ¬ (ParentUser s ∧ s.RIP.toNat = retPC ∧ reg s .rsp = reg callE.before .rsp) := by
    rintro ⟨_, hrip, hrsp⟩
    apply c.inside live solo.current
    exact ⟨BitVec.toNat_inj.mp (hrip.trans c.returnPC.symm),
      (BitVec.toNat_inj.mp hrsp).trans c.returnSP.symm⟩
  cases path with
  | next first rest =>
    obtain ⟨v, ord, nextLive⟩ := c.cert.advance live solo.current form first i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have htab := (c.ownFrame live ord).tables
    have soloU := solo.of_tables htab
    have uNotReached : ReleasePC.reached u.RIP.toNat = false := by
      obtain ⟨_, site, _⟩ := c.formBytes (c.cert.covered nextLive soloU.current)
      exact crypto_site_not_reached' ((c.active nextLive soloU.current).1.rip ▸ site)
    have keep : stackChange ⟨s, .run i, u, []⟩ = .keep := by
      classical
      unfold stackChange; dsimp only
      rw [if_pos ⟨sel, ord⟩, sNotStop, if_neg Bool.false_ne_true, sNotCall]; dsimp only
      rw [load_returnsToCaller_eq, sNotReached, if_neg Bool.false_ne_true, uNotReached]; rfl
    refine ⟨rfl, soloU, htab.project (fun k : KernelData => k.drivers.nsmRequests) (fun _ _ => rfl),
      fun a ha hout => crypto_frame_gateByte live ord solo ha hout, ?_,
      .inl ⟨_, _, rest, nextLive, by rw [callStack_snoc, keep]; rfl⟩⟩
    intro edge hm
    rcases List.mem_append.mp hm with old | last
    · exact inside edge old
    · exact List.mem_singleton.mp last ▸ notAtRetS
  | last lastStep =>
    obtain ⟨v, ord, done⟩ := c.cert.finish live solo.current form lastStep i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have htab := (c.ownFrame live ord).tables
    have soloU := solo.of_tables htab
    have selU : Control.selected u := by
      obtain ⟨t, ht, hu⟩ := soloU.user
      exact ⟨soloU.current, by simp [ht, hu, Task.Phase.isUser]⟩
    have ripU : u.RIP.toNat = retPC := (congrArg BitVec.toNat done.pc).trans c.returnPC
    have rspU : u.regValue .rsp = callE.before.regValue .rsp := done.sp.trans c.returnSP
    have uReached : ReleasePC.reached u.RIP.toNat = true := ripU ▸ retReached
    have pop : stackChange ⟨s, .run i, u, []⟩ = .pop := by
      classical
      unfold stackChange; dsimp only
      rw [if_pos ⟨sel, ord⟩, sNotStop, if_neg Bool.false_ne_true, sNotCall]; dsimp only
      rw [load_returnsToCaller_eq, sNotReached, if_neg Bool.false_ne_true, uReached]; rfl
    have regKeep : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
        u.regValue g = callE.after.regValue g := fun g hg => by
      have h1 : c.final.GPR = u.GPR := done.regs
      have h2 : c.ram.GPR = callE.after.GPR := (c.active c.entry callAfterSel).1.regs
      have h3 : c.final.regValue g = c.ram.regValue g := c.calleeSaved g hg
      simp only [X86.State.regValue, h1, h2] at h3; exact h3
    refine ⟨rfl, soloU, htab.project (fun k : KernelData => k.drivers.nsmRequests) (fun _ _ => rfl),
      fun a ha hout => crypto_frame_gateByte live ord solo ha hout, ?_,
      .inr ⟨ripU, rspU, selU, regKeep, by rw [callStack_snoc, pop]; cases callStack h <;> rfl⟩⟩
    intro edge hm
    rcases List.mem_append.mp hm with old | last
    · exact inside edge old
    · exact List.mem_singleton.mp last ▸ notAtRetS

/-! ### HPKE size and round-trip helpers -/

theorem sec1_reencode_eq {enc : ByteArray} {pt : Standards.SECG.ECC.Curve.Point}
    (size : enc.size = 65) (tag : enc.data[0]? = some 4)
    (ok : Standards.SECG.ECC.Points.decodePublicKey Hpke.domain (fun _ => none) enc = some pt) :
    Standards.SECG.ECC.Points.encodePoint Hpke.domain false pt = enc := by
  let left := enc.extract 1 33
  let right := enc.extract 33 65
  let q := Standards.SECG.ECC.Curve.Point.affine
    (Standards.SECG.ECC.Encoding.octetsToNat left) (Standards.SECG.ECC.Encoding.octetsToNat right)
  have width : (Hpke.domain.p.log2 + 8) / 8 = 32 := by decide +kernel
  have single : (enc == (⟨#[0]⟩ : ByteArray)) = false := by
    apply beq_eq_false_iff_ne.mpr; rintro rfl; contradiction
  have positive : 0 < enc.data.size := by change 0 < enc.size; omega
  have first : enc[0]'positive = 4 := by
    rw [Array.getElem?_eq_getElem positive] at tag; exact Option.some.inj tag
  have atZero : enc.data[0]'positive = 4 := first
  have raw : Standards.SECG.ECC.Points.decodePoint Hpke.domain (fun _ => none) enc =
      (if Standards.SECG.ECC.Curve.onCurve Hpke.domain q then some q else none) := by
    simp [Standards.SECG.ECC.Points.decodePoint, single, size, width, atZero, q, left, right]
  have cofactor : (Hpke.domain.h == 1) = true := by decide
  have same : pt = q := by
    by_cases onPoint : Standards.SECG.ECC.Curve.onCurve Hpke.domain q
    · simpa [Standards.SECG.ECC.Points.decodePublicKey, raw, onPoint, q, cofactor] using ok.symm
    · simp [Standards.SECG.ECC.Points.decodePublicKey, raw, onPoint] at ok
  rw [same]
  have xy (b : ByteArray) (len : b.size = 32) :
      Standards.SECG.ECC.Encoding.natToOctets 32 (Standards.SECG.ECC.Encoding.octetsToNat b) = b := by
    simpa only [len] using P256.Proofs.SecretKeyFromBytes.Encoding.natToOctets_octetsToNat b
  have xpos : left.size = 32 := by simp [left, ByteArray.size_extract, size]
  have ypos : right.size = 32 := by simp [right, ByteArray.size_extract, size]
  have head : enc.extract 0 1 = ⟨#[4]⟩ := by
    rw [ByteArray.extract_add_one (show 0 + 1 ≤ enc.size by omega), first]; rfl
  change (⟨#[4]⟩ : ByteArray) ++
    Standards.SECG.ECC.Encoding.natToOctets _ (Standards.SECG.ECC.Encoding.octetsToNat left) ++
    Standards.SECG.ECC.Encoding.natToOctets _ (Standards.SECG.ECC.Encoding.octetsToNat right) = enc
  rw [width, xy left xpos, xy right ypos, ← head]
  calc
    _ = enc.extract 0 65 := by
      unfold left right
      rw [ByteArray.extract_append_extract]
      change enc.extract 0 33 ++ enc.extract 33 65 = enc.extract 0 65
      exact ByteArray.extract_append_extract
    _ = enc := by rw [← size, ByteArray.extract_zero_size]

theorem be12_xor_zero {bn : ByteArray} (h : bn.size = 12) :
    Hpke.be 12 (Hpke.fromBE bn ^^^ 0) = bn := by
  rw [Nat.xor_zero]
  simpa only [h] using P256.Proofs.SecretKeyFromBytes.Encoding.natToOctets_octetsToNat bn

theorem dh_size_32 {sk pk dh : ByteArray} (h : Hpke.dh sk pk = some dh) : dh.size = 32 := by
  unfold Hpke.dh Standards.SECG.ECC.Keys.sharedSecret at h
  simp only [guard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, peer, _, d, _, hmul⟩ := h
  split at hmul
  · cases hmul
  · cases hmul
    have hw : (Hpke.domain.p.log2 + 8) / 8 = 32 := by decide +kernel
    rw [hw]
    exact P256.Proofs.SecretKeyFromBytes.Encoding.natToOctets_size 32 _

private theorem sha256_hashBytes_size (M : ByteArray) :
    (Standards.NIST.SHA2.SHA256.hashBytes M).size = 32 := by
  unfold Standards.NIST.SHA2.SHA256.hashBytes
  exact (Standards.NIST.SHA2.SHA256 (Standards.NIST.SHA2.bytesToBits M)).bytes.size_toArray

theorem labeledExtract_size_32 (id salt : ByteArray) (label : String) (ikm : ByteArray) :
    (Hpke.labeledExtract id salt label ikm).size = 32 := by
  unfold Hpke.labeledExtract Standards.RFC.HKDF.extract Standards.RFC.HMAC.hmac
  exact sha256_hashBytes_size _

private theorem expand_loop_one (f : ByteArray → Nat → ByteArray) :
    (Id.run do
      let mut T := ByteArray.empty
      let mut previous := ByteArray.empty
      for i in [1:2] do
        previous := f previous i
        T := T ++ previous
      return T) = f ByteArray.empty 1 := by
  simp [Id.run, forIn, ByteArray.empty_append]; rfl

theorem labeledExpand_size_le32 {id prk : ByteArray} {label : String} {info bs : ByteArray} {len : Nat}
    (hpos : 0 < len) (hle : len ≤ 32)
    (h : Hpke.labeledExpand id prk label info len = some bs) : bs.size = len := by
  unfold Hpke.labeledExpand Standards.RFC.HKDF.expand at h
  have hlt : ¬ len > 255 * Standards.RFC.HKDF.Hash.sha256.hashLen := by
    change ¬ len > 255 * 32; omega
  rw [if_neg hlt] at h
  have hN : (len + Standards.RFC.HKDF.Hash.sha256.hashLen - 1) / Standards.RFC.HKDF.Hash.sha256.hashLen = 1 := by
    change (len + 32 - 1) / 32 = 1; omega
  rw [hN] at h
  cases h
  let f : ByteArray → Nat → ByteArray := fun prev i =>
    Standards.RFC.HMAC.hmac Standards.RFC.HKDF.Hash.sha256.hash
      Standards.RFC.HKDF.Hash.sha256.blockBytes prk
      (prev ++ (Hpke.be 2 len ++ "HPKE-v1".toUTF8 ++ id ++ label.toUTF8 ++ info) ++ ⟨#[UInt8.ofNat i]⟩)
  have hloop : (Id.run do
      let mut T := ByteArray.empty
      let mut previous := ByteArray.empty
      for i in [1:1 + 1] do
        previous := f previous i
        T := T ++ previous
      return T) = f ByteArray.empty 1 := expand_loop_one f
  change ((Id.run do
      let mut T := ByteArray.empty
      let mut previous := ByteArray.empty
      for i in [1:1 + 1] do
        previous := f previous i
        T := T ++ previous
      return T).extract 0 len).size = len
  rw [hloop]
  have hsz : (f ByteArray.empty 1).size = 32 := by
    unfold f Standards.RFC.HMAC.hmac
    exact sha256_hashBytes_size _
  simp only [ByteArray.size_extract, hsz, Nat.sub_zero]
  omega

end ProvableZdr.Gate.Proof.Receive
