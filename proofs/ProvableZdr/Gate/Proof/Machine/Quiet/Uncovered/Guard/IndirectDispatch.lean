import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Writable
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Reach
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DispatchGuards
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.RbxAfter
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.LoadRows
import ProvableZdr.Gate.Contracts.CallSetup.IndirectTable
import ProvableZdr.Gate.Census.SwitchBounds
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.PhaseStack
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DispatchFields

/-! # Indirect calls and jumps, and the dispatcher cut values

The 22 indirect calls (`GoesTo`) and jump-table jumps, and `DispatcherFrame` at the six cut PCs. One statement per function of `Guard.indirectResidue`; the module owns nothing else.

* Jump tables (`0x400bd7`, `0x400c02`, `0x400d21`, `0x4011c0`, `0x405ef2`): the index bound at the
  JMP comes from the switch guard one step back (`switch_prev`, `Census.switchGuardedCtx_of_guard_step`);
  the table entry is in the read-only segment `[0x407000, 0x407318)`, which the successor still
  maps with the image's bytes (`rodata_readable`, `rodata_word`), and every entry is a gate PC.
* `call [rip+d]` (13 in `f_4011a0`, one each in `f_4063b0` and `f_406520`): the slot is one of the
  three read-only words `0x4072e8`, `0x4072f0`, `0x4072f8` (memcpy, `f_406720`, memset); the push
  is a gate-BSS store below the stack-pointer interval of the CALL.
* `call r12` (`0x40342c`, `0x403444`): needs R12 = `f_4067f0` at the CALL (`guard_40342c`,
  `guard_403444`, open). -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Census CallSetup

/-! ## The read-only data segment at a successor -/

section Rodata

private def rodataSeg : Loader.LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩

private theorem rodataSeg_mem : rodataSeg ∈ Qemu.image.loads :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- PID 1's read-only data pages give the lift's data-read permission. -/
theorem rodata_readable {h s} (images : Control.ImageLayout h s)
    (current : s.external.current = some pid1) (t : Task) (found : s.external.task? pid1 = some t)
    (a : BitVec 64) (n : Nat) (lo : 0x407000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x407318) :
    Readable s.external a n := by
  refine ⟨by change a.toNat + n ≤ 2^47; omega, ?_⟩
  intro j lt
  have bound : a.toNat + j - 0x407000 < rodataSeg.memsz := by change _ < 0x318; omega
  obtain ⟨space, m, bp, vm, page, backing, perm, _⟩ := images.segment rodataSeg_mem bound
  have active : LinuxUserProofs.Memory.space s.external = space := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, current,
      found, images.taskSpace t found, vm]
  have addr : rodataSeg.vaddr + (a.toNat + j - 0x407000) = a.toNat + j := by
    change 0x407000 + _ = _; omega
  refine ⟨m, by simpa only [active, addr] using page, ?_⟩
  change m.pagePermissions.allows .read = true
  cases kind : m.kind <;> cases state : m.fileState <;>
    simp [AddressSpace.Mapping.pagePermissions, backing, kind, state, perm, rodataSeg,
      AddressSpace.Permissions.allows, Loader.LoadSegment.permissions, Loader.PF_R, Loader.PF_W,
      Loader.PF_X]

private theorem rodata_byte {h s} (images : Control.ImageLayout h s)
    (current : s.external.current = some pid1) (t : Task) (found : s.external.task? pid1 = some t)
    (offset j : Nat) (bound : offset + j < 0x318) :
    memByte s.external (BitVec.ofNat 64 (0x407000+offset) + BitVec.ofNat 64 j) =
      Qemu.image.byte (0x2a000+offset+j) := by
  obtain ⟨sp,m,p,vm,atAddr,back,perm,_,read⟩ := images.segment rodataSeg_mem (off := offset+j) bound
  have lit := read (by decide) bound
  have currentSpace : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,KernelData.currentTask?,current,found,images.taskSpace t found,vm]
  have address : (BitVec.ofNat 64 (0x407000+offset) + BitVec.ofNat 64 j).toNat =
      rodataSeg.vaddr + (offset+j) := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    change ((0x407000 + offset) % 2^64 + j % 2^64) % 2^64 = 0x407000 + (offset+j)
    omega
  have low : (BitVec.ofNat 64 (0x407000+offset) + BitVec.ofNat 64 j).toNat <
      LinuxUserProofs.Memory.userLimit := by
    rw [address]; change 0x407000+(offset+j) < 2^47; omega
  have canRead : m.permissions.allows .read = true := by rw [perm]; decide
  simp only [memByte,LinuxUserProofs.Memory.physicalRead_of_lt _ _ low,Option.getD_some,
    Machine.Platform.readByte,currentSpace,address]
  simp only [AddressSpace.readByte?,AddressSpace.resolve,atAddr,back,canRead,Option.map_some,
    ↓reduceIte,bind,Option.bind] at lit
  change sp.readByte s.external.backing (rodataSeg.vaddr+(offset+j)) = _
  simp only [AddressSpace.readByte,AddressSpace.resolve,atAddr,back,Option.bind_some,Option.map_some]
  simpa only [rodataSeg,Nat.add_assoc] using Option.some.inj lit

/-- An eight-byte word of the read-only data segment is the image's (`CallSetup.rodataTarget`). -/
theorem rodata_word {h s} (images : Control.ImageLayout h s)
    (current : s.external.current = some pid1) (t : Task) (found : s.external.task? pid1 = some t)
    (offset : Nat) (room : offset + 8 ≤ 0x318) :
    memLoad s.external (BitVec.ofNat 64 (0x407000+offset)) 64 = rodataTarget offset := by
  have bytes (j : Nat) (hj : j < 8) := rodata_byte images current t found offset j (by omega)
  simp (disch := decide) only [memLoad,rodataTarget,show 64 / 8 = 8 from rfl,
    show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,List.foldl_cons,List.foldl_nil,bytes]

end Rodata

/-! ## Facts at a framed attempt state of the successor -/

namespace RunAfter

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

private theorem task (r : RunAfter h s w i u) : ∃ t, u.external.task? pid1 = some t := by
  cases e : u.external.task? pid1 with
  | none =>
    have live := r.after.2
    rw [e] at live
    exact (Bool.noConfusion live)
  | some t => exact ⟨_, rfl⟩

/-- The read-only data segment is readable at every framed attempt state of the successor. -/
theorem rodataRead (r : RunAfter h s w i u) {t : KernelState} (frame : Control.GuardFrame t u)
    (j : StepInputs) {a : BitVec 64} {n : Nat} (lo : 0x407000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x407318) :
    Readable (attemptState t j.bits).external a n := by
  obtain ⟨layout, _⟩ := parent_run_layout r.inv r.src r.target r.on.1 r.step
  obtain ⟨task, found⟩ := r.task
  exact (frame.readable a n).2 (rodata_readable layout r.after.1 task found a n lo hi)

/-- A word of the read-only data segment at every framed attempt state of the successor. -/
theorem rodataLoad (r : RunAfter h s w i u) {t : KernelState} (frame : Control.GuardFrame t u)
    (j : StepInputs) (offset : Nat) (room : offset + 8 ≤ 0x318) :
    memLoad (attemptState t j.bits).external (BitVec.ofNat 64 (0x407000+offset)) 64 =
      rodataTarget offset := by
  obtain ⟨layout, _⟩ := parent_run_layout r.inv r.src r.target r.on.1 r.step
  obtain ⟨task, found⟩ := r.task
  have same := frame.obs.read_mem (n := 64) (BitVec.ofNat 64 (0x407000+offset))
  change memLoad t.external _ 64 = memLoad u.external _ 64 at same
  change memLoad t.external _ 64 = _
  rw [same]
  exact rodata_word layout r.after.1 task found offset room

end RunAfter

/-! ## The switch guard one step back -/

/-- A CALL row's continuation is not inside a switch guard sequence. -/
def contOutside (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .ord (.callPush n) _ => !switchInteriorPCs.contains (p.1.toNat + n)
  | _ => true

set_option maxRecDepth 65536 in
theorem allEntries_contOutside : All.allEntries.all contOutside = true := by decide +kernel

private theorem not_interior {n : Nat} (h : (!switchInteriorPCs.contains n) = true) :
    n ∉ switchInteriorPCs := by
  intro m
  simp at h
  exact h m

/-- Only the switch guard sources step into a switch guard sequence. -/
theorem switch_prev {h s w i u} (r : RunAfter h s w i u) (interior : u.RIP.toNat ∈ switchInteriorPCs) :
    s.RIP.toNat ∈ switchGuardPCs := by
  apply Classical.byContradiction
  intro out
  have off : switchGuardPCs.contains s.RIP.toNat = false := by
    cases c : switchGuardPCs.contains s.RIP.toNat with
    | false => rfl
    | true => exact (out (List.contains_iff_mem.mp c)).elim
  have pcS := Census.gate_reached_of_gateInstruction r.gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached pcS
  have spec := specFn r.inv r.on rfl r.step
  have ok := List.all_eq_true.mp FrameTable.allEntries_notSwitchInterior _ mem
  simp only [FrameTable.entryNotSwitchInterior, off, Bool.false_eq_true, ↓reduceIte] at ok
  apply (show u.RIP.toNat ∉ switchInteriorPCs from ?_) interior
  cases kind with
  | sys =>
    obtain ⟨_, _, _, _, issued, _⟩ := spec
    exact (r.ordinary issued.site).elim
  | ord se np =>
    obtain ⟨_, _, next⟩ := spec
    cases np with
    | fall n =>
      rw [next.1]
      exact not_interior ok
    | branch t fo =>
      obtain ⟨_, _, _, _, dest⟩ := next
      cases fo with
      | none =>
        rcases dest with d | ⟨_, bad, _⟩
        · rw [d]; exact not_interior ok
        · cases bad
      | some fl =>
        simp only [Bool.and_eq_true] at ok
        rcases dest with d | ⟨_, same, d, _⟩
        · rw [d]; exact not_interior ok.1
        · cases same
          rw [d]; exact not_interior ok.2
    | callDirect t =>
      rw [next.1]; exact not_interior ok
    | callIndirect t =>
      rw [next.1]; exact not_interior ok
    | rep fl =>
      simp only [Bool.and_eq_true] at ok
      rcases next.2.2.2 with d | d
      · rw [d]; exact not_interior ok.1
      · rw [d]; exact not_interior ok.2
    | switch j =>
      obtain ⟨hripJ, hbound⟩ := next
      have hlt := r.src.extra.stack.toSS.switch.bound r.on j hripJ
      rw [(hbound hlt).1]
      exact not_interior (List.all_eq_true.mp ok _ (List.mem_range.mpr hlt))
    | ret =>
      have frOk := List.all_eq_true.mp FrameTable.allEntries_frameOk _ mem
      simp only [FrameTable.entryFrameOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at frOk
      have good : FrameTable.frameOf s.RIP.toNat = .rel 0 .main ∨
          FrameTable.frameOf s.RIP.toNat = .rel 0 .shared ∨
          FrameTable.frameOf s.RIP.toNat = .phaseEpi 0 := by
        rcases frOk.2 with (m | sh) | ⟨_, e⟩
        · exact .inl m
        · exact .inr (.inl sh)
        · exact .inr (.inr e)
      have shownS := Control.activeContext r.on.1 r.on.2
      obtain ⟨f, tail, hcs, hrsp, _⟩ :=
        Sub.Pid1Stack.ret_top (r.src.extra.stack.toSS.visible _ shownS) good
      have hrsp' : stackPtr s = f.slot := hrsp
      have member : f ∈ callStack h := hcs ▸ List.mem_cons_self
      have top : stackTop s = f.continuation :=
        (r.src.extra.liveFrames f member).stackTop_eq r.on hrsp'
      rw [next.2.trans top]
      obtain ⟨np', row⟩ := Sub.Pid1Stack.frame_row r.inv member
      obtain ⟨_, _, _, cont⟩ := Sub.Kept.frame_fn r.inv member
      have outside := List.all_eq_true.mp allEntries_contOutside _ row
      simp only [contOutside] at outside
      rw [cont]
      exact not_interior outside

/-- The jump-table index bound at a jump-table JMP successor. -/
theorem RunAfter.tableBound {h s w i u} (r : RunAfter h s w i u) (j : GateJumpTable)
    (at_ : u.RIP = j.pc) : (j.index u).toNat < j.count := by
  have interior : u.RIP.toNat ∈ switchInteriorPCs := by rw [at_]; cases j <;> decide
  have guardPC := switch_prev r interior
  have before := r.src.extra.stack.toSS.switch _ (Control.activeContext r.on.1 r.on.2)
  have ctx := switchGuardedCtx_of_guard_step r.inv.endpoint.refined.machine r.on before guardPC r.step
  have shown := Control.activeContext r.after.1 r.after.2
  exact SwitchGuarded.bound (fun c found => by cases Option.some.inj (shown.symm.trans found); exact ctx)
    r.after j at_

/-! ## Operand shapes -/

private theorem table_targets : ∀ j : GateJumpTable, j.offset + 8 * j.count ≤ 0x318 ∧
    ∀ k < j.count, (rodataTarget (j.offset + 8 * k)).toNat < LinuxUserProofs.Memory.userLimit := by
  intro j; cases j <;> decide +kernel

/-- `jmp [8*index + table]` at a gate jump table, its entry readable and a gate PC. -/
theorem tableJmp_guard {st : KernelState} {p : BitVec 64} {len : Nat} {ix : BitVec 4} {base : BitVec 32}
    (j : GateJumpTable) (hrip : st.RIP = p)
    (reg : AddrMode.reg64 ix st = j.index st)
    (hbase : BitVec.signExtend 64 base = BitVec.ofNat 64 (0x407000 + j.offset))
    (bound : (j.index st).toNat < j.count)
    (R : ∀ (a : BitVec 64) (n : Nat), 0x407000 ≤ a.toNat → a.toNat + n ≤ 0x407318 →
      Readable st.external a n)
    (W : ∀ off, off + 8 ≤ 0x318 →
      memLoad st.external (BitVec.ofNat 64 (0x407000 + off)) 64 = rodataTarget off) :
    X86Proofs.Lift.Guard Img.code (ForAllInputs (DataJmpMemPre p len (.abs (some ix) 3 base)))
      (jmpM64Effect p len (.abs (some ix) 3 base)) st st.external := by
  obtain ⟨room, low⟩ := table_targets j
  have hoff : j.offset ≤ 0xa8 := by cases j <;> decide
  have addr : (AddrMode.abs (some ix) 3 base).addr st (p + BitVec.ofNat 64 len) =
      BitVec.ofNat 64 (0x407000 + (j.offset + 8 * (j.index st).toNat)) := by
    simp only [AddrMode.addr, reg, hbase]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    change ((j.index st).toNat * 8 % 2^64 + (0x407000 + j.offset) % 2^64) % 2^64 = _ % 2^64
    rw [Nat.mod_eq_of_lt (by omega : (j.index st).toNat * 8 < 2^64),
      Nat.mod_eq_of_lt (by omega : 0x407000 + j.offset < 2^64)]
    congr 1
    omega
  have word : (jmpM64Effect p len (.abs (some ix) 3 base) st).rip =
      rodataTarget (j.offset + 8 * (j.index st).toNat) := by
    change memLoad st.external ((AddrMode.abs (some ix) 3 base).addr st (p + BitVec.ofNat 64 len)) 64 = _
    rw [addr]
    exact W _ (by omega)
  refine ⟨fun tsc pfp => ⟨?_, ?_⟩, X86Proofs.Lift.WriteGuard.writesOk_of_noMem _ _ _ ?_⟩
  · refine (forAllInputs_dataLoadPre (addr := fun s => (AddrMode.abs (some ix) 3 base).addr s
      (p + BitVec.ofNat 64 len)) (len := 8) hrip).2 ?_ tsc pfp
    change Readable st.external ((AddrMode.abs (some ix) 3 base).addr st (p + BitVec.ofNat 64 len)) 8
    rw [addr]
    apply R
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · change (jmpM64Effect p len (.abs (some ix) 3 base) st).rip.toNat < LinuxUserProofs.Memory.userLimit
    rw [word]
    exact low _ bound
  · intro c mem x cover
    simp only [jmpM64Effect_components, List.mem_singleton] at mem
    subst mem
    exact cover

/-- `call [rip+d]` through a read-only slot holding `tgt`, the push into the gate BSS. -/
theorem memCall_guard {p : BitVec 64} {d : BitVec 32} {ret tgt : BitVec 64} {st : KernelState}
    (hrip : st.RIP = p) (slot : Nat)
    (addr : p + BitVec.ofNat 64 (callMemLen (AddrMode.rip d)) + BitVec.signExtend 64 d =
      BitVec.ofNat 64 (0x407000 + slot))
    (R : Readable st.external (BitVec.ofNat 64 (0x407000 + slot)) 8)
    (word : memLoad st.external (BitVec.ofNat 64 (0x407000 + slot)) 64 = tgt)
    (low : tgt.toNat < LinuxUserProofs.Memory.userLimit)
    (W : Writable Img.code st.external (pushAddr st) 8) :
    X86Proofs.Lift.Guard Img.code
      (X86Proofs.Lift.GoesTo (ForAllInputs (DataCallMemPre p (AddrMode.rip d)))
        (callEffect (callMemPtr p (AddrMode.rip d)) ret) tgt)
      (callEffect (callMemPtr p (AddrMode.rip d)) ret) st st.external := by
  have slotAddr : (AddrMode.rip d).addr st (p + BitVec.ofNat 64 (callMemLen (AddrMode.rip d))) =
      BitVec.ofNat 64 (0x407000 + slot) := by
    simp only [AddrMode.addr]; exact addr
  have ptr : callMemPtr p (AddrMode.rip d) st = tgt := by
    change memLoad st.external ((AddrMode.rip d).addr st
      (p + BitVec.ofNat 64 (callMemLen (AddrMode.rip d)))) 64 = tgt
    rw [slotAddr]; exact word
  refine ⟨⟨(forAllInputs_dataCallMemPre hrip).2 ⟨⟨⟨W.1, W.2.1⟩, ptr ▸ low⟩, slotAddr ▸ R⟩, ptr⟩, ?_⟩
  exact (writesOk_store_iff (by simp only [callEffect, pushEffect_components]; rfl)).2 W.2.2

/-- The eight bytes below the stack pointer of a CALL lie in the gate BSS. -/
theorem push_writable {pc : BitVec 64} {st : KernelState} (f : Facts pc st)
    (fits : decide (0x408008 ≤ (Sub.Pid1Stack.rspIn pc.toNat).1 ∧
      (Sub.Pid1Stack.rspIn pc.toNat).2 ≤ 0x554728) = true) :
    Writable Img.code st.external (pushAddr st) 8 := by
  have b := f.rsp
  have ok := of_decide_eq_true fits
  have e : (pushAddr st).toNat = (st.regValue .rsp).toNat - 8 := by
    change (st.regValue .rsp - 8).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  exact f.write (pushAddr st) 8 (by omega) (by omega)

/-- The jump-table JMP at `j.pc`. -/
private theorem tableAt {h s w i u} (r : RunAfter h s w i u) (j : GateJumpTable) (at_ : u.RIP = j.pc)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {p : BitVec 64} {len : Nat}
    {ix : BitVec 4} {base : BitVec 32} (hp : j.pc = p)
    (reg : ∀ st : KernelState, AddrMode.reg64 ix st = j.index st)
    (hbase : BitVec.signExtend 64 base = BitVec.ofNat 64 (0x407000 + j.offset)) :
    X86Proofs.Lift.Guard Img.code (ForAllInputs (DataJmpMemPre p len (.abs (some ix) 3 base)))
      (jmpM64Effect p len (.abs (some ix) 3 base)) (attemptState t k.bits)
      (attemptState t k.bits).external := by
  have bound := r.tableBound j at_
  have same : j.index (attemptState t k.bits) = j.index u := by
    cases j <;> exact frame.regValue _
  exact tableJmp_guard j (show t.RIP = p from (frame.rip.trans at_).trans hp) (reg _) hbase
    (same ▸ bound) (fun a n lo hi => r.rodataRead frame k lo hi) (fun off room => r.rodataLoad frame k off room)

private theorem loc_400bd7 : Control.locate 0x400bd7 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 39, 129, Img.Fn.f_400980.b39 Img.place_f_400980⟩ := by
  kernel_rfl
private theorem loc_400c02 : Control.locate 0x400c02 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 43, 136, Img.Fn.f_400980.b43 Img.place_f_400980⟩ := by
  kernel_rfl
private theorem loc_400d21 : Control.locate 0x400d21 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 72, 194, Img.Fn.f_400980.b72 Img.place_f_400980⟩ := by
  kernel_rfl
private theorem loc_4011c0 : Control.locate 0x4011c0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 1, 11, Img.Fn.f_4011a0.b1 Img.place_f_4011a0⟩ := by
  kernel_rfl
private theorem loc_405ef2 : Control.locate 0x405ef2 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 10, 36, Img.Fn.f_405e70.b10 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_400bd7 : ResidueGuard 0x400bd7 :=
  residue_at (p := 0x400bd7) rfl loc_400bd7 fun r rip t frame k => by
    residue_block Img.Fn.f_400980.b39
    exact tableAt r .mainOp rip frame k rfl (fun _ => rfl) (by decide)

theorem guard_400c02 : ResidueGuard 0x400c02 :=
  residue_at (p := 0x400c02) rfl loc_400c02 fun r rip t frame k => by
    residue_block Img.Fn.f_400980.b43
    exact tableAt r .mainTag rip frame k rfl (fun _ => rfl) (by decide)

theorem guard_400d21 : ResidueGuard 0x400d21 :=
  residue_at (p := 0x400d21) rfl loc_400d21 fun r rip t frame k => by
    residue_block Img.Fn.f_400980.b72
    exact tableAt r .mainPhase rip frame k rfl (fun _ => rfl) (by decide)

theorem guard_4011c0 : ResidueGuard 0x4011c0 :=
  residue_at (p := 0x4011c0) rfl loc_4011c0 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b1
    exact tableAt r .phase rip frame k rfl (fun _ => rfl) (by decide)

theorem guard_405ef2 : ResidueGuard 0x405ef2 :=
  residue_at (p := 0x405ef2) rfl loc_405ef2 fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b10
    exact tableAt r .panicFormat rip frame k rfl (fun _ => rfl) (by decide)

/-- `call [rip+d]` at `p` through the read-only slot `0x407000 + slot`. -/
private theorem memCallAt {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {d : BitVec 32}
    {ret tgt : BitVec 64} (slot : Nat) (room : slot + 8 ≤ 0x318)
    (addr : p + BitVec.ofNat 64 (callMemLen (AddrMode.rip d)) + BitVec.signExtend 64 d =
      BitVec.ofNat 64 (0x407000 + slot))
    (value : rodataTarget slot = tgt) (low : tgt.toNat < LinuxUserProofs.Memory.userLimit)
    (fits : decide (0x408008 ≤ (Sub.Pid1Stack.rspIn p.toNat).1 ∧
      (Sub.Pid1Stack.rspIn p.toNat).2 ≤ 0x554728) = true) :
    X86Proofs.Lift.Guard Img.code
      (X86Proofs.Lift.GoesTo (ForAllInputs (DataCallMemPre p (AddrMode.rip d)))
        (callEffect (callMemPtr p (AddrMode.rip d)) ret) tgt)
      (callEffect (callMemPtr p (AddrMode.rip d)) ret) (attemptState t k.bits)
      (attemptState t k.bits).external := by
  have facts := r.facts frame k
  rw [rip] at facts
  have lo : 0x407000 ≤ (BitVec.ofNat 64 (0x407000 + slot)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hi : (BitVec.ofNat 64 (0x407000 + slot)).toNat + 8 ≤ 0x407318 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  exact memCall_guard facts.rip slot addr (r.rodataRead frame k lo hi)
    ((r.rodataLoad frame k slot room).trans value) low (push_writable facts fits)

private theorem loc_40194a : Control.locate 0x40194a = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 38, 303, Img.Fn.f_4011a0.b38 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_40194a : ResidueGuard 0x40194a :=
  residue_at (p := 0x40194a) rfl loc_40194a fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b38
    exact memCallAt r rip frame k 0x2e8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_401bed : Control.locate 0x401bed = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 40, 390, Img.Fn.f_4011a0.b40 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_401bed : ResidueGuard 0x401bed :=
  residue_at (p := 0x401bed) rfl loc_401bed fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b40
    exact memCallAt r rip frame k 0x2e8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_401c08 : Control.locate 0x401c08 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 41, 394, Img.Fn.f_4011a0.b41 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_401c08 : ResidueGuard 0x401c08 :=
  residue_at (p := 0x401c08) rfl loc_401c08 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b41
    exact memCallAt r rip frame k 0x2e8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_401f30 : Control.locate 0x401f30 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 48, 506, Img.Fn.f_4011a0.b48 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_401f30 : ResidueGuard 0x401f30 :=
  residue_at (p := 0x401f30) rfl loc_401f30 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b48
    exact memCallAt r rip frame k 0x2e8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_40267c : Control.locate 0x40267c = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 56, 740, Img.Fn.f_4011a0.b56 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_40267c : ResidueGuard 0x40267c :=
  residue_at (p := 0x40267c) rfl loc_40267c fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b56
    exact memCallAt r rip frame k 0x2e8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_402bfc : Control.locate 0x402bfc = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 63, 946, Img.Fn.f_4011a0.b63 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_402bfc : ResidueGuard 0x402bfc :=
  residue_at (p := 0x402bfc) rfl loc_402bfc fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b63
    exact memCallAt r rip frame k 0x2f8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_402c62 : Control.locate 0x402c62 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 70, 967, Img.Fn.f_4011a0.b70 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_402c62 : ResidueGuard 0x402c62 :=
  residue_at (p := 0x402c62) rfl loc_402c62 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b70
    exact memCallAt r rip frame k 0x2f8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_402d35 : Control.locate 0x402d35 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 77, 1015, Img.Fn.f_4011a0.b77 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_402d35 : ResidueGuard 0x402d35 :=
  residue_at (p := 0x402d35) rfl loc_402d35 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b77
    exact memCallAt r rip frame k 0x2e8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_402d90 : Control.locate 0x402d90 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 78, 1029, Img.Fn.f_4011a0.b78 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_402d90 : ResidueGuard 0x402d90 :=
  residue_at (p := 0x402d90) rfl loc_402d90 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b78
    exact memCallAt r rip frame k 0x2f8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_40309a : Control.locate 0x40309a = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 111, 1146, Img.Fn.f_4011a0.b111 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_40309a : ResidueGuard 0x40309a :=
  residue_at (p := 0x40309a) rfl loc_40309a fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b111
    exact memCallAt r rip frame k 0x2e8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_40313f : Control.locate 0x40313f = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 121, 1183, Img.Fn.f_4011a0.b121 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_40313f : ResidueGuard 0x40313f :=
  residue_at (p := 0x40313f) rfl loc_40313f fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b121
    exact memCallAt r rip frame k 0x2f8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_4031bd : Control.locate 0x4031bd = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 123, 1199, Img.Fn.f_4011a0.b123 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_4031bd : ResidueGuard 0x4031bd :=
  residue_at (p := 0x4031bd) rfl loc_4031bd fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b123
    exact memCallAt r rip frame k 0x2f0 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_40390a : Control.locate 0x40390a = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 198, 1531, Img.Fn.f_4011a0.b198 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem guard_40390a : ResidueGuard 0x40390a :=
  residue_at (p := 0x40390a) rfl loc_40390a fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b198
    exact memCallAt r rip frame k 0x2f8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_4063f0 : Control.locate 0x4063f0 = some
    ⟨⟨Img.Fn.f_4063b0.fn, Img.place_f_4063b0⟩, 5, 24, Img.Fn.f_4063b0.b5 Img.place_f_4063b0⟩ := by
  kernel_rfl

theorem guard_4063f0 : ResidueGuard 0x4063f0 :=
  residue_at (p := 0x4063f0) rfl loc_4063f0 fun r rip t frame k => by
    residue_block Img.Fn.f_4063b0.b5
    exact memCallAt r rip frame k 0x2e8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem loc_406560 : Control.locate 0x406560 = some
    ⟨⟨Img.Fn.f_406520.fn, Img.place_f_406520⟩, 5, 24, Img.Fn.f_406520.b5 Img.place_f_406520⟩ := by
  kernel_rfl

theorem guard_406560 : ResidueGuard 0x406560 :=
  residue_at (p := 0x406560) rfl loc_406560 fun r rip t frame k => by
    residue_block Img.Fn.f_406520.b5
    exact memCallAt r rip frame k 0x2e8 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- `call r12` at `0x40342c`: R12 = `f_4067f0` (`Guard.DispatchGuards`). -/
theorem guard_40342c : ResidueGuard 0x40342c := callR12Guard_40342c

/-- `call r12` at `0x403444`: R12 = `f_4067f0`, kept across the memcpy call
(`Guard.DispatchGuards`). -/
theorem guard_403444 : ResidueGuard 0x403444 := callR12Guard_403444

theorem indirectResidue_400980_guard : ∀ pc ∈ indirectResidue_400980, ResidueGuard pc := by
  intro pc mem
  simp only [indirectResidue_400980, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact guard_400bd7
  · exact guard_400c02
  · exact guard_400d21

theorem indirectResidue_4011a0_guard : ∀ pc ∈ indirectResidue_4011a0, ResidueGuard pc := by
  intro pc mem
  simp only [indirectResidue_4011a0, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guard_4011c0
  · exact guard_40194a
  · exact guard_401bed
  · exact guard_401c08
  · exact guard_401f30
  · exact guard_40267c
  · exact guard_402bfc
  · exact guard_402c62
  · exact guard_402d35
  · exact guard_402d90
  · exact guard_40309a
  · exact guard_40313f
  · exact guard_4031bd
  · exact guard_40342c
  · exact guard_403444
  · exact guard_40390a

theorem indirectResidue_405e70_guard : ∀ pc ∈ indirectResidue_405e70, ResidueGuard pc := by
  intro pc mem
  simp only [indirectResidue_405e70, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  exact guard_405ef2

theorem indirectResidue_4063b0_guard : ∀ pc ∈ indirectResidue_4063b0, ResidueGuard pc := by
  intro pc mem
  simp only [indirectResidue_4063b0, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  exact guard_4063f0

theorem indirectResidue_406520_guard : ∀ pc ∈ indirectResidue_406520, ResidueGuard pc := by
  intro pc mem
  simp only [indirectResidue_406520, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  exact guard_406560

/-! ## The dispatcher cut values

`stack` is the singleton RSP interval of the dispatcher frame (`phase_stack_after`) and `low` the
machine cut carried by the run (`MachineCuts.lowPagesClear`). The five history values below are open:
none is a census value at its cut (`Census.Prov.casesAt` has no RBX on the clock band, and only the
draw registers at `0x401547`). The clock band's RBX comes from the kept rows. -/

/-- The clock band's PCs, the targets of `RunAfter.rbxSessionIn`. -/
private def clockBandPCs : List Nat := List.range' 0x4036d3 (0x403762 - 0x4036d3)

set_option maxRecDepth 65536 in
/-- No anchor of `rbxRow` falls through into the clock band. -/
private theorem clock_anchorNext :
    Census.All.allEntries.all (anchorNext rbxAnchorPCs clockBandPCs) = true := by
  decide +kernel

/-- RBX is the session object on the clock band: the band lies on `rbxRow`'s span
`⟨0x4036a8, 0x40380b⟩` (`RunAfter.rbxSessionIn`), and `0x40398d` is reached from the band's
jumps (`RunAfter.rbx_40398d`). -/
theorem dispatch_clock_after {h s w i u} (r : RunAfter h s w i u)
    (band : (0x4036d3 ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ 0x403761) ∨ u.RIP = 0x40398d) :
    ((LinuxUser.Machine.ThreadContext.capture u).get .rbx).toNat = 0x44e040 := by
  change (u.regValue .rbx).toNat = _
  rcases band with ⟨lo, hi⟩ | at_
  · rw [r.rbxSessionIn clock_anchorNext (p := ⟨0x4036a8, 0x40380b, []⟩) (by decide)
      ⟨by change 0x4036a8 ≤ u.RIP.toNat; omega, by change u.RIP.toNat ≤ 0x40380b; omega,
        List.nil_prefix⟩ (List.mem_range'_1.mpr ⟨lo, by omega⟩)]
    rfl
  · rw [r.rbx_40398d (by rw [at_]; rfl)]
    rfl

/-- The `p256_secret_key_from_bytes` call frame at `0x401547` (`dispatchField_secret`). -/
theorem dispatch_secret_after {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x401547) :
    Control.SecretKeyFrame u (LinuxUser.Machine.ThreadContext.capture u) := by
  exact dispatchField_secret r pc

/-- The READY seal call at `0x401319` (`dispatchField_readySeal`). -/
theorem dispatch_readySeal_after {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x401319) :
    Control.frameWord u Control.phaseSP 21 ∧
      (LinuxUser.Machine.ThreadContext.capture u).get .r9 = 5 := by
  exact dispatchField_readySeal r pc

/-- The reply call at `0x403af3` (`dispatchField_replyCall`). -/
theorem dispatch_replyCall_after {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x403af3) :
    Control.frameWord u Control.phaseSP 13857 ∧
      ((LinuxUser.Machine.ThreadContext.capture u).get .rsi).toNat = Control.phaseSP + 0x1e0 := by
  exact dispatchField_replyCall r pc

/-- The reply seal at `0x40659f` (`dispatchField_replySeal`). -/
theorem dispatch_replySeal_after {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x40659f) :
    ((LinuxUser.Machine.ThreadContext.capture u).get .rsp).toNat = Control.phaseSP - 32 ∧
      Control.frameWord u Control.phaseSP 13857 ∧
      Control.frameWord u (Control.phaseSP - 32) 13873 ∧
      (LinuxUser.Machine.ThreadContext.capture u).get .r9 = 13857 ∧
      ((LinuxUser.Machine.ThreadContext.capture u).get .rsi).toNat = Control.phaseSP + 0x1e0 := by
  exact dispatchField_replySeal r pc

/-- The dispatcher values at the clock and call-preparation cuts. -/
theorem dispatcher_frame_after : DispatchAfter := by
  intro h s w i u r _
  have ctx := Control.activeContext r.after.1 r.after.2
  constructor
  · intro c found range
    cases Option.some.inj (ctx.symm.trans found)
    exact phase_stack_after r.inv r.src r.step r.after r.reached range
  · intro c found band
    cases Option.some.inj (ctx.symm.trans found)
    exact dispatch_clock_after r band
  · exact fun _ _ _ _ _ a lo hi => (r.cut r.inv.endpoint.memory).lowPagesClear a lo hi
  · intro c found pc
    cases Option.some.inj (ctx.symm.trans found)
    exact dispatch_secret_after r pc
  · intro c found pc
    cases Option.some.inj (ctx.symm.trans found)
    exact dispatch_readySeal_after r pc
  · intro c found pc
    cases Option.some.inj (ctx.symm.trans found)
    exact dispatch_replyCall_after r pc
  · intro c found pc
    cases Option.some.inj (ctx.symm.trans found)
    exact dispatch_replySeal_after r pc

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
