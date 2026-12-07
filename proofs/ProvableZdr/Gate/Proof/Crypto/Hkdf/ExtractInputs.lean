import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractStart
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortOperands
import ProvableZdr.Gate.Proof.Crypto.Hkdf.RegisterCall
import ProvableZdr.Gate.Proof.Crypto.Hkdf.MemcpyPrefix
import ProvableZdr.Gate.Proof.Crypto.Word

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.Memory Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem observedWord {e : Edge} {initial a value} (v : EntryView e.after initial) (fp : Footprint v .hkdf)
    (read : wordAt e.after a value) (low : a+8 < 2^32) :
    (∀ j < 8, v.watch (BitVec.ofNat 64 (a+j))) ∧
      (⟨a,8⟩ : MemoryRegion).Word64At initial.external (BitVec.ofNat 64 value) := by
  have base : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have size := littleBytes_size value
  have watch := observedWatch (ptr := BitVec.ofNat 64 a) v fp (bytes := littleBytes 8 value)
    (by rw [base]; exact read) (by rw [base,size]; exact low)
  have all (j : Nat) (h : j < 8) : v.watch (BitVec.ofNat 64 (a+j)) := by
    rw [BitVec.ofNat_add]
    exact watch j (by rw [size]; exact h)
  exact ⟨all,word64_of_bytes (hasBytes_of_bytesAt v.pid v.vm read v.bytes (fun i => all i (by simpa only [size] using i.isLt)))⟩

/-- Both descriptor tables and every input byte of the call are watched. -/
def InputsWatched {e : Edge} {initial} (v : EntryView e.after initial) (inputs : Array Hkdf.Spec.Program.Input) : Prop :=
  ∀ i : Fin inputs.size,
    (∀ j < 8, v.watch (initial.regValue .rdi + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j)) ∧
    (∀ j < 8, v.watch (initial.regValue .rdx + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j)) ∧
    ∀ j < inputs[i].bytes.size, v.watch (inputs[i].address + BitVec.ofNat 64 j)

theorem inputWatch {e : Edge} {h ret state initial args} (v : EntryView e.after initial)
    (facts : CallFacts .extract args v h ret state) {p : Vector (BitVec 64) 4}
    (valid : ValidExtractCall hkdfSha256Extract initial (if args.salt.isEmpty then none else some args.salt)
      (extractInputs p args.suite args.label args.ikm)) :
    InputsWatched v (extractInputs p args.suite args.label args.ikm) := by
  intro i
  let inputs := extractInputs p args.suite args.label args.ikm
  have observed : slicesAt e.after (reg e.after .rdi) (reg e.after .rdx)
      (inputs.toList.map Hkdf.Spec.Program.Input.bytes) := facts.observed.2.1
  have atIndex : (inputs.toList.map Hkdf.Spec.Program.Input.bytes)[i.val]? = some inputs[i].bytes := by
    simp [inputs, i.isLt]
  obtain ⟨ptr,ptrFits,word,len,bytes⟩ := observed i inputs[i].bytes atIndex
  have baseP : reg e.after .rdi = (initial.regValue .rdi).toNat := congrArg BitVec.toNat (v.registers .rdi).symm
  have baseL : reg e.after .rdx = (initial.regValue .rdx).toNat := congrArg BitVec.toNat (v.registers .rdx).symm
  rw [baseP] at word
  rw [baseL] at len
  have small : i.val < inputs.size := i.isLt
  have pos : 0 < inputs.size := Nat.zero_lt_of_lt small
  have tableP : (initial.regValue .rdi).toNat + 8*inputs.size < 2^32 := valid.pointerTableValid pos
  have tableL : (initial.regValue .rdx).toNat + 8*inputs.size < 2^32 := valid.lengthTableValid pos
  obtain ⟨raw,_,data⟩ := valid.ikmInMemory i
  obtain ⟨lo,decoded⟩ := observedWord v facts.footprint word (by omega)
  obtain ⟨hi,_⟩ := observedWord v facts.footprint len (by omega)
  have addr : inputs[i].address = BitVec.ofNat 64 ptr := Except.ok.inj (raw.2.symm.trans decoded.2)
  have same : inputs[i].address.toNat = ptr := by rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ptrFits]
  have split (base : BitVec 64) (j : Nat) : BitVec.ofNat 64 (base.toNat + 8*i.val + j) =
      base + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨fun j hj => split _ j ▸ lo j hj,fun j hj => split _ j ▸ hi j hj,
    observedWatch (ptr := inputs[i].address) v facts.footprint (by rw [same]; exact bytes) data.1⟩

private abbrev target {σ} [PhysicalMemory σ] (reg : BitVec 5) (s : X86.State σ) :=
  (Operand.reg reg : Operand 64).read s

private theorem resolved {σ} [PhysicalMemory σ] {reg back dest} {s : X86.State σ} (eq : target reg s = dest) :
    callEffect (target reg) back s = StackPush.effect dest (.imm back) s := by
  simp only [callEffect,StackPush.effect,pushEffect,eq]
  rfl

/-- The reached target is the same on full RAM, restricted RAM and PID 1. The call pushes its measured continuation. -/
theorem registerCallReached {h e ret state initial f g n m tick r p k live pc back reg dest} {args : ExtractArgs}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k)
    (row : RegisterCall.Registered pc back reg) (ip : k.RIP = pc) (ready : KeyReady live r p k)
    (toReg : (Operand.reg reg : Operand 64).read r = dest) (low : dest.toNat < 2^32)
    (write : DataWritable r (pushAddr r) 8) (slot : ∀ a, (Component.mem (pushAddr r) 8).Covers a → callFrame .extract e a.toNat)
    (i : StepInputs) : ∃ t q u, KeyOwned HkdfBody.table (returnBoundary initial) v.watch (callFrame .extract e) r p k i t q u ∧
      KeyReady live t q u ∧ (StackPush.effect dest (.imm back) r).Holds r t ∧
      (StackPush.effect dest (.imm back) p).Holds p q ∧ (StackPush.effect dest (.imm back) (attemptState k i.bits)).Holds k u := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨row,found,rules,rg,kg,re,ke,free,len⟩ := row.row
  have small := ((here.rawPermissions facts.footprint (pushAddr r) 8).2).mp write
  have addr : pushAddr p = pushAddr r := StackPush.push_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have all := StackPush.actualWrites (target := dest) (value := .imm back) r slot
  have resident := (here.space src) ▸ keyResidentAtEntry .extract v facts.reached facts.endpoint facts.call facts.footprint
  have push := StackPush.writeGuard ip write resident all i (StackPush.push_eq cur.fullCPU.regs.symm)
  have subTarget : target reg p = dest := (ScalarStore.source_eq (bits := 64) (.reg reg)
    (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)).trans toReg
  have procTarget : target reg (attemptState k i.bits) = dest := (ScalarStore.source_eq (bits := 64) (.reg reg)
    (r := attemptState k i.bits) cur.fullCPU.regs.symm).trans toReg
  have guard : ForAllInputs (DataCallPre pc (target reg)) (attemptState k i.bits) := by
    intro time pf
    letI := Platform.Profile.bindings time
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel time pf
    letI := dataModel time pf
    exact ⟨push time pf,procTarget ▸ Nat.lt_trans low (by decide : 2^32 < 2^47)⟩
  have fullEq := (congrFun re r).trans (resolved toReg)
  have smallEq := (congrFun re p).trans (resolved subTarget)
  have linuxEq := (congrFun ke (attemptState k i.bits)).trans (resolved procTarget)
  have fullTarget : target reg r = dest := toReg
  have raw : DataCallPre pc (target reg) r := ⟨⟨cur.fullCPU.rip.trans ip,write⟩,fullTarget ▸ low⟩
  have sub : DataCallPre pc (target reg) p := ⟨⟨cur.smallCPU.rip.trans ip,addr ▸ small⟩,subTarget ▸ low⟩
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (ip ▸ found) rules free len ready.ram ready.shadow ready.kernel i
    (rg ▸ raw) (rg ▸ sub) (kg ▸ guard)
    (fullEq ▸ linuxEq ▸ StackPush.projected cur.fullCPU ready.flags i)
    (smallEq ▸ linuxEq ▸ StackPush.projected cur.smallCPU ready.shadowFlags i)
    (fullEq ▸ fun wr hw => (all wr hw).1) (fullEq ▸ fun wr hw => (all wr hw).2)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
    fullEq ▸ left.ramHeld,smallEq ▸ right.ramHeld,linuxEq ▸ left.kernelHeld⟩


/-- A register-indirect memcpy call in the extract body, including its actual alignment-dependent
REP counts, pushed continuation, and copied bytes on the selected execution. -/
theorem memcpyCall {e : Edge} {h ret state initial args s c tick pc back reg size depth reserve}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (base : Covered v tick s) (row : RegisterCall.Registered pc back reg) (ip : s.RIP = pc)
    (target : (Operand.reg reg : Operand 64).read s = 0x2000dd60)
    (write : MemWritable s (pushAddr s) 8) (one : Advances (returnBoundary initial) 1 s c)
    (slot : pushAddr s = stackPtr initial-BitVec.ofNat 64 (depth+8))
    (stack : stackPtr c = stackPtr initial-BitVec.ofNat 64 (depth+8)) (fit : depth+8 ≤ Wrapper.extract.stackBudget)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd60 size size reserve)
    (length : c.regValue .rdx = BitVec.ofNat 64 size) (low : size < 2^32)
    (read : ∀ j < size, v.watch (rsi.read c+BitVec.ofNat 64 j))
    (out : ∀ a, (Component.mem (rdi.read c) size).Covers a → callFrame .extract e a.toNat) :
    ∃ t, Covered v (tick+1+memcpySteps c size) t ∧ CalleeResult c t (returnBoundary initial) size reserve ∧
      (∀ j < size, t.external[c.regValue .rdi+BitVec.ofNat 64 j]? = c.external[c.regValue .rsi+BitVec.ofNat 64 j]?) ∧
      AgreesExcept (Common.Memory.Copy.copyComponents c size ++ [.reg 4,.rip]) c t := by
  obtain ⟨_,wrapper⟩ := facts.valid
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  have called : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) 0x2000dd60 GuardOp.live := by
    apply RegisterEffect.AtPC.advance src (base.atPC ip)
    intro r p k here i
    cases Option.some.inj (here.rawAdvances.1.symm.trans base.1)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨t,q,u,owned,ready,held,_⟩ := registerCallReached v facts src here row (cur.fullCPU.rip.symm.trans ip)
      (base.2.2 here) target (by decide) ⟨write.low,write.mem,write.tables⟩
      (fun _ hit => stackBytesInsideEntry (im := .hkdf) .extract v wrapper.stack fit (by omega : 8 ≤ depth+8) (slot ▸ hit)) i
    exact ⟨t,q,u,owned,ready,held.rip⟩
  have path := base.1.trans one
  have located : StackPush.Located HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) GuardOp.live 0x2000dd60 (depth+8) := by
    refine ⟨called.paired,?_⟩
    intro r p k reached
    cases Option.some.inj (reached.rawAdvances.1.symm.trans path)
    exact ⟨pre.rip,stack⟩
  have paired := memcpyPrefix (w := .extract) (by decide) rfl v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src pre length low path stack fit read out located
  obtain ⟨t,elapsed,result,bytes,frame⟩ := (memcpy_with_ticks pre length low).1
  exact ⟨t,⟨path.trans elapsed,paired.paired⟩,result,bytes,frame⟩


end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
