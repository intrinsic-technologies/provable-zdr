import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.Outer.Pad
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page007
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandFrameRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Proofs.Program Hkdf.Spec.Program Common.CallFrame Common.Machine Common.SHA256 NewExpand NewExpand.Expand Finalize Spec Spec.Gate
open Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Prepare.Pad (padded)
attribute [local instance] bodyBindings

private theorem decodedHere (x : _root_.Crypto.BlockRow) {row} (found : HkdfBody.table.lookup x.pc.toNat = some row)
    {s : RamState} (pc : s.RIP = x.pc) (ready : ReadyToStep s) (guard : row.ramGuard s)
    (components : (row.ramEffect s).writes.map Write.component = (x.effect s).writes.map Write.component) :
    _root_.Crypto.DecodedWithin HkdfBody.table.guardedRamWrites? s (x.effect s) := by
  apply _root_.Crypto.DecodedWithin.of_components (ws := (row.ramEffect s).writes) _ components
  simp [BodyTable.guardedRamWrites?,pc,found,ready,guard]

private theorem padRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? OuterPad.rows := by
  intro row member
  simp only [OuterPad.rows,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro s ip ready pre
  · apply BodyTable.checkRawRow _ rfl ?guard ?components ip ready pre
    case components => intro t; rfl
    case guard =>
      intro t pos raw
      first | exact pos | exact ⟨pos,raw.read.low,raw.read.mem⟩ | exact ⟨pos,raw.write.low,raw.write.mem,raw.write.tables⟩
  · apply BodyTable.checkRawRow _ rfl ?guard ?components ip ready pre
    case components => intro t; rfl
    case guard =>
      intro t pos raw
      first | exact pos | exact ⟨pos,raw.read.low,raw.read.mem⟩ | exact ⟨pos,raw.write.low,raw.write.mem,raw.write.tables⟩
  · change OuterPad.ZeroPre 0x2000f43b 128 s at pre
    have address : s.regValue .r15 + (0xf0 : BitVec 8).signExtend 64 = stackPtr s + 128 := by
      rw [pre.2,BitVec.add_assoc]
      rfl
    apply decodedHere _ rfl ip ready
    · refine ⟨ip,?_⟩
      change DataWritable s (s.regValue .r15 + (0xf0 : BitVec 8).signExtend 64) 8
      rw [address]
      exact ⟨pre.1.write.low,pre.1.write.mem,pre.1.write.tables⟩
    · change (movM64Imm32Effect 0x2000f43b (.base 15 (.d8 0xf0)) 0 s).writes.map Write.component =
          (OuterPad.zeroEffect 0x2000f43b 128 s).writes.map Write.component
      have addr : ∀ next, (AddrMode.base 15 (.d8 0xf0)).addr s next = rspOf s + BitVec.ofNat 64 128 := by
        intro next
        change s.regValue .r15 + (0xf0 : BitVec 8).signExtend 64 = _
        rw [pre.2,BitVec.add_assoc]
        rfl
      simp only [movM64Imm32Effect,storeAddrAt,OuterPad.zeroEffect,storeEffect,addr]
      rfl
  · change OuterPad.ZeroPre 0x2000f443 121 s at pre
    have address : s.regValue .r15 + (0xe9 : BitVec 8).signExtend 64 = stackPtr s + 121 := by
      rw [pre.2,BitVec.add_assoc]
      rfl
    apply decodedHere _ rfl ip ready
    · refine ⟨ip,?_⟩
      change DataWritable s (s.regValue .r15 + (0xe9 : BitVec 8).signExtend 64) 8
      rw [address]
      exact ⟨pre.1.write.low,pre.1.write.mem,pre.1.write.tables⟩
    · change (movM64Imm32Effect 0x2000f443 (.base 15 (.d8 0xe9)) 0 s).writes.map Write.component =
          (OuterPad.zeroEffect 0x2000f443 121 s).writes.map Write.component
      have addr : ∀ next, (AddrMode.base 15 (.d8 0xe9)).addr s next = rspOf s + BitVec.ofNat 64 121 := by
        intro next
        change s.regValue .r15 + (0xe9 : BitVec 8).signExtend 64 = _
        rw [pre.2,BitVec.add_assoc]
        rfl
      simp only [movM64Imm32Effect,storeAddrAt,OuterPad.zeroEffect,storeEffect,addr]
      rfl
  · change OuterPad.ZeroPre 0x2000f44b 113 s at pre
    have address : s.regValue .r15 + (0xe1 : BitVec 8).signExtend 64 = stackPtr s + 113 := by
      rw [pre.2,BitVec.add_assoc]
      rfl
    apply decodedHere _ rfl ip ready
    · refine ⟨ip,?_⟩
      change DataWritable s (s.regValue .r15 + (0xe1 : BitVec 8).signExtend 64) 8
      rw [address]
      exact ⟨pre.1.write.low,pre.1.write.mem,pre.1.write.tables⟩
    · change (movM64Imm32Effect 0x2000f44b (.base 15 (.d8 0xe1)) 0 s).writes.map Write.component =
          (OuterPad.zeroEffect 0x2000f44b 113 s).writes.map Write.component
      have addr : ∀ next, (AddrMode.base 15 (.d8 0xe1)).addr s next = rspOf s + BitVec.ofNat 64 113 := by
        intro next
        change s.regValue .r15 + (0xe1 : BitVec 8).signExtend 64 = _
        rw [pre.2,BitVec.add_assoc]
        rfl
      simp only [movM64Imm32Effect,storeAddrAt,OuterPad.zeroEffect,storeEffect,addr]
      rfl
  · apply BodyTable.checkRawRow _ rfl ?guard ?components ip ready pre
    case components => intro t; rfl
    case guard =>
      intro t pos raw
      first | exact pos | exact ⟨pos,raw.read.low,raw.read.mem⟩ | exact ⟨pos,raw.write.low,raw.write.mem,raw.write.tables⟩
  · apply BodyTable.checkRawRow _ rfl ?guard ?components ip ready pre
    case components => intro t; rfl
    case guard =>
      intro t pos raw
      first | exact pos | exact ⟨pos,raw.read.low,raw.read.mem⟩ | exact ⟨pos,raw.write.low,raw.write.mem,raw.write.tables⟩
  · apply BodyTable.checkRawRow _ rfl ?guard ?components ip ready pre
    case components => intro t; rfl
    case guard =>
      intro t pos raw
      first | exact pos | exact ⟨pos,raw.read.low,raw.read.mem⟩ | exact ⟨pos,raw.write.low,raw.write.mem,raw.write.tables⟩
  · apply BodyTable.checkRawRow _ rfl ?guard ?components ip ready pre
    case components => intro t; rfl
    case guard =>
      intro t pos raw
      first | exact pos | exact ⟨pos,raw.read.low,raw.read.mem⟩ | exact ⟨pos,raw.write.low,raw.write.mem,raw.write.tables⟩
  · apply BodyTable.checkRawRow _ rfl ?guard ?components ip ready pre
    case components => intro t; rfl
    case guard =>
      intro t pos raw
      first | exact pos | exact ⟨pos,raw.read.low,raw.read.mem⟩ | exact ⟨pos,raw.write.low,raw.write.mem,raw.write.tables⟩

private abbrev lengthLoad : ScalarLoad := ⟨0x2000f42e,8,.sib 4 none 0 (.d32 216),64,0⟩
private theorem lengthRow : lengthLoad.Registered HkdfBody.table :=
  ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

private theorem lengthEncoding : RegisterEffect.Sequence HkdfBody.table 3 0x2000f453 GuardOp.live 0x2000f460 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => False)) (target := 0x2000f457) (after := fun _ => False)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write GuardOp.live) (target := 0x2000f45d) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- Pair the three zero stores through R15 and both stack copies of the encoded bit length. -/
theorem outerPadding {e : Edge} {h ret state initial args entry s key length hash digest tick}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (start : Covered v tick s) (sp : stackPtr s = stackPtr initial-920)
    (pre : BodyPre entry (returnBoundary initial) key length) (positive : 0 < length) (limit : length ≤ 8160)
    (saved : SavedFrame entry s (returnBoundary initial) length) (pc : s.RIP = 0x2000f42e)
    (r15 : s.regValue .r15 = stackPtr s+144) (count : slot s 216 = 1)
    (bytes : (⟨(stackPtr s+80).toNat,32⟩ : MemoryRegion).HasBytes s.external digest)
    (words : HashStateAt s (stackPtr s+184) hash) :
    ∃ t, Advances (returnBoundary initial) 10 s t ∧ SavedFrame entry t (returnBoundary initial) length ∧
      t.RIP = 0x2000f46d ∧ stackPtr t = stackPtr s ∧ PreservesABI s t ∧
      MemoryWriteFrame s t (Outer.writeRegions (stackPtr s)) ∧
      (⟨(stackPtr t+80).toNat,64⟩ : MemoryRegion).HasBytes t.external (padded digest) ∧
      slot t 72 = slot t 136 ∧ HashStateAt t (stackPtr t+184) hash ∧ Covered v (tick+10) t := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  obtain ⟨t,run,sv,ip,ptr,abi,frame,out,eighth,wordsT,trace⟩ := Outer.padOuterChecked pre positive limit saved pc r15 count
    bytes words HkdfBody.table.guardedRamWrites? padRegistered
  have bounded := trace.mono (allowed' := fun a => callFrame .expand e a.toNat) (by
    rintro a (word | suffix)
    · have address : stackPtr s+72 = stackPtr initial-848 := by rw [sp]; bv_omega
      exact stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := 848) (bytes := 8) (by decide) (by decide) (address ▸ word)
    · have address : stackPtr s+112 = stackPtr initial-808 := by rw [sp]; bv_omega
      exact stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := 808) (bytes := 32) (by decide) (by decide) (address ▸ suffix))
  let atPC (j : Nat) (pc : BitVec 64) := RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial)
    v.watch initial (runnerRAM v) e.after (tick+j) pc GuardOp.live
  have move {j} (x : ScalarStore) {value} (base : atPC j x.pc) (index : j < 10) (reg : x.Registered HkdfBody.table)
      (op : x.op = .move value) : atPC (j+1) (x.pc+BitVec.ofNat 64 x.length) := by
    apply base.advance src
    intro r p k here i
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨row,look,_,raw,inside⟩ := here.guardedAtTick start.1 bounded index
    obtain ⟨actual,found,ck,_⟩ := reg.row
    have rip := base.rip here
    rw [rip] at look
    cases Option.some.inj (look.symm.trans found)
    rw [ck.bareGuard] at raw
    rw [ck.bareEffect] at inside
    obtain ⟨wr,mem,dst⟩ := x.destination r
    have rd := base.paired.2 here
    have ready : KeyReady (ScalarStore.Incoming x.op GuardOp.live) r p k :=
      ⟨rd.ram,rd.shadow,rd.kernel,fun f hf => rd.flags f hf.1,fun f hf => rd.shadowFlags f hf.1⟩
    obtain ⟨a,b,c,owned,after,held,_⟩ := ScalarStore.atDestination (w := .expand) (by decide) v facts.reached
      facts.endpoint facts.call facts.machine facts.valid facts.footprint src here reg (cur.fullCPU.rip.symm.trans rip)
      ready (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput])
      (by simp [op,ScalarStore.Live]) (ScalarStore.rawPre.mp raw).2 (fun a hit => inside wr mem a (dst.symm ▸ hit)) i
    exact ⟨a,b,c,owned,after,held.rip⟩
  have loaded := AtFrame.load v facts src lengthLoad (start.atFrame pc sp) lengthRow (disp := 216) (offset := 704)
    (fun _ => rfl) rfl (by decide) (by decide)
  have one : atPC 1 0x2000f436 := ⟨loaded.paired,fun h => (loaded.position h).1⟩
  have marker := move (j := 1) (HkdfBody.scalarStores007[17]'(by decide)) one (by decide)
    (HkdfBody.registeredScalarStores007 (List.getElem_mem (n := 17) (by decide))) rfl
  have zero128 := move (j := 2) (HkdfBody.scalarStores007[18]'(by decide)) marker (by decide)
    (HkdfBody.registeredScalarStores007 (List.getElem_mem (n := 18) (by decide))) rfl
  have zero121 := move (j := 3) (HkdfBody.scalarStores007[19]'(by decide)) zero128 (by decide)
    (HkdfBody.registeredScalarStores007 (List.getElem_mem (n := 19) (by decide))) rfl
  have zero113 := move (j := 4) (HkdfBody.scalarStores007[20]'(by decide)) zero121 (by decide)
    (HkdfBody.registeredScalarStores007 (List.getElem_mem (n := 20) (by decide))) rfl
  have swapped : atPC 8 0x2000f460 := lengthEncoding.run (w := .expand) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src zero113
  have lengthWord := move (j := 8) (HkdfBody.scalarStores007[21]'(by decide)) swapped (by decide)
    (HkdfBody.registeredScalarStores007 (List.getElem_mem (n := 21) (by decide))) rfl
  have lastWord := move (j := 9) (HkdfBody.scalarStores007[22]'(by decide)) lengthWord (by decide)
    (HkdfBody.registeredScalarStores007 (List.getElem_mem (n := 22) (by decide))) rfl
  exact ⟨t,run,sv,ip,ptr,abi,frame,out,eighth,wordsT,start.1.trans run,lastWord.paired⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
