import ProvableZdr.Gate.Contracts.CallSetup.Arguments
import ProvableZdr.Gate.Contracts.CallSetup.Regions
import ProvableZdr.Gate.Contracts.CallSetup.ImageFrame
import ProvableZdr.Gate.Proof.Receive
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Test

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

inductive OpenLabel where
  | request | finish | weights

def OpenLabel.offset : OpenLabel → Nat
  | .request => 0x2c6 | .finish => 0xe0 | .weights => 0xd0

def OpenLabel.bytes : OpenLabel → ByteArray
  | .request => reqAAD | .finish => endAAD | .weights => "zdr-w/v1".toUTF8

private theorem labelBytes (label : OpenLabel) :
    ∀ i : Fin label.bytes.toList.length,
      Qemu.image.byte (0x2a000 + (label.offset + i.val)) = label.bytes.toList[i] := by
  cases label <;> decide +kernel

/-- Read the protocol label from the loaded read-only ELF segment in PID 1's
actual address space at this endpoint. -/
theorem label_at {h s task} (layout : Control.ImageLayout h s)
    (found : s.external.task? pid1 = some task) (label : OpenLabel) :
    bytesAt s (0x407000 + label.offset) label.bytes := by
  let ro : Loader.LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩
  have member : ro ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨_,_,_,space,_,vm,_⟩ := layout.source
  have bound : label.offset + label.bytes.toList.length ≤ 0x318 := by cases label <;> decide +kernel
  have full := (Crypto.readPrefix_bytes (space := space) (backing := s.external.backing)
    label.bytes.toList (0x407000 + label.offset)).2 (by
      intro i
      have off : label.offset + i.val < ro.memsz := by change _ < 0x318; have := i.isLt; omega
      obtain ⟨_,_,_,get,_,_,_,_,read⟩ := layout.segment member off
      cases Option.some.inj (get.symm.trans vm)
      refine ⟨decide_eq_true (show 0x407000 + label.offset + i.val < 2^47-4096 by omega),?_⟩
      rw [Nat.add_assoc]
      exact (read (by decide) off).trans (congrArg some (labelBytes label i)))
  have size : label.bytes.toList.length = label.bytes.size := by cases label <;> decide +kernel
  rw [size] at full
  simp only [bytesAt,memory,found,layout.taskSpace task found,vm,bind,Option.bind,full,size]
  cases label <;> decide +kernel

/-- Dropping the cleartext counter from a received body gives the bytes that
the in-place AES call reads, starting eight bytes further into the buffer. -/
theorem bytesAt_suffix {s addr data} (stored : bytesAt s addr data)
    (off : Nat) (within : off ≤ data.size) :
    bytesAt s (addr + off) (data.extract off data.size) := by
  unfold bytesAt memory at stored ⊢
  cases task : s.external.task? pid1 with
  | none => simp [task] at stored
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [task,vm] at stored
    | some sp =>
      simp only [task,vm,bind,Option.bind] at stored ⊢
      generalize eq : sp.readPrefix s.external.backing .read addr data.size = pref at stored
      have len : pref.bytes.length = data.size := by
        by_cases bad : pref.bytes.length = data.size
        · exact bad
        · simp [bad,guard,failure,Alternative.failure] at stored
      have allBytes : octets pref.bytes = data := by simpa [len,guard] using stored
      have raw : (sp.readPrefix s.external.backing .read addr data.data.toList.length).bytes =
          data.data.toList := by
        have bytes := congrArg (fun v : ByteArray => v.data.toList) allBytes
        simpa [octets,eq] using bytes
      let slice := data.extract off data.size
      have full := (Crypto.readPrefix_bytes (space := sp) (backing := s.external.backing)
        slice.data.toList (addr + off)).2 (by
          intro j
          have bound := j.isLt
          simp [slice,ByteArray.data_extract] at bound
          have k : off + j.val < data.data.toList.length := by simp; change _ < data.size; omega
          obtain ⟨low,read⟩ := (Crypto.readPrefix_bytes data.data.toList addr).1 raw ⟨_,k⟩
          rw [Nat.add_assoc]
          refine ⟨low,read.trans ?_⟩
          simp [slice,ByteArray.data_extract])
      change (do let xs := (sp.readPrefix s.external.backing .read (addr+off) slice.size).bytes
                 guard (xs.length == slice.size); pure (octets xs)) = some slice
      change (sp.readPrefix s.external.backing .read (addr+off) slice.data.toList.length).bytes = _ at full
      simp only [Array.length_toList] at full
      change (do let xs := (sp.readPrefix s.external.backing .read (addr+off) slice.data.size).bytes
                 guard (xs.length == slice.data.size); pure (octets xs)) = some slice
      rw [full]
      simp only [Array.length_toList,beq_self_eq_true,guard,pure,bind,Option.bind,↓reduceIte]
      exact congrArg some (ByteArray.ext (by simp [octets]))

/-- A crypto CALL in the main dispatcher frame preserves the nonce, session
buffers and immutable labels above or apart from its return word. -/
theorem phase_call_bytes {h im e ret addr data} (machine : Control.MachineControl h e.before)
    (call : CryptoCall im e ret)
    (site : 0x4011b1 ≤ e.before.RIP.toNat ∧ e.before.RIP.toNat ≤ 0x4057e4)
    (range : (0x407000 ≤ addr ∧ addr + data.size ≤ 0x407318) ∨
      (Control.phaseSP ≤ addr ∧ addr + data.size ≤ 0x554728))
    (stored : bytesAt e.before addr data) : bytesAt e.after addr data := by
  obtain ⟨_,_,ref,_,_⟩ := call.run
  have pid : e.before.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have vm : e.before.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have vm0 := (machine.images.taskSpace ref.task pid) ▸ vm
  have active := CallSetup.active call
  have sp : e.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (machine.dispatcher.stack _ (Control.activeContext active.1 active.2)
      (.inl site))
  have push := CallSetup.call_push machine call
  apply push.bytes pid vm _ stored
  intro j hj
  apply push.read
  intro i hi
  have stack : (X86Proofs.pushAddr e.before + BitVec.ofNat 64 i).toNat = 0x4479c8+i := by
    change (e.before.regValue .rsp - 8 + BitVec.ofNat 64 i).toNat = _
    rw [sp]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    change (0x4479c8 + i % 2^64) % 2^64 = _
    omega
  rw [CallSetup.selected_space ref,stack]
  apply CallSetup.image_separate machine.images vm0 (CallSetup.gateBss (by omega) (by omega))
  · rcases range with ⟨lo,high⟩ | ⟨lo,high⟩
    · let ro : Loader.LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩
      have member : ro ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      exact ⟨ro,member,addr+j-0x407000,by change _ < 0x318; omega,by change _ = 0x407000 + _; omega⟩
    · apply CallSetup.gateBss (by change 0x4479d0 ≤ addr at lo; omega) (by omega)
  · rcases range with ⟨_,high⟩ | ⟨lo,_⟩
    · omega
    · change 0x4479d0 ≤ addr at lo; omega

/-- The buffer seen by the wire monitor is present in PID 1 memory at the
read reply, including when the kernel returns a short read. -/
theorem returned_body_bytes {e : Edge} {c : Call} {addr : BitVec 64} {b : ByteArray}
    (parent : c.tid = pid1) (read : returnedBytes e c addr = some b) :
    bytesAt e.after addr.toNat b := by
  cases result : c.result with
  | none => simp [returnedBytes,result] at read
  | some n =>
    by_cases ok : 0 ≤ n
    · have mem : memory e.after pid1 addr.toNat n.toNat = some b := by
        simpa [returnedBytes,guard,result,ok,parent] using read
      have sized : b.size = n.toNat := by
        cases task : e.after.external.task? pid1 with
        | none => simp [memory,task] at mem
        | some t =>
          cases space : e.after.external.space? t.space with
          | none => simp [memory,task,space] at mem
          | some vm =>
            let xs := (vm.readPrefix e.after.external.backing .read addr.toNat n.toNat).bytes
            by_cases length : xs.length = n.toNat
            · have eq : octets xs = b := by
                dsimp [xs] at length ⊢
                simpa [memory,guard,task,space,length] using mem
              rw [←eq]
              simpa [octets,ByteArray.size] using length
            · dsimp [xs] at length
              simp [memory,guard,task,space,length] at mem
              cases mem
      simpa [bytesAt,sized] using mem
    · simp [returnedBytes,guard,result,ok] at read
      cases read

/-- Identify any AES input observed at the measured REQ/END entry from
the caller's record, key, nonce, register values and image layout. -/
theorem record_observed {h} {e : Edge} {keys index} {f : Frame} (finish : Bool)
    (machine : Control.MachineControl h e.before) (call : CryptoCall .aesGcm e 0x40125b)
    (pc : e.before.RIP = 0x401256) {a : Crypto.GcmInput} (seen : Crypto.openOp.observed e.after a)
    (keysIn : keysAt e.before keys) (body : bytesAt e.before 0x4510c0 f.body)
    (size : 8 ≤ f.body.size ∧ f.body.size ≤ 1048)
    (iv : bytesAt e.before (Control.phaseSP + 0x1e0) (nonce (if finish then 1 else 0) index))
    (keyPtr : reg e.before .rdi = 0x451060) (ivPtr : reg e.before .rsi = Control.phaseSP + 0x1e0)
    (aadPtr : reg e.before .rdx = 0x407000 + (if finish then OpenLabel.finish else .request).offset)
    (aadLen : reg e.before .rcx = 15) (dataPtr : reg e.before .r8 = 0x4510c8)
    (dataLen : reg e.before .r9 = f.body.size - 8) :
    (⟨a.key.toArray⟩ : ByteArray) = keys.req ∧ (⟨a.nonce.toArray⟩ : ByteArray) =
      nonce (if finish then 1 else 0) index ∧ a.aad = (if finish then endAAD else reqAAD) ∧
      a.data = f.body.extract 8 f.body.size ∧ reg e.after .r8 = 0x4510c8 := by
  have site : 0x4011b1 ≤ e.before.RIP.toNat ∧ e.before.RIP.toNat ≤ 0x4057e4 := by rw [pc]; decide
  have push := CallSetup.call_push machine call
  obtain ⟨keySize,ivSize,keyRead,ivRead,aadRead,aadSize,dataRead,dataSize⟩ := seen
  have key := (push.registers .rdi (by decide)).trans keyPtr
  have noncePtr := (push.registers .rsi (by decide)).trans ivPtr
  have labelPtr := (push.registers .rdx (by decide)).trans aadPtr
  have buffer := (push.registers .r8 (by decide)).trans dataPtr
  rw [key] at keyRead
  rw [noncePtr] at ivRead
  rw [labelPtr] at aadRead
  rw [buffer] at dataRead
  have keyBytes := phase_call_bytes machine call site (.inr ⟨by decide,by rw [keysIn.1]; decide⟩) keysIn.2.2.1
  have ivLength : (nonce (if finish then 1 else 0) index).size = 12 := by simp [nonce,be_size]
  have ivBytes := phase_call_bytes machine call site (.inr ⟨by decide,by rw [ivLength]; decide⟩) iv
  let label := if finish then OpenLabel.finish else .request
  have labSize : label.bytes.size = 15 := by cases finish <;> decide +kernel
  obtain ⟨_,_,ref,_,_⟩ := call.run
  have labelBytes := label_at machine.images (Option.get_mem ref.present) label
  have aadBytes := phase_call_bytes machine call site (.inl ⟨by omega,by cases finish <;> decide +kernel⟩) labelBytes
  have slice := bytesAt_suffix body 8 size.1
  have dataBytes := phase_call_bytes machine call site (.inr ⟨by decide,by simp [ByteArray.size_extract]; omega⟩) slice
  have k := CallSetup.bytesAt_unique (keySize.trans keysIn.1.symm) keyRead keyBytes
  have n := CallSetup.bytesAt_unique (ivSize.trans ivLength.symm) ivRead ivBytes
  have ad := CallSetup.bytesAt_unique (aadSize.symm.trans (((push.registers .rcx (by decide)).trans aadLen).trans labSize.symm)) aadRead aadBytes
  have count : a.data.size = (f.body.extract 8 f.body.size).size := by
    rw [←dataSize,push.registers .r9 (by decide),dataLen,ByteArray.size_extract]; omega
  have d := CallSetup.bytesAt_unique count dataRead dataBytes
  have labelEq : label.bytes = (if finish then endAAD else reqAAD) := by cases finish <;> rfl
  exact ⟨k,n,ad.trans labelEq,d,buffer⟩

/-- At the first return, the archived measured CALL opens precisely the
frozen record. All buffer and register hypotheses refer to the caller. -/
theorem record_open_history {pre post e t w keys index} {f : Frame} (finish : Bool)
    (inv : Invariant installed (pre ++ e :: post) t w) (call : CryptoCall .aesGcm e 0x40125b)
    (pc : e.before.RIP = 0x401256)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = 0x40125b ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = 0x40125b ∧ reg t .rsp = reg e.before .rsp)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp)
    (keysIn : keysAt e.before keys) (body : bytesAt e.before 0x4510c0 f.body)
    (size : 8 ≤ f.body.size ∧ f.body.size ≤ 1048)
    (iv : bytesAt e.before (Control.phaseSP + 0x1e0) (nonce (if finish then 1 else 0) index))
    (keyPtr : reg e.before .rdi = 0x451060) (ivPtr : reg e.before .rsi = Control.phaseSP + 0x1e0)
    (aadPtr : reg e.before .rdx = 0x407000 + (if finish then OpenLabel.finish else .request).offset)
    (aadLen : reg e.before .rcx = 15) (dataPtr : reg e.before .r8 = 0x4510c8)
    (dataLen : reg e.before .r9 = f.body.size - 8) :
    OpenReturn t 0x4510c8 keys.req (nonce (if finish then 1 else 0) index)
      (if finish then endAAD else reqAAD) (f.body.extract 8 f.body.size) := by
  obtain ⟨old,archived⟩ := inv.prefix pre.length e (by simp)
  have before : Invariant installed pre e.before old := by simpa using archived
  have machine := before.endpoint.refined.machine
  have row : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x401256 → r.2.1 = 0x30001240 := by decide +kernel
  have entry := row _ call.call (by rw [pc]; rfl)
  have site : e.before.RIP.toNat ∈ Crypto.openOp.sites := by rw [pc]; decide
  obtain ⟨a,seen⟩ := (auth.1 before.reached before site call entry).2.1
  have actual := openReturn (Crypto.AtCall.resultOfHistory .openGcm auth inv site call entry inside returned cert a seen)
  obtain ⟨k,n,ad,d,buffer⟩ := record_observed finish machine call pc seen keysIn body size iv
    keyPtr ivPtr aadPtr aadLen dataPtr dataLen
  simpa only [buffer,k,n,ad,d] using actual

end ProvableZdr.Gate.Proof.Receive
