import ProvableZdr.Linux.Replies
import ProvableZdr.Llama2c.Musl.Stdio.Input
import ProvableZdr.Llama2c.Musl.Stdio.KernelCopyFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadLine
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

abbrev buffer := FileKind.buffer stdin .stdin

structure Window (k : KernelData) (sp : AddressSpace) : Prop where
  selected : k.currentSpace? = some sp
  writable : Writable Img.code k buffer 1024
  allocated : ∀ a page off, Memory.location (Memory.space k) a = some (page,off) → page < k.backing.nextPage
  anonymous : NoFilePages sp buffer.toNat 1024

theorem Window.full {k sp} (w : Window k sp) {n : Nat} (fits : n ≤ 1024) :
    sp.accessiblePrefix k.backing .write buffer.toNat n = n := by
  have part := w.writable.sub (b := buffer) (k := n) (Nat.le_refl _) (Nat.add_le_add_left fits _)
  have full := accessiblePrefix_of_accessible k buffer n .Memory_Write (.inr rfl) part.2.1 part.1 w.allocated
  change (Memory.space k).accessiblePrefix k.backing .write buffer.toNat n = n at full
  rwa [show Memory.space k = sp from congrArg (·.getD {}) w.selected] at full

theorem Window.prefix {k sp} (w : Window k sp) : readWritable k sp buffer.toNat 1024 = 1024 :=
  Linux.readPrefix_length_full sp k.backing .write 1024 buffer.toNat (by decide)
    (Linux.readByte?_write_of_accessible w.selected w.writable.2.1)

def advance (terminal : Tty) (n : Nat) := {terminal with inputCursor := terminal.inputCursor + n}

/-- A one-byte musl stdin refill issues a 1,024-byte kernel read. A complete
canonical line fitting in the buffer, including its LF, is copied on the empty
answer list. The input after LF is kept for the next read. -/
theorem execute {k sp args id file terminal} {body : List UInt8} {tail : List Tty.Input}
    (w : Window k sp) (fd : ReadTtyFile k args file id) (seen : k.tty? id = some terminal)
    (slave : terminal.isPtyMaster = false) (canon : terminal.canonical = true)
    (queue : terminal.remainingInput = body.map Tty.Input.byte ++ .lineEnd 10 :: tail)
    (size : args.arg3 = 1024) (addr : args.arg2 = buffer) (small : body.length + 1 ≤ 1024)
    (kvm : k.allKvmReferenced = true) :
    let bytes := body ++ [10]
    let next := advance terminal bytes.length
    next.remainingInput = tail ∧ ∃ b, sp.writeBytes k.backing buffer.toNat bytes = some b ∧
      ∀ answers cpu, Syscalls.execute k 0 args answers cpu = if answers = [] then
        .ok ⟨.returns (BitVec.ofNat 64 bytes.length),({k with backing := b} : KernelData).modifyTty id (fun _ => next),[]⟩
        else .error (.input .extra) := by
  let bytes := body ++ [10]
  have fits : bytes.length ≤ 1024 := by simpa [bytes] using small
  have maxCount : 1024 ≤ maxRwCount := by decide
  have request : args.arg3.toNat = 1024 := by rw [size]; rfl
  have bound : readBound k sp args bytes = bytes.length := by
    rw [readBound,addr,request,w.prefix,transferBound]; omega
  have chunk : readDequeued args.arg3.toNat bytes.length (readBound k sp args bytes) = bytes.length := by
    rw [bound,readDequeued,request,transferBound]; omega
  have accessSize : transferBound args.arg3.toNat bytes.length args.arg3.toNat = bytes.length := by
    rw [request,transferBound]; omega
  have pos : args.arg3.toNat ≠ 0 := by omega
  obtain ⟨avail,input,suffix⟩ := read_line canon queue pos (count := bytes.length) (by simp [bytes])
  obtain ⟨b,store⟩ := Linux.writeBytes_isSome (w.full fits)
    (Linux.showsFileIn_of_noFile (w.anonymous.sub (Nat.le_refl _) (Nat.add_le_add_left fits _)))
  refine ⟨suffix,b,store,?_⟩
  intro answers cpu
  obtain ⟨table,entry,selected,slot,opened,target,readable⟩ := fd
  have access : AccessOk k .write args.arg2.toNat (transferBound args.arg3.toNat bytes.length args.arg3.toNat) := by
    rw [addr,accessSize]; exact AccessOk.of_full w.selected (w.full fits)
  have ran := Linux.read_tty_execute k args answers cpu selected slot opened target readable seen slave canon w.selected
    (by rw [addr,request]; decide) pos avail access (by rw [addr,request]; exact w.anonymous) kvm
    (by rw [chunk]; exact input) (by rw [bound,List.take_length,addr]; exact store)
  have result : readResult bytes (readBound k sp args bytes) = BitVec.ofNat 64 bytes.length := by
    simp [readResult,bound,bytes]
  rw [result] at ran
  exact ran

/-- Every copied byte reads back through the selected address space. The
1,024-byte static buffer lies within one backing page, so its offsets differ. -/
theorem Window.contents {k sp bytes b} (w : Window k sp) (fits : bytes.length ≤ 1024)
    (store : sp.writeBytes k.backing buffer.toNat bytes = some b) :
    ∀ i (hi : i < bytes.length), Memory.byte sp b (buffer.toNat+i) = bytes[i] := by
  apply byte_writeBytes_self store
  · intro i hi
    obtain ⟨m,mapped,perm⟩ := w.writable.2.1 i (by omega)
    obtain ⟨page,backed⟩ := Memory.backed_of_page_permissions perm
    have loc := Memory.location_of_mapping _ _ _ _ mapped backed
    refine ⟨page,(buffer.toNat+i) % BackingStore.pageSize,?_,w.allocated _ _ _ loc⟩
    rwa [show Memory.space k = sp from congrArg (·.getD {}) w.selected] at loc
  · intro i hi j hj different cell left right
    have eq := (Memory.location_offset_eq sp _ cell left).symm.trans (Memory.location_offset_eq sp _ cell right)
    change (0x4177e8 + i) % 4096 = (0x4177e8 + j) % 4096 at eq
    omega

end ProvableZdr.Llama2c.Musl.Stdio.ReadLine
