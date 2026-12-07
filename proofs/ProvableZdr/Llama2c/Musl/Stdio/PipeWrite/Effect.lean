import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Entry
import ProvableZdr.Llama2c.Musl.Stdio.WriteAfter

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Pipe

/-- Import faults never reach the pipe handler. Once it starts, both its
    successful and failed nonempty writes publish a queue and wake readers. -/
inductive Effect (k : KernelData) (id : PipeId) (bytes : List UInt8) : BitVec 64 → KernelData → Prop where
  | importFault : Effect k id bytes Errno.EFAULT.result k
  | empty (nil : bytes = []) : Effect k id bytes 0 k
  | full {q} (found : k.pipe? id = some q) :
      Effect k id bytes (BitVec.ofNat 64 bytes.length) (afterWrite k id (putBytes q bytes))
  | noMemory {q} (found : k.pipe? id = some q) :
      Effect k id bytes Errno.ENOMEM.result (afterWrite k id q)
  | copyFault {q} (found : k.pipe? id = some q) :
      Effect k id bytes Errno.EFAULT.result (afterWrite k id (faultPipe q bytes.length))

theorem Effect.classify {k id bs raw out c} (h : Effect k id bs raw out)
    (size : WriteRequest.byteCount c = bs.length) :
    Musl.ErrorResult raw ∨ raw = WriteRequest.buffered c + WriteRequest.count c := by
  cases h with
  | importFault | noMemory | copyFault => exact .inl (Musl.errorResult_result _)
  | empty nil =>
    rw [nil] at size
    exact .inr ((show (0 : Ptr) = BitVec.ofNat 64 (WriteRequest.byteCount c) by rw [size]; rfl).trans
      (WriteRequest.remainingWord c))
  | full => exact .inr (size ▸ WriteRequest.remainingWord c)

theorem Effect.memory {k id bs raw out} (h : Effect k id bs raw out) :
    out.current = k.current ∧ out.tasks = k.tasks ∧ out.spaces = k.spaces ∧
    out.processes = k.processes ∧ out.backing = k.backing ∧ out.currentTask? = k.currentTask? ∧
    out.currentSpace? = k.currentSpace? := by
  cases h <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Effect.noKvm {k id bs raw out} (h : Effect k id bs raw out) (plain : NoKvm k) : NoKvm out := by
  have published (q : LinuxUser.Pipe) : NoKvm (afterWrite k id q) := by
    let u := {k with pipes := k.pipes.insert id q}
    exact noKvm_epolls (show NoKvm u from ⟨plain.files,plain.vms⟩) _
  cases h <;> first | exact plain | exact published _

theorem Effect.timers {k id bs raw out} (h : Effect k id bs raw out) : armedCount out = armedCount k := by
  have published (q : LinuxUser.Pipe) : armedCount (afterWrite k id q) = armedCount k :=
    armedCount_mapEpolls ({k with pipes := k.pipes.insert id q}) _
  cases h <;> first | rfl | exact published _

theorem Effect.restart {k id bs raw out} (h : Effect k id bs raw out)
    (small : bs.length ≤ maxRwCount) : Errno.restartCode? raw = none := by
  cases h <;> first | decide | exact restartCode?_ofNat small

/-- The packet retains its oracle tail and its exact epoll/queue update in
    every accepted case. Rejected selectors are ordinary invalid input. -/
theorem packet {k : KernelData} {id q} {bytes : List UInt8} (found : k.pipe? id = some q)
    (segments : Nat) (answers : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    let ctx : Context := ⟨k,answers,[],growths,cpu⟩
    let run := writePacket ctx id q bytes.length segments bytes
    run = .error (.input .invalid) ∨ ∃ raw out rest, Effect k id bytes raw out ∧
      run = .ok (.returns raw,⟨out,rest,[],growths,cpu⟩) := by
  intro ctx run
  cases choice : writeChoice answers with
  | invalid => exact .inl (by simp [run,ctx,writePacket,choice])
  | memory rest =>
    by_cases fresh : q.mergeLength bytes.length = 0 ∧ q.cachedPages = 0
    · exact .inr ⟨_,_,rest,.noMemory found,by simp only [run,ctx,writePacket,choice,if_pos fresh]; rfl⟩
    · exact .inl (by simp [run,ctx,writePacket,choice,fresh])
  | gather fault rest =>
    cases fault with
    | none => exact .inr ⟨_,_,rest,.full found,by simp only [run,ctx,writePacket,choice]; rfl⟩
    | some i =>
      by_cases copy : i < segments
      · exact .inr ⟨_,_,rest,.copyFault found,by simp only [run,ctx,writePacket,choice,if_pos copy]; rfl⟩
      · exact .inl (by simp [run,ctx,writePacket,choice,copy])

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
