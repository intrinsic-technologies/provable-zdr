import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWriteReply
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.WritePipes
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Llama2c.Pipe.WriteExact

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Contracts.Attempt

private theorem okBind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl

private def FullWrite (k : KernelData) (id : PipeId) (count : BitVec 64) (bytes : List UInt8) (op : SysM Outcome) :=
  ∀ {ctx last : Context}, ctx.kernel = k → op.run ctx = .ok (.returns count,last) →
    last.kernel.pipe? id = some (({} : LinuxUser.Pipe).push bytes)

private theorem gather_fault {c : Context} {space : AddressSpace} {n : Nat} {bytes : List UInt8}
    (size : 1 ≤ n ∧ n ≤ 0x3fe)
    (access : (checkUserAccess .read 0x447bb0 n).run c = .ok ((),c))
    (vm : c.kernel.currentSpace? = some space)
    (read : space.readBytes c.kernel.backing 0x447bb0 n = some bytes) (fault : Option Nat) :
    (readBuffers [⟨0x447bb0,n⟩] n fault).run c =
      match fault with
      | none => .ok (some bytes,c)
      | some 0 => .ok (none,c)
      | some (_+1) => .error (.input .invalid) := by
  cases fault with
  | none =>
    exact (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkFill ProvableZdr.Gate.Proof.Pid1Prov.gatherInput)
      size access vm read
  | some j =>
    have positive : (n == 0) = false := by simp; omega
    have user : AddressSpace.isUserRange 0x447bb0 n = true := by
      unfold AddressSpace.isUserRange AddressSpace.userAddressLimit BackingStore.pageSize
      apply decide_eq_true; omega
    have base : ∀ j, ((some (j+1) : Option Nat) == some 0) = false := by simp
    cases j <;> simp only [readBuffers,List.forIn_cons,List.forIn_nil,positive,Bool.false_eq_true,
      ite_false,Nat.min_self,StateT.run_bind,access,okBind,beq_self_eq_true,base,
      ite_true,Option.isSome_some,StateT.run_get,getAddressSpace,vm,user,read,pure_bind,StateT.run_pure] <;> rfl

/-- `Pipe.pipeOf` (private there): the pipe of `id`. -/
private def lookupPipe (id : PipeId) : SysM LinuxUser.Pipe := do
  let some q := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
  return q

private theorem lookupPipe_found (ctx : Context) {id q} (found : ctx.kernel.pipe? id = some q) :
    (lookupPipe id).run ctx = .ok (q, ctx) := by
  simp only [lookupPipe,StateT.run_bind,StateT.run_get,pure_bind,found]
  rfl

private theorem pipe_full {k : KernelData} {id : PipeId} {count : BitVec 64} {bytes : List UInt8}
    (file : OpenFileId) (opened : OpenFile) (size : 1 ≤ count.toNat ∧ count.toNat ≤ 0x3fe)
    (empty : k.pipe? id = some {}) (reader : k.pipeHasReader id = true)
    (gather : ∀ c : Context, c.kernel = k → ∀ fault,
      (readBuffers [⟨0x447bb0,count.toNat⟩] count.toNat fault).run c =
        match fault with
        | none => .ok (some bytes,c)
        | some 0 => .ok (none,c)
        | some (_+1) => .error (.input .invalid)) :
    FullWrite k id count bytes (Syscalls.Pipe.write file opened id 0x447bb0 count) := by
  have bound : min count.toNat Files.maxRwCount = count.toNat := by unfold Files.maxRwCount; omega
  have nz : (count.toNat == 0) = false := by simp; omega
  have chunks := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
    ProvableZdr.Gate.Proof.Launch.empty_pipe_writeChunks) size
  have merge (n : Nat) : ({} : LinuxUser.Pipe).mergeLength n = 0 := rfl
  have oom : Errno.ENOMEM.result ≠ count := by
    intro eq; have huge : 0x3fe < Errno.ENOMEM.result.toNat := by decide
    rw [eq] at huge; omega
  have fault : Errno.EFAULT.result ≠ count := by
    intro eq; have huge : 0x3fe < Errno.EFAULT.result.toNat := by decide
    rw [eq] at huge; omega
  intro ctx last same ran
  have found : ctx.kernel.pipe? id = some {} := same ▸ empty
  have hasReader : ctx.kernel.pipeHasReader id = true := same ▸ reader
  have gather' (tail : List Answer) (fault : Option Nat) :
      (readBuffers [⟨0x447bb0,count.toNat⟩] count.toNat fault).run {ctx with answers := tail} =
        Llama2c.Pipe.gatherPacket bytes 1 fault {ctx with answers := tail} := by
    rw [gather {ctx with answers := tail} same]
    rcases fault with _ | _ | _ <;> rfl
  -- lean-x86: the pass reads the reply's choice (`WriteChoice.read`) before it copies
  -- its single chunk, as in `Llama2c.Pipe.packet_write`; the empty pipe has no outside
  -- reader, so the description's `O_DIRECT` is never tested.
  have run : (Syscalls.Pipe.write file opened id 0x447bb0 count).run ctx =
      Llama2c.Pipe.writePacket ctx id {} count.toNat 1 bytes := by
    -- The reading of a single-chunk `WriteChoice.read`.
    have choiceRead := privconst% ProvableZdr.Llama2c.Pipe.WriteExact ProvableZdr.Llama2c.Pipe.choice_read
    simp only [Syscalls.Pipe.write,bound,nz,Bool.false_eq_true,ite_false]
    change (lookupPipe id >>= _).run ctx = _
    rw [StateT.run_bind,lookupPipe_found _ found,okBind]
    simp -zeta only [StateT.run_bind,StateT.run_get,pure_bind,chunks]
    extract_lets +lift kernel wasEmpty chunks' merges
    simp only [kernel,hasReader,Bool.not_true,Bool.false_eq_true,ite_false,StateT.run_bind,chunks',
      List.length_singleton,choiceRead]
    cases choice : Llama2c.Pipe.writeChoice ctx.answers with
    | invalid => simp only [Llama2c.Pipe.writePacket,choice]; rfl
    | memory tail =>
      simp +zetaDelta [Llama2c.Pipe.writePacket,choice,List.zipIdx,List.forIn_cons,StateT.run_bind,merge,
        okBind] <;> rfl
    | gather fault tail =>
      cases fault with
      | none =>
        simp +zetaDelta [Llama2c.Pipe.writePacket,choice,List.zipIdx,List.forIn_cons,StateT.run_bind,merge,
          show (0x447bb0 : BitVec 64).toNat = 0x447bb0 by decide,gather',Llama2c.Pipe.gatherPacket,okBind,
          Llama2c.Pipe.putBytes] <;> rfl
      | some i =>
        by_cases inside : i < 1 <;>
          simp +zetaDelta [Llama2c.Pipe.writePacket,choice,List.zipIdx,List.forIn_cons,StateT.run_bind,merge,
            inside,show (0x447bb0 : BitVec 64).toNat = 0x447bb0 by decide,gather',Llama2c.Pipe.gatherPacket,
            okBind,Llama2c.Pipe.faultPipe] <;> rfl
  rw [run] at ran
  unfold Llama2c.Pipe.writePacket at ran
  split at ran
  · cases ran
  · split at ran
    · exact (oom (Outcome.returns.inj (Prod.mk.inj (Except.ok.inj ran)).1)).elim
    · cases ran
  · have finalEq := (Prod.mk.inj (Except.ok.inj ran)).2
    subst finalEq
    rw [Llama2c.Pipe.published_lookup,Llama2c.Pipe.putBytes,if_pos (merge _)]
    rfl
  · split at ran
    · exact (fault (Outcome.returns.inj (Prod.mk.inj (Except.ok.inj ran)).1)).elim
    · cases ran

/-- An accepted full input write leaves the rendered request as the single buffer
of the queue, for every reply answer list. Each injected failure on this single
chunk either returns a negative errno or rejects the reply. -/
theorem inputWrite_reply_row {h s w u es answers input fd count req} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pend : Launch.PendingPipeWrite input fd count s)
    (step : Engine.step P s (.reply answers) = .next u es) (full : u.regValue .rax = count)
    (rendered : s.external.currentSpace?.bind (fun sp => sp.readBytes s.external.backing 0x447bb0 count.toNat) =
      some (lines req).toList) :
    u.external.pipe? input = some (({} : LinuxUser.Pipe).push (lines req).toList) := by
  obtain ⟨mid,raw,pipes⟩ := inputWrite_reply inv mi pend step
  obtain ⟨c,_,_⟩ := pend.call
  let ctx : Context := ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩
  obtain ⟨file,opened,lower⟩ := Pid1OpenSites.Marker.write_exec_eq inv (call := c) pend.countPos pend.pipe0 ctx rfl
  change (Write.execute _).run ctx = _ at raw
  rw [full,lower] at raw
  have size := pend.countPos
  have within : 0x447bb0 + count.toNat ≤ (0x447bb0 / BackingStore.pageSize + 1) * BackingStore.pageSize := by
    unfold BackingStore.pageSize; omega
  obtain ⟨space,_,_,mapped,_,_,_,_,_,_,readable,_,noPast,_⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.bss_page_props)
      inv 0x447bb0 count.toNat (by decide) (by omega) (by omega) within
  have held : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have current : s.external.currentTask? = some c.task := by simp [KernelData.currentTask?,c.selected,held]
  have sid := inv.endpoint.refined.machine.images.taskSpace c.task held
  have vm : s.external.currentSpace? = some space := by simp [KernelData.currentSpace?,current,sid,mapped]
  rw [vm,Option.bind_some] at rendered
  have result := pipe_full (id := input) (bytes := (lines req).toList) file opened size pend.pipe0.pipeEmpty
    pend.pipe0.pipeHasReader (fun t same fault => gather_fault (c := t) (space := space) size
      ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.checkUserAccess_noop_prep)
        (c := t) (task := c.task) (space := space) (by rw [same]; exact current) sid
        (by rw [same]; exact mapped) (by rw [same]; exact readable) (by rw [same]; exact noPast))
      (by rw [same]; exact vm) (by rw [same]; exact rendered) fault) (ctx := ctx) rfl raw
  change u.external.pipes.get? input = _
  rw [pipes]
  exact result

/-- A queue holding one fresh buffer has that buffer's bytes. -/
theorem pipeBytes_of_push {s : KernelState} {id : PipeId} {bytes : List UInt8}
    (row : s.external.pipe? id = some (({} : LinuxUser.Pipe).push bytes)) :
    Llama2c.pipeBytes s id = bytes := by
  simp [Llama2c.pipeBytes,row,LinuxUser.Pipe.push]

/-- A queue holding one fresh buffer has at most one buffer. -/
theorem chunk_of_push {s : KernelState} {id : PipeId} {bytes : List UInt8}
    (row : s.external.pipe? id = some (({} : LinuxUser.Pipe).push bytes)) :
    ∃ p, s.external.pipe? id = some p ∧ p.buffers.length ≤ 1 :=
  ⟨_,row,by simp [LinuxUser.Pipe.push]⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
