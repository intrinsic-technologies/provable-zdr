import ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
import ProvableZdr.Llama2c.Musl.Stdio.PipeInv
import ProvableZdr.Llama2c.Pipe.ReadPacket
import LinuxUserProofs.VM.UserMemory

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Composition Spec Spec.Llama2c

/-- Decode the scalar read made by musl's single-byte refill. The accessible
    prefix uses the actual source queue length, including an empty queue. -/
theorem refillRequest {l : Launch} {s : KernelState} {e : SyscallEntry} {c : Call} {sp : AddressSpace}
    (native : ReadRequest.Request c (FileKind.buffer stdin .stdin) 0 True (argsOf e.context))
    (file : FileRep s.external stdin .stdin) (selected : s.external.currentSpace? = some sp)
    (mapped : ∀ a p off, Memory.location (Memory.space s.external) a = some (p,off) →
      p < s.external.backing.nextPage) :
    ∃ r : PipeRequest l s e, r.writing = false ∧ r.space = sp ∧ r.buffers = [⟨0x4177e8,1024⟩] := by
  have nr : pipeNumber e = SYS_read := by
    have eq := native.nr
    simp only [callNumber,argsOf_get,ite_true] at eq
    change (e.context.get .rax &&& 0xffffffff) = 0 at eq
    rw [pipeNumber,eq]; rfl
  have raw : callArguments (argsOf e.context) = pipeArgs e := by
    simp only [callArguments,argsOf_get]; rfl
  have fd : (pipeArgs e).arg1 = 0 := raw ▸ native.descriptor
  have addr : (pipeArgs e).arg2 = FileKind.buffer stdin .stdin := raw ▸ native.base
  have count : (pipeArgs e).arg3 = 1024 := raw ▸ native.length
  have buffers : scalarBuffers e = [⟨0x4177e8,1024⟩] := by rw [scalarBuffers,addr,count]; rfl
  refine ⟨⟨sp,selected,false,scalarBuffers e,.read nr fd,?_,by simp,by simp⟩,rfl,rfl,buffers⟩
  rw [buffers]
  refine ⟨?_,trivial⟩
  let n := min 1024 (pipeBytes s l.ports.source).length
  have bound : n ≤ 1024 := Nat.min_le_left ..
  intro positive
  change AddressSpace.isUserRange 0x4177e8 n = true ∧ sp.accessiblePrefix s.external.backing .write 0x4177e8 n = n
  constructor
  · simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by decide, Nat.le_trans bound (by decide)⟩
  · have wr : Writable Img.code s.external (0x4177e8 : BitVec 64) 1024 := file.bufWrite
    have part := wr.sub (b := (0x4177e8 : BitVec 64)) (k := n) (Nat.le_refl _) (Nat.add_le_add_left bound _)
    have full := accessiblePrefix_of_accessible s.external (0x4177e8 : BitVec 64) n .Memory_Write
      (.inr rfl) part.2.1 part.1 mapped
    change (Memory.space s.external).accessiblePrefix s.external.backing .write 0x4177e8 n = n at full
    rwa [show Memory.space s.external = sp from congrArg (·.getD {}) selected] at full

/-- On each accepted reply the returned register value, physical writes and
    remaining queue all refer to the same syscall and decision. -/
theorem acceptedRefill {l : Launch} {s t : KernelState} {e : SyscallEntry} {c : Call} {sp : AddressSpace}
    (pending : PendingPipe l s e) (pipes : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : PipeQuiet s)
    (native : ReadRequest.Request c (FileKind.buffer stdin .stdin) 0 True (argsOf e.context))
    (file : FileRep s.external stdin .stdin) (selected : s.external.currentSpace? = some sp)
    (mapped : ∀ a p off, Memory.location (Memory.space s.external) a = some (p,off) →
      p < s.external.backing.nextPage)
    {as events} (next : Engine.step P s (.reply as) = .next t events) :
    ∃ r : PipeRequest l s e, ∃ q copied value, r.buffers = [⟨0x4177e8,1024⟩] ∧
      events = [] ∧ PipeReturned r as t ∧ Pipe.ReadCopy r as t q copied value ∧
      (Pipe.sourceWrites r copied).map Prod.snd = (pipeBytes s l.ports.source).take copied ∧
      pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop value.toNat := by
  obtain ⟨r,reading,_,buffers⟩ := refillRequest (l:=l) native file selected mapped
  obtain ⟨silent,post,q,copied,value,data⟩ := Pipe.read_accepted pending pipes safe quiet r reading next
  obtain ⟨call,result,observed,reported,_,_,_,_,effect⟩ := post.completed
  obtain ⟨same,observed',reported'⟩ := data.call
  cases Option.some.inj (observed.symm.trans observed')
  cases Option.some.inj (reported.symm.trans reported')
  simp only [reading,Bool.false_eq_true,ite_false] at effect
  exact ⟨r,q,copied,_,buffers,silent,post,data,data.prefix,effect.2⟩

end ProvableZdr.Llama2c.ChatLoop.Prompt
