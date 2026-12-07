import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Entry
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnostic
import ProvableZdr.Llama2c.Pipe.SiteGather

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite

open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Composition Spec.Llama2c WriteRequest

theorem entries_sum (c : Call) : ((entries c).map (·.length)).sum = byteCount c := by
  by_cases empty : pos c = base c <;>
    simp only [entries,empty,ite_true,ite_false,byteCount,bufferVec,callerVec,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero]
  simp [buffered,empty]

private theorem userRange {c k sp bs} (h : Buffers c k sp bs) {v} (mem : v ∈ entries c) :
    AddressSpace.isUserRange v.address v.length = true := by
  by_cases empty : pos c = base c
  · rw [entries,ite_eq_left empty] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact h.source
  · rw [entries,ite_eq_right empty] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact h.pending empty
    · obtain rfl := List.mem_singleton.mp tail
      exact h.source

private theorem mapped {c k sp bs} (h : Buffers c k sp bs) {v} (mem : v ∈ entries c) :
    Pipe.ReadableSegment k sp v := by
  have range := userRange h mem
  intro nz
  have bound : v.address < 2^64 := by
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] at range
    change _ < 2^64
    have limit : AddressSpace.userAddressLimit < 2^64 := by decide
    omega
  let a := BitVec.ofNat 64 v.address
  have addr : a.toNat = v.address := Nat.mod_eq_of_lt bound
  have rd := h.readable v mem
  have full := accessiblePrefix_of_accessible k a v.length .Memory_Read (.inl rfl) rd.2 rd.1 h.allocated
  have same : LinuxUserProofs.Memory.space k = sp := congrArg (fun x : Option AddressSpace => x.getD {}) h.selected
  change (LinuxUserProofs.Memory.space k).accessiblePrefix k.backing .read a.toNat v.length = v.length at full
  exact ⟨range,by simpa only [same,addr] using full⟩

/-- Use the checkpoint diagnostic's charged request at the native callback.
    The actual musl array supplies the vector addresses and readable payload. -/
theorem diagnosticTurn {l s e c sp bs p n trailing} (device : PipeDevice l) (pending : PendingPipe l s e)
    (frame : PipeFrame l s) (safe : Safe l.initial s l.tid l.ports) (quiet : PipeQuiet s)
    (h : Buffers c s.external sp bs) (store : Concrete.KernelStore s)
    (nr : pipeNumber e = SYS_writev) (fd : (pipeArgs e).arg1 = 2)
    (vec : (pipeArgs e).arg2 = iovAddr c) (cnt : (pipeArgs e).arg3 = iovCount c)
    (shape : entries c = Llama2c.ReadCheckpoint.diagnosticBuffers p n trailing)
    (short : n ≤ 22) (reserve : (pipeBytes s l.ports.sink).length + stdoutPending s + n ≤ Spec.Llama2c.outMax) :
    ∃ r : PipeRequest l s e, PipeTurn r := by
  have head : (⟨p.toNat,n⟩ : UserBuffer) ∈ entries c := by rw [shape]; exact List.mem_cons_self
  have rd := h.readable _ head
  have range := userRange h head
  have arity : (entries c).length = (pipeArgs e).arg3.toNat := by
    rw [cnt]; unfold entries iovCount; split <;> rfl
  have low : AddressSpace.isUserRange (iovAddr c).toNat (16*(entries c).length) = true := by
    have := h.low
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]
    omega
  obtain ⟨r⟩ := Llama2c.ReadCheckpoint.diagnosticRequest (l:=l) (p:=p) (n:=n) (trailing:=trailing) nr fd (by simpa only [← shape] using arity) store h.selected
    (by simpa only [vec, ← shape] using h.atVec) (by simpa only [vec, ← shape] using low) (by simpa using rd) range short reserve
  exact ⟨r,device.transfer pending frame safe quiet r⟩

private theorem segmentData {k sp v} (read : Pipe.ReadableSegment k sp v) :
    Pipe.segmentBytes k sp v = (sp.readPrefix k.backing .read v.address v.length).bytes := by
  by_cases z : v.length = 0
  · simp only [Pipe.segmentBytes,z]; rfl
  · obtain ⟨range,full⟩ := read z
    simpa [AddressSpace.readBytes,full,guard,Pipe.segmentBytes] using Pipe.copy_bytes range full

theorem gather {c k sp bs} (h : Buffers c k sp bs) (pos : 0 < byteCount c) :
    ∃ segments, ∀ growths cpu tail fault, let ctx : Context := ⟨k,tail,[],growths,cpu⟩
      (readBuffers (entries c) (byteCount c) fault).run ctx = Pipe.gatherPacket bs segments fault ctx := by
  have contents {vs data} (rep : Contents k sp vs data) (read : ∀ b ∈ vs, Pipe.ReadableSegment k sp b) :
      vs.flatMap (Pipe.segmentBytes k sp) = data := by
    induction rep with
    | nil => rfl
    | @cons v vs bs tail size copied rest ih =>
      simp only [List.flatMap_cons,segmentData (read v (by simp)),copied,ih (fun b mem => read b (by simp [mem]))]
  have bytes := contents h.contents (fun _ mem => mapped h mem)
  have total := entries_sum c
  by_cases empty : WriteRequest.pos c = base c
  · have eqn : entries c = [callerVec c] := ite_eq_left empty
    rw [eqn] at bytes total ⊢
    have avail := mapped h (v:=callerVec c) (by rw [eqn]; simp)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] at total bytes
    exact ⟨1,fun g cpu tail fault => by
      simpa only [←total,←bytes] using Pipe.gather_one_exact k sp _ h.selected avail (by omega) g cpu tail fault⟩
  · have eqn : entries c = [bufferVec c,callerVec c] := ite_eq_right empty
    rw [eqn] at bytes total ⊢
    have left := mapped h (v:=bufferVec c) (by rw [eqn]; simp)
    have right := mapped h (v:=callerVec c) (by rw [eqn]; simp)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] at total bytes
    exact ⟨_,fun g cpu tail fault => by
      simpa only [←total,←bytes] using Pipe.gather_pair_exact k sp _ _ h.selected left right g cpu tail fault⟩

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
