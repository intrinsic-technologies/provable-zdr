import ProvableZdr.Llama2c.Pipe.SourceTransfer
import ProvableZdr.Llama2c.Pipe.WriteExact

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

def afterWrite (k : KernelData) (id : PipeId) (q : LinuxUser.Pipe) : KernelData :=
  ({k with pipes := k.pipes.insert id q} : KernelData).notifyPipeReaders id (Poll.readableMask.setWidth 32)

/-- A write keeps the pipe's readers held outside the model (lean-x86). -/
theorem putBytes_readers (q : LinuxUser.Pipe) (bytes : List UInt8) :
    (putBytes q bytes).externalReaders = q.externalReaders := by
  unfold putBytes LinuxUser.Pipe.merge
  split
  · rfl
  · split <;> rfl

theorem faultPipe_readers (q : LinuxUser.Pipe) (n : Nat) :
    (faultPipe q n).externalReaders = q.externalReaders := by
  unfold faultPipe; split <;> rfl

private theorem write_post {l s e} (r : PipeRequest l s e) (write : r.writing = true)
    (frame : PipeFrame l s) (noKvm : NoKvm s.external) {q next : LinuxUser.Pipe}
    (queue : s.external.pipe? l.ports.sink = some q) (packed : Packed next)
    (readers : next.externalReaders = q.externalReaders) {v : BitVec 64}
    (size : v.toInt.toNat ≤ (r.buffers.map (·.length)).sum) (len : v.toInt.toNat ≤ r.bytes.length)
    (data : next.buffers.flatMap (·.bytes) = q.buffers.flatMap (·.bytes) ++ r.bytes.take v.toInt.toNat) :
    let k := afterWrite s.external l.ports.sink next
    PipeEffects s.external k ∧ PipeFrame l {s with external := k} ∧ NoKvm k ∧ QueueReturn r k v := by
  intro k
  let u := {s.external with pipes := s.external.pipes.insert l.ports.sink next}
  have phys : PipeEffects s.external k := (PipeEffects.store s.external s.external.backing u.pipes
    (KeepsReaders.insert queue readers)).trans (PipeEffects.epolls u _)
  have plain : NoKvm u := ⟨noKvm.files,noKvm.vms⟩
  have plain' : NoKvm k := noKvm_epolls plain _
  have sink : k.pipe? l.ports.sink = some next := by simp [KernelData.pipe?,k,afterWrite,KernelData.notifyPipeReaders]
  have source : k.pipe? l.ports.source = s.external.pipe? l.ports.source := by
    change (s.external.pipes.insert l.ports.sink next).get? l.ports.source = _
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    simp [Ne.symm l.ok.distinct, KernelData.pipe?]
  refine ⟨phys,phys.frame frame (source ▸ frame.source) ⟨_,sink,packed⟩,plain',size,?_⟩
  simpa only [write,ite_true,pipeBytes,sink,queue,source,Option.map_some,Option.getD_some,and_true] using
    And.intro len data

private theorem packed_same {q u : LinuxUser.Pipe} (h : Packed q) (eq : u.buffers = q.buffers) : Packed u := by
  obtain ⟨off,occ⟩ := h
  cases q; cases u; cases eq; exact ⟨off,occ⟩

/-- A packet classification and its physical post, uniform across CPU descriptions.
The explicit accepted branch supplies the exact remaining oracle tail. -/
theorem sink_packet {l s e} (r : PipeRequest l s e) (write : r.writing = true)
    (frame : PipeFrame l s) (noKvm : NoKvm s.external) {q : LinuxUser.Pipe}
    (queue : s.external.pipe? l.ports.sink = some q) (packed : Packed q)
    (size : r.bytes.length = (r.buffers.map (·.length)).sum) (pos : 0 < r.bytes.length)
    (small : r.bytes.length ≤ LinuxUser.Pipe.pageSize) (segments : Nat) (as : List Answer) :
    let packet cpu := writePacket ⟨s.external,as,[],some [],cpu⟩ l.ports.sink q r.bytes.length segments r.bytes
    (∀ cpu, packet cpu = .error (.input .invalid)) ∨
    ∃ v k tail, PipeEffects s.external k ∧ PipeFrame l {s with external := k} ∧ NoKvm k ∧
      Errno.restartCode? v = none ∧ QueueReturn r k v ∧
      ∀ cpu, packet cpu = .ok (.returns v,⟨k,tail,[],some [],cpu⟩) := by
  intro packet
  have fail {v : BitVec 64} {next : LinuxUser.Pipe} (eq : next.buffers = q.buffers)
      (readers : next.externalReaders = q.externalReaders) (zero : v.toInt.toNat = 0) :=
    write_post r write frame noKvm queue (packed_same packed eq) readers
      (show v.toInt.toNat ≤ _ by rw [zero]; exact Nat.zero_le _) (show v.toInt.toNat ≤ _ by rw [zero]; exact Nat.zero_le _)
      (by rw [eq,zero]; simp)
  cases choice : writeChoice as with
  | invalid => exact .inl (fun cpu => by simp [packet,writePacket,choice])
  | memory rest =>
    by_cases fresh : q.mergeLength r.bytes.length = 0 ∧ q.cachedPages = 0
    · have data := fail (next := q) rfl rfl (v := Errno.ENOMEM.result) (by decide)
      exact .inr ⟨_,_,rest,data.1,data.2.1,data.2.2.1,by decide,data.2.2.2,fun cpu => by
        simp only [packet,writePacket,choice,fresh]; rfl⟩
    · exact .inl (fun cpu => by simp [packet,writePacket,choice,fresh])
  | gather seg rest =>
    cases seg with
    | none =>
      have bound : r.bytes.length ≤ maxRwCount := Nat.le_trans small (by decide)
      have num := signed_count bound
      have pk := (short_copy packed r.bytes pos small).1
      have data := write_post r write frame noKvm queue pk (putBytes_readers q r.bytes)
        (by rw [num,size]; exact Nat.le_refl _) (by rw [num]; exact Nat.le_refl _) (by rw [num,List.take_length]; exact putBytes_bytes q r.bytes)
      exact .inr ⟨_,_,rest,data.1,data.2.1,data.2.2.1,restartCode?_ofNat bound,data.2.2.2,fun cpu => by
        simp only [packet,writePacket,choice]; rfl⟩
    | some i =>
      by_cases inside : i < segments
      · have eq : (faultPipe q r.bytes.length).buffers = q.buffers := by unfold faultPipe; split <;> rfl
        have data := fail eq (faultPipe_readers q _) (v := Errno.EFAULT.result) (by decide)
        exact .inr ⟨_,_,rest,data.1,data.2.1,data.2.2.1,by decide,data.2.2.2,fun cpu => by
          simp only [packet,writePacket,choice,inside,ite_true]; rfl⟩
      · exact .inl (fun cpu => by simp [packet,writePacket,choice,inside])

end ProvableZdr.Llama2c.Pipe
