import ProvableZdr.Gate.Proof.Machine.Extra.ReplyCopy
import ProvableZdr.Gate.Proof.Machine.ProcessMappings
import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.Proof.Machine.ChildHandlers
import ProvableZdr.Gate.Proof.Files.Dispatch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- An edit of the current task's mappings can allocate pages. Every address-space
row with a different ID stays exactly as it was, even on an error return. -/
private structure Mapping (k u : KernelData) (sid : AddressSpaceId) : Prop where
  memory : Procs.MemoryFrame k u
  peers : ∀ peer, sid ≠ peer → u.space? peer = k.space? peer

private theorem Mapping.kernel {k u sid} (old : Mapping k u sid) :
    u = {k with spaces := u.spaces, backing := u.backing, time := u.time} := by
  obtain ⟨mem,_⟩ := old
  cases mem
  rfl

private theorem Mapping.refl (k : KernelData) (sid) : Mapping k k sid :=
  ⟨.refl _,fun _ _ => rfl⟩

private theorem Mapping.modify {k u sid} (old : Mapping k u sid) (f : AddressSpace → AddressSpace) :
    Mapping k (u.modifySpace sid f) sid := by
  refine ⟨old.memory.trans (.modifySpace ..),?_⟩
  intro peer ne
  simpa [KernelData.modifySpace,KernelData.space?,Std.TreeMap.getElem?_modify,ne] using old.peers peer ne

private theorem Mapping.fresh {k u sid} (old : Mapping k u sid) (a n perm) :
    Mapping k (u.mapFreshPages sid a n perm) sid := by
  refine ⟨old.memory.trans (.fresh ..),?_⟩
  intro peer ne
  simpa [KernelData.mapFreshPages,KernelData.allocateZeroed,KernelData.allocate,KernelData.modifySpace,KernelData.space?,Std.TreeMap.getElem?_modify,ne] using
    old.peers peer ne

private theorem protect (k : KernelData) (sid sp args choice) :
    Mapping k (Memory.Mprotect.effect k sid sp args choice).kernel sid := by
  have source := Mapping.refl k sid
  unfold Memory.Mprotect.effect Memory.Mprotect.protect
  repeat' first | exact source | exact source.modify _ | exact (source.modify _).modify _ | split

private theorem unmap {sp} (k : KernelData) (sid args) (choice : Memory.Munmap.Choice sp args) :
    Mapping k (Memory.Munmap.effect k sid args choice).kernel sid := by
  have source := Mapping.refl k sid
  cases choice <;> cases valid : Memory.Munmap.valid args <;>
    simp only [Memory.Munmap.effect,valid,Bool.false_eq_true,ite_false,ite_true,Effect.returning] <;>
    first | exact source | exact source.modify _

private theorem mapping_result {k : KernelData} {t : Task} {nr raw a cpu r}
    (active : k.currentTask? = some t) (free : VM.NoKvm k) (number : nr = 10 ∨ nr = 11 ∨ nr = 12)
    (ran : Syscalls.execute k nr raw a cpu = .ok r) :
    ∃ value, r.outcome = .returns value ∧ ReplyCopy.Frame k r.kernel t.space := by
  have finish {body : RawArguments → SysM (BitVec 64)}
      (which : catalog.lookup nr = some (Handler.returning body))
      (writes : ∀ {last v}, (body raw).run ⟨k,a,[],none,cpu⟩ = .ok (v,last) → Mapping k last.kernel t.space)
      (exe : ∀ id, (r.kernel.space? id).bind (·.executable) = (k.space? id).bind (·.executable)) :
      ∃ value, r.outcome = .returns value ∧ ReplyCopy.Frame k r.kernel t.space := by
    obtain ⟨v,last,space,post,act,returned,sweep,final⟩ := Files.dispatch_return which ran
    have mapped := writes act
    have clean : VM.NoKvm last.kernel := by rw [mapped.kernel]; exact ⟨free.files,free.vms⟩
    change Kvm.releaseUnheld space last = .ok ((),post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
    refine ⟨v,returned,⟨?_,exe,final ▸ mapped.peers⟩⟩
    rw [final,mapped.kernel]
  rcases number with rfl | rfl | rfl
  · apply finish (body := fun raw => Memory.Mprotect.execute (.decode raw)) rfl _ (Handlers.mprotect ran).1.replied.exe
    intro last v act
    exact mprotect_result_at (P := fun u => Mapping k u t.space) (fun task sp choice found => by
      cases Option.some.inj (found.symm.trans active)
      exact protect ..) act
  · apply finish (body := fun raw => Memory.Munmap.execute (.decode raw)) rfl _ (Handlers.munmap ran).1.replied.exe
    intro last v act
    exact munmap_result_at (P := fun u => Mapping k u t.space) (fun task sp choice found => by
      cases Option.some.inj (found.symm.trans active)
      exact unmap ..) act
  · apply finish (body := fun raw => Memory.Brk.execute (.decode raw)) rfl _ (Handlers.brk ran).1.replied.exe
    intro last v act
    apply Procs.break_body_at (S := fun u => Mapping k u t.space) (Mapping.refl k t.space) _ _ act
    · intro task found u f old
      cases Option.some.inj (found.symm.trans active)
      exact old.modify f
    · intro task found u a n perm old
      cases Option.some.inj (found.symm.trans active)
      exact old.fresh a n perm

/-- mprotect, munmap and brk preserve every wait saved in a peer address space. -/
theorem mapping_reply_step {h s u w tid answers es r nr} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid) (number : nr = 10 ∨ nr = 11 ∨ nr = 12)
    (ran : Syscalls.execute s.external nr (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨_,returned,mapping⟩ := mapping_result (ReplyCopy.current_of_growth .refl call) mi.pid1.noKvm number ran
  exact ReplyCopy.Frame.finish inv stop mi noStart call returned .refl mapping done_

/-- PID 1's one `mmap` asks for a fixed page at `0x800000000000`, past the user range. It
fails with `ENOMEM` and leaves the kernel as it was. -/
theorem pid1_mmap_reply_step {h s u w answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external pid1)
    (args : Memory.Mmap.Arguments.decode (Engine.syscallArguments call.entry.context) =
      ⟨0x800000000000,0x1000,0,0x100022,0xffffffffffffffff,0⟩)
    (ran : Syscalls.execute s.external 9 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have which : catalog.lookup 9 = some (Handler.returning fun raw =>
      Memory.Mmap.execute (Memory.Mmap.Arguments.decode raw)) := rfl
  obtain ⟨v,last,space,post,act,returned,sweep,final⟩ := Files.dispatch_return which ran
  change (Memory.Mmap.execute (Memory.Mmap.Arguments.decode _)).run _ = _ at act
  rw [args] at act
  have same : last.kernel = s.external := gate_mmap_body act
  have clean : VM.NoKvm last.kernel := by rw [same]; exact mi.pid1.noKvm
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  refine ReplyCopy.Frame.finish inv stop mi noStart call returned .refl ⟨?_,?_,?_⟩ done_
  · rw [final,same]
  · intro id; rw [final,same]
  · intro peer _; rw [final,same]

end ProvableZdr.Gate.Proof.Extra.KernelStop
