import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenObjects
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Rows
import ProvableZdr.Gate.Proof.Sub.IoRetry.Frame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Objects preserved by a transfer on a pipe or regular file. An offset or
epoll payload may change while socket wait endpoints keep their values. -/
structure TransferObjects (k u : KernelData) : Prop where
  sockets : u.sockets = k.sockets
  endpoints : ∀ fd, u.sockets.waitSocket? u.openFiles fd = k.sockets.waitSocket? k.openFiles fd
  kept : ∀ id f, k.openFiles.openFiles.get? id = some f → ∃ f', u.openFiles.openFiles.get? id = some f' ∧
    f'.status = f.status ∧ TargetKept f.target f'.target
  absent : ∀ id, k.openFiles.openFiles.get? id = none → u.openFiles.openFiles.get? id = none
  pipes : ∀ p, (k.pipe? p).isSome = true → (u.pipe? p).isSome = true

theorem TransferObjects.same {k u : KernelData} (sock : u.sockets = k.sockets := by rfl)
    (files : u.openFiles = k.openFiles := by rfl)
    (pipes : ∀ p, (k.pipe? p).isSome = true → (u.pipe? p).isSome = true := by intros; assumption) : TransferObjects k u :=
  ⟨sock,fun _ => by rw [sock,files],fun _ f h => ⟨f,by rwa [files],rfl,.inl rfl⟩,
    fun _ h => by rwa [files],pipes⟩

theorem TransferObjects.trans {k m u} (a : TransferObjects k m) (b : TransferObjects m u) : TransferObjects k u := by
  refine ⟨b.sockets.trans a.sockets,fun fd => (b.endpoints fd).trans (a.endpoints fd),?_,
    fun id h => b.absent id (a.absent id h),fun p h => b.pipes p (a.pipes p h)⟩
  intro id f h
  obtain ⟨g,mid,st,tg⟩ := a.kept id f h
  obtain ⟨l,last,status,kind⟩ := b.kept id g mid
  exact ⟨l,last,status.trans st,tg.trans kind⟩


structure TransferFrame (k u : KernelData) : Prop where
  rows : IoRows k u
  objects : TransferObjects k u

theorem TransferFrame.refl (k : KernelData) : TransferFrame k k := ⟨IoRows.same,TransferObjects.same⟩

theorem TransferFrame.trans {k m u} (a : TransferFrame k m) (b : TransferFrame m u) : TransferFrame k u :=
  ⟨a.rows.trans b.rows, a.objects.trans b.objects⟩

instance : Quiet.Handlers.Pre TransferFrame := ⟨TransferFrame.refl,TransferFrame.trans⟩

private theorem of_objects {k u} (r : IoRows k u) (obj : TransferObjects k u) (raw : RawArguments) (only : OnlyVsockSockets k) :
    IoRows k u ∧ IoSockets raw k u ∧ IoDescriptions k u := by
  have row (id) : u.socket? id = k.socket? id := by simp only [KernelData.socket?,obj.sockets]
  refine ⟨r,⟨congrArg SocketTable.nextSocket obj.sockets,fun id _ => row id,
    fun id => congrArg Option.isSome (row id),?_,?_⟩,⟨obj.kept,?_,obj.pipes⟩⟩
  · intro id sock hit
    exact ⟨sock,(row id) ▸ hit,fun _ _ h => h⟩
  · intro w valid
    obtain ⟨v,rfl⟩ := wait_vsock only valid
    exact vsock_valid_of_endpoints v (fun id _ => obj.endpoints id) valid
  · intro id f hit missing
    rw [obj.absent id missing] at hit
    contradiction

/-- The retry prefix changes only the caller's address space and the backing store. -/
theorem TransferFrame.growth {s : KernelState} {tid g} (call : KernelData.PendingSyscall s.external tid)
    (growth : Sub.IoRetry.Grown call.task.space s.external g) (host : g.hostFacts = s.external.hostFacts) :
    TransferFrame s.external g := by
  have tasks (id) : g.task? id = s.external.task? id := by simp only [KernelData.task?,growth.tasks]
  have grownRows : IoRows s.external g := by
    refine ⟨growth.current,fun _ => by simp only [KernelData.process?,growth.processes],growth.exe,?_,
      growth.ident,congrArg (·.nestedPidNamespace) host⟩
    intro caller t on row
    obtain rfl := Option.some.inj (call.selected.symm.trans on)
    obtain rfl := Option.some.inj ((Option.get_mem call.present).symm.trans row)
    exact ⟨fun i _ => tasks i,growth.peers,_,(tasks _).trans row,rfl,rfl,rfl,rfl,fun _ h => .inl h,.inl rfl⟩
  have grownObjects : TransferObjects s.external g := TransferObjects.same growth.sockets growth.openFiles
    (fun _ h => by simpa only [KernelData.pipe?,growth.pipes] using h)
  exact ⟨grownRows,grownObjects⟩

theorem TransferFrame.afterGrowth {s : KernelState} {tid g u} (call : KernelData.PendingSyscall s.external tid)
    (growth : Sub.IoRetry.Grown call.task.space s.external g) (host : g.hostFacts = s.external.hostFacts)
    (frame : TransferFrame g u) (raw : RawArguments) (only : OnlyVsockSockets s.external) :
    IoRows s.external u ∧ IoSockets raw s.external u ∧ IoDescriptions s.external u := by
  have grown :=  TransferFrame.growth call growth host
  exact of_objects (grown.rows.trans frame.rows) (grown.objects.trans frame.objects) raw only

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
