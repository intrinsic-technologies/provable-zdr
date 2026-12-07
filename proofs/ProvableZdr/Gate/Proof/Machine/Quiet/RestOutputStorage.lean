import ProvableZdr.Gate.Proof.Machine.Quiet.RestCopyLayout
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationReply

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Facts needed between native copies in a single PID-1 handler body. -/
structure OutputStorage (base k : KernelData) : Prop where
  image : ImageStorage base k
  valid : ParentBssValid k
  cur : k.current = some pid1
  free : VM.NoKvm k

namespace OutputStorage

theorem start {k : KernelData} (pk : PrefixData k) (cur : k.current = some pid1) : OutputStorage k k :=
  ⟨.same rfl rfl,pk.bssValid,cur,pk.noKvm⟩

theorem copy {base k u : KernelData} {a bytes} (old : OutputStorage base k)
    (done_ : k.copyToUser a bytes = some u) : OutputStorage base u := by
  obtain ⟨valid,_,_,_,_,cur,_,files,_,kvm,_,_⟩ := old.valid.copyToUser_parent old.cur done_
  exact ⟨old.image.trans (.copy old.valid old.cur done_),valid,cur.trans old.cur,
    fun id f found => old.free.files id f (files ▸ found),kvm ▸ old.free.vms⟩

theorem write {base : KernelData} (a bytes full) :
    Proof.Files.WriteActions.KernelKeeps (OutputStorage base) (writeUserBytes a bytes full) := by
  intro ctx last ok old ran
  rcases ForkHistory.writeUserBytes_effect ran with ⟨_,same⟩ | ⟨_,_,copied,_⟩
  · exact same ▸ old
  · exact old.copy copied

theorem same {base k u : KernelData} (old : OutputStorage base k)
    (vm : u.spaces = k.spaces) (store : u.backing = k.backing)
    (home : ∀ t, u.task? pid1 = some t → t.space = ⟨0⟩)
    (current : u.current = k.current) (free : VM.NoKvm u) : OutputStorage base u := by
  have stable : u.space? = k.space? := by funext id; simp only [KernelData.space?,vm]
  refine ⟨old.image.trans (.same vm store),⟨home,?_,?_,?_,?_,?_⟩,current.trans old.cur,free⟩
  · intro a bss
    simpa only [stable,store] using old.valid.bssMapping a bss
  · simpa only [stable,store] using old.valid.allocated
  · simpa only [stable] using old.valid.unique
  · simpa only [stable] using old.valid.forkRegions
  · simpa only [stable] using old.valid.stackUnique

theorem random {base : KernelData} (args : Getrandom.Arguments) :
    Proof.Files.WriteActions.KernelKeeps (OutputStorage base) (Getrandom.execute args) :=
  Procs.random_body_preserves_copy (fun old done_ => old.copy done_)
    (fun old => old.same rfl rfl old.valid.pid1Space rfl ⟨old.free.files,old.free.vms⟩) args

theorem clock {base : KernelData} (args : Time.ClockGettime.Arguments) :
    Proof.Files.WriteActions.KernelKeeps (OutputStorage base) (Time.ClockGettime.execute args) := by
  apply Procs.clock_body_of_writes (property := OutputStorage base) args _ write
  · intro k pid f old _ _
    exact old.same rfl rfl old.valid.pid1Space rfl ⟨old.free.files,old.free.vms⟩
  · intro value c last ok old ran
    obtain ⟨tid,t,cur,row,post⟩ := Contracts.Attempt.modifyCurrentTask_run ran
    obtain rfl := Option.some.inj (cur.symm.trans old.cur)
    rw [post]
    refine old.same (u := c.kernel.setTask pid1 {t with processCpuSample := value}) rfl rfl ?_ rfl ⟨old.free.files,old.free.vms⟩
    intro new found
    simp only [task?_setTask,ite_true] at found
    cases Option.some.inj found
    exact old.valid.pid1Space t row
  · intro which ctx last v old ran
    obtain ⟨time,post⟩ := Contracts.Sink.read_time_kernel ran
    rw [post]
    exact old.same rfl rfl old.valid.pid1Space rfl ⟨old.free.files,old.free.vms⟩

theorem pipe {base : KernelData} (ptr flags) :
    Proof.Files.WriteActions.KernelKeeps (OutputStorage base) (Pipe.create ptr flags) := by
  refine Procs.pipe_body_preserves (S := OutputStorage base) (owns := fun _ => True) ptr flags
    (fun _ _ => trivial) write ?_ ?_
  · rintro table _ fd id status flag k _ _ old ⟨⟩
    refine old.same rfl rfl old.valid.pid1Space rfl ?_
    apply (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationReply
       ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof.install_free) old.free
    intro _ impossible; cases impossible
  · rintro _ _ _ _ old ⟨⟩
    exact old.same rfl rfl old.valid.pid1Space rfl ⟨old.free.files,old.free.vms⟩

end OutputStorage

end ProvableZdr.Gate.Proof.QuietRest
