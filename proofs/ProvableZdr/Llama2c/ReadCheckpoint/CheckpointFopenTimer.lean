import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReplies
import ProvableZdr.Llama2c.Calls.FopenTimerSite

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Composition

/-- The actual reader prologue supplies fopen's read-only request and its
    timer-aware fdopen continuation for exactly the model inode. -/
theorem checkpointFopenTimerPre {l ds H s} (slot : CheckpointSlot l ds H s)
    (kernel : Concrete.KernelFacts l s) (pipes : PipeFrame l s)
    (current : s.external.current = some l.tid) (reader : Call)
    (rsp : reader.rsp = reg s .rsp) (mem : reader.mem = s.external)
    (path : word reader.args 7 = reg s .rdi) {a : Fopen.Context}
    (caller : a.caller = atFopen reader) (model : a.checkpoint = l.ports.model)
    (token : a.token = false) (old : a.old = 0) {below above}
    (geo : Calls.FopenCaller a below above) (statics : Calls.FopenStatics a below above)
    (ret : a.caller.Returnable) (clear : a.caller.args[22].get 1 = 0) :
    (Fopen.timerSpec l.tid).pre a (fopenArgs reader.args) (entryStore reader) := by
  have request := checkpointSpilledKernelRoom slot kernel pipes current reader rsp mem path
  obtain ⟨backing,stores⟩ := (entryFrame reader).eq
  refine ⟨caller ▸ ⟨rfl,rfl⟩,?_,geo.timerReady statics old ret clear ?_ ?_⟩
  · rw [caller]; change (entryStore reader).current = some l.tid
    rw [stores]; exact mem ▸ current
  · rw [caller,token]
    exact request
  · intro k v same req room
    have fs : k.fileSystem = l.initial.external.fileSystem := by
      rw [same,caller]; change (entryStore reader).fileSystem = _
      rw [stores]; exact mem ▸ kernel.fileSystem
    rw [token] at room
    have found := checkpointFopenLookup (l := l) req room fs
    simpa [Fopen.Context.inode,token,model] using found

end ProvableZdr.Llama2c.ReadCheckpoint
