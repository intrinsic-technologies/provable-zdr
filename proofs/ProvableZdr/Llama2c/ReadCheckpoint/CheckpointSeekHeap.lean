import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekFrame
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekResult
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderHeap

namespace ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- At SEEK_CUR the offset is unchanged; the callback and both task-phase
    transitions keep the selected heap even if a timer expires before or after. -/
private theorem tellCallback {a m rs} (post : Seek.Timer.Post a m rs)
    (curMode : (word a.caller.args 2).setWidth 32 = 1) : OffsetFrame a.caller.mem m.store := by
  obtain ⟨_,space,_,before,tid,args,start,time,phase,cur,_,_,_,_,mode,_,_,resumed,back,late⟩ := post
  rw [curMode] at mode; change args.arg3 = 1 at mode
  rw [mode] at back
  change PhaseChanged before.external resumed tid at back
  have first := OffsetFrame.timers time
  have last := OffsetFrame.timers late
  have in_ := phaseSame phase cur
  have out := phaseSame back (phase.current.trans cur)
  exact ⟨last.current.trans (back.current.trans (phase.current.trans first.current)),
    last.files.trans (out.1.files.trans (in_.1.files.trans first.files)),congrArg (·.getD {}) space,
    fun sys => last.sys (let inner := in_.1.heapSys (first.sys sys) (in_.2.1 (first.sys sys).ready) in_.2.2
                         out.1.heapSys inner (out.2.1 inner.ready) out.2.2)⟩

theorem seekOffset {a o rs} (h : Fseek.Public.Timer.Ready a) (post : Fseek.Public.Timer.Post a o rs) :
    OffsetFrame a.caller.mem o.store := by
  obtain ⟨_,_,core,tail,_,_,_,inner,_,mid,child,seek,time⟩ := post
  have outer : OffsetFrame a.caller.mem core.mem := tail.memory ▸ OffsetFrame.kept (Fflush.pushFrame a.caller)
  have cb := (timerSeekEnd seek (child.mode.trans (h.core tail).whence)).1
  change OffsetFrame inner.mem mid.store at cb
  rw [child.memory] at cb
  have final_ := OffsetFrame.kept ((KeptBytes.store mid.store (Fseek.fp core) (memLoad mid.store (Fseek.fp core) 32 &&& 4294967279)).trans
    (KeptBytes.store _ (Fseek.fp core+8) (0 : BitVec 128)))
  exact (((outer.trans (OffsetFrame.kept (Fseek.linkedFrame core))).trans cb).trans final_).trans (OffsetFrame.timers time)

theorem tellOffset {a o rs} (post : Ftell.Public.Timer.Post a o rs) : OffsetFrame a.caller.mem o.store := by
  obtain ⟨_,_,core,tail,_,_,_,inner,_,mid,child,seek,time⟩ := post
  have outer : OffsetFrame a.caller.mem core.mem := tail.memory ▸ OffsetFrame.kept (Fflush.pushFrame a.caller)
  have cb := tellCallback seek (by change (word inner.args 2).setWidth 32 = 1; rw [child.mode]; rfl)
  change OffsetFrame inner.mem mid.store at cb
  rw [child.memory] at cb
  exact ((outer.trans (OffsetFrame.kept (Ftell.linkedFrame core))).trans cb).trans (OffsetFrame.timers time)

theorem fseekHeap {a o rs E H tp keep above} (h : Fseek.Public.Timer.Ready a) (post : Fseek.Public.Timer.Post a o rs)
    (entry : HeapHere E H tp keep a.caller.mem a.caller.rsp 2208 above)
    (owned : (Fseek.fp a.caller,allocationBytes) ∈ H.allocs)
    (apart : NumDisjoint (tp,8) (Fseek.fp a.caller,fileBytes)) :
    HeapHere E H tp keep o.store a.caller.rsp 2208 above := by
  have frame := seekOffset h post
  apply heapSurvives entry (initOfAlloc entry.inv owned) (fseekSurvives h post) _ frame.view frame.files (frame.sys entry.sys)
  intro r member
  rcases List.mem_cons.mp member with rfl|member
  · exact entry.windowSafe ⟨32,by decide,by dsimp; omega,rfl⟩
  · obtain rfl := List.mem_singleton.mp member
    exact allocSafe entry.inv owned ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩ apart h.entry.file.read.1

theorem ftellHeap {a o rs E H tp keep above} (h : Ftell.Public.Timer.Ready a) (post : Ftell.Public.Timer.Post a o rs)
    (entry : HeapHere E H tp keep a.caller.mem a.caller.rsp 2208 above)
    (owned : (Ftell.fp a.caller,allocationBytes) ∈ H.allocs) :
    HeapHere E H tp keep o.store a.caller.rsp 2208 above := by
  have frame := tellOffset post
  apply heapSurvives entry (initOfAlloc entry.inv owned) (ftellSurvives h post) _ frame.view frame.files (frame.sys entry.sys)
  intro r member; obtain rfl := List.mem_singleton.mp member
  exact entry.windowSafe ⟨24,by decide,by dsimp; omega,rfl⟩

end ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
