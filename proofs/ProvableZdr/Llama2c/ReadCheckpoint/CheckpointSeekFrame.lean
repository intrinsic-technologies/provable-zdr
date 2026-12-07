import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Fseek
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Ftell
import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Timer
import ProvableZdr.Llama2c.Musl.Stdio.FtellTimer

namespace ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- The actual public fseek call writes its stack frame and the FILE. Its
    callback and final RET both allow delivery of armed timers. -/
theorem fseekSurvives {a o rs} (h : Fseek.Public.Timer.Ready a) (post : Fseek.Public.Timer.Post a o rs) :
    Basic.Frame.Survives a.caller.mem o.store [(a.caller.rsp-32,32),(word a.caller.args 7,fileBytes)] := by
  obtain ⟨_,_,inner,tail,_,_,v,cb,_,mid,call,seek,time⟩ := post
  exact (Basic.Frame.fseekFrame h.entry h.ret tail (seek.2.1.trans (congrArg _ call.memory))
    (seek.2.2.1.trans (congrArg _ call.memory))).congr time.memory.1 time.memory.2.1

/-- ftell's SEEK_CUR leaves the FILE and all non-scratch bytes in place. -/
theorem ftellSurvives {a o rs} (h : Ftell.Public.Timer.Ready a) (post : Ftell.Public.Timer.Post a o rs) :
    Basic.Frame.Survives a.caller.mem o.store [(a.caller.rsp-24,24)] := by
  obtain ⟨_,_,inner,tail,_,_,v,cb,_,mid,call,seek,time⟩ := post
  exact Basic.Frame.ftellFrame h.entry h.ret tail
    (time.memory.1.trans (seek.2.1.trans (congrArg _ call.memory)))
    (time.memory.2.1.trans (seek.2.2.1.trans (congrArg _ call.memory)))

end ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
