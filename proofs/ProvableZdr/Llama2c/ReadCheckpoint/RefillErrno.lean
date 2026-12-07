import ProvableZdr.Llama2c.ReadCheckpoint.RefillState
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Fread

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- The FS word is physically separate from all four ranges in fread's
    caller frame. This covers destinations in another live allocation. -/
theorem RegularRefillState.fsFrame {c above kind initial inode pages bytes}
    (start : RegularRefillState c above kind initial inode pages bytes c.mem) (h : RegularFileRoom c above kind)
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (w : Range) (hw : w∈Basic.Frame.freadWrites c) : Apart c.mem (word c.args 53) 8 w.1 w.2 := by
  simp only [Basic.Frame.freadWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact h.window.outApart start.tls.fsOut (show InWindow c.rsp 2208 above (c.rsp-256,256) from
      ⟨256,by decide,by change 256≤256+above; omega,rfl⟩)
  · exact h.window.injective.apart start.tls.fsRead.1 h.allocated.1 start.tpFile
  · exact h.window.injective.apart start.tls.fsRead.1 h.destWrite.1 tpDest
  · exact h.window.injective.apart start.tls.fsRead.1 start.tls.errnoWrite.1 start.tpErrno

/-- Mode changes, kernel replies and stack spills keep the loader's FS self
    pointer. The real callback therefore addresses the caller's errno slot. -/
theorem RegularRefillState.callbackErrno {c above kind initial inode pages bytes n m log o v d}
    (start : RegularRefillState c above kind initial inode pages bytes c.mem) (h : RegularFileRoom c above kind)
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (ready : Fread.RegularReady c) (past : Fread.History c n m log) (mode : Fread.ModeResult c m o)
    (regs : Fread.Loop c v n) (child : Fread.DataChild c n v o.store d) :
    Musl.errnoSlot d.mem (word d.args 53)=Musl.errnoSlot c.mem (word c.args 53) := by
  have low := h.window.low
  have fs := start.fsFrame h tpDest
  have frame := Basic.Frame.fread_callbackFrame ready past mode child (by omega) h.allocated.1 h.destWrite.1 fs
  unfold Musl.errnoSlot
  rw [callbackFS regs child,frame.load (n:=64) (Basic.Frame.Mapped.of_readable start.tls.fsRead) fs]

end ProvableZdr.Llama2c.ReadCheckpoint
