import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordRead
import ProvableZdr.Llama2c.BuildTokenizer.BuildReadRegs
import ProvableZdr.Llama2c.BuildTokenizer.BuildReadWindow

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout)

/-- The physical state on the far side of the guard push for a record read. -/
structure GuardedRead (e : OpenEnv) (pages : ReadFileVector.Pages) (H : HeapState) (caller c : Call)
    (keep : List Range) (pos left : Nat) : Prop where
  heap : HeapHere e.env H e.tp keep c.mem caller.rsp 32712 56
  file : RecordFile e pages H c.mem (Fread.fp c) pos left
  layout : StdioLayout e.env e.tp c.rsp 2208 1112
  window : Window c.mem c.rsp 2208 1112
  ret : c.Returnable
  fs : word c.args 53=e.tp
  df : c.args[22].get 1=0
  sp : c.rsp=caller.rsp-1056

theorem RecordRegs.enterRead {e pages H caller i keep v m w fp pos left f}
    (r : RecordRegs caller i fp e.tp v) (which : f≠.header)
    (file : RecordFile e pages H (f.store v m) fp pos left)
    (heap : HeapHere e.env H e.tp keep (f.store v m) caller.rsp 32712 56)
    (layout : StdioLayout e.env e.tp caller.rsp 32712 56) (issued : ReadArgs f v w m) :
    GuardedRead e pages H caller (readCtx f v w m) keep pos left := by
  let d := readCtx f v w m
  have sp : d.rsp=caller.rsp-1056 := issued.stack.trans r.guard
  have fpEq : Fread.fp d=fp := issued.file.trans (by cases f <;> first | exact (which rfl).elim | exact r.file)
  have fr : KeptBytes (f.store v m) d.mem [(slot v,8)] := KeptBytes.store _ _ f.pc
  have here := heap.kept fr r.guardIn
  have atGuard := file.afterStack layout heap.inv heap.sys heap.window fr (by
    intro y hy; obtain rfl := List.mem_singleton.mp hy
    exact ⟨1056,by decide,by change 8≤1056+0; decide,r.guard⟩)
  have wr : Writable Img.code (f.store v m) (slot v) 8 := r.guard ▸ heap.window.writeAt (k:=1056) (by decide) (by decide)
  have pc : d.ret=f.pc := by
    change memLoad (memStore (f.store v m) (slot v) f.pc) (word w 4) 64=_
    rw [issued.stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr
  have ret : d.Returnable := ⟨sp ▸ here.window.readAt (k:=1056) (by decide) (by decide),pc ▸ (by cases f <;> decide)⟩
  obtain ⟨geo,win⟩ := mainNestedWindow (d:=d) sp layout here.window (by decide : 1056+2208≤32712)
  exact ⟨here,fpEq ▸ atGuard,geo,win,ret,(congrArg Prod.fst issued.controls).trans r.fs,
    (congrArg (Value.get 1) issued.df).trans r.df,sp⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
