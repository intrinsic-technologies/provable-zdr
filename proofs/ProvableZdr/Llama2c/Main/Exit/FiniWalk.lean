import ProvableZdr.Llama2c.Main.Exit.FiniLoop
import ProvableZdr.Llama2c.Main.Exit.Destructor
import ProvableZdr.Llama2c.Main.Exit.Deregister
import ProvableZdr.Llama2c.Main.Exit.FiniLeaf
import ProvableZdr.Llama2c.Main.Exit.Hooks

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl
open LinuxUserProofs.Musl.ExitProof (exitAt)
open Img Exit.History

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

namespace FiniRegion

private theorem absent : CheckedFunction count "fn_0" := by
  have missing : image.func "fn_0" = none := rfl
  constructor <;> intro F b body found <;> rw [missing] at found <;> cases found

private def region : NativeRegion := regionOfFunctions (count:=count) (by
  intro f member
  unfold count at member
  split at member
  · exact finiLoop
  · exact destructor
  · exact deregister
  · exact finiLeaf
  · exact absent
  · omega)

private theorem exitEntry : image.entry "exit" = some ⟨Fn.exit.fn,place_exit⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.exit.fn,place_exit⟩)
    (i:=entries.findIdx (fun e => e.fn.name == "exit")) rfl

private theorem callClean : shutdownDecode (pc 16) = true := by
  delta shutdownDecode Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

/-- Run the native destructor and its registered callbacks up to exit's stdio call.
    Every prefix has a checked instruction and store and survives a timer expiry. -/
theorem walk {endAt k c w m files} (geometry : Geometry files c) (slots : Slots c)
    (h : HookRegisters c w m) (rs : List (Frame KernelData))
    (tail : ∀ z u, HookRegisters c z u → ShutdownWalk endAt k (exitAt 9 (Fn.exit.b9 place_exit) z u rs)) :
    ∃ n ≤ 41, ShutdownWalk endAt (k+n) (exitAt 8 (Fn.exit.b8 place_exit) w m rs) := by
  obtain ⟨child,call,pre,post⟩ := finiInvocation geometry slots h rs
  obtain ⟨t,o,entry,exec,ensures⟩ := Crt.FiniArray.withinABI child child.args child.mem pre
  obtain ⟨accept,held⟩ := post o ensures
  let frames : List (Frame KernelData) := .call "exit" 9 (some ⟨64,pc 17⟩)::rs
  have ret : Thread.ret image frames o = .next (exitAt 9 (Fn.exit.b9 place_exit) o.values o.store rs) := by
    dsimp only [frames]
    rw [Thread.ret_call_of_accepts accept,Thread.enter_of_blocks Exit.func_exit (b:=9)
      (body:=Fn.exit.b9 place_exit) rfl]; rfl
  obtain ⟨n,limit,path⟩ := NativeRegion.reflectCall exec
    (NativeRegion.atFunction (R:=region) entry (by decide) trivial)
    (Thread.enterFn_stack_eq entry) frames ret (tail _ _ held)
  have called : (exitAt 8 (Fn.exit.b8 place_exit) w m rs).blockStep image = .next (t.withStack frames) := by
    rw [call,Thread.enterFn_stack (stack:=[]) frames,entry]; rfl
  change n ≤ 39+1 at limit
  refine ⟨n+1,by omega,?_⟩
  apply prependBlock (k:=k+n) (StepsN.of_blockStep (F:=Fn.exit.ir place_exit) Exit.func_exit called)
    Exit.func_exit (by change 1 ≤ 1; decide) (by local_instructions Fn.exit.b8)
    (by guarded_ops Fn.exit.b8) _ path
  intro t fn label _ bound
  change t.fn="exit" at fn
  change t.label=8 at label
  change t.index<1 at bound
  have ix : t.index=0 := by omega
  refine ⟨pc 16,?_,by decide,by decide,callClean,.inl (by decide)⟩
  change (image.entry t.fn).map _ = _
  rw [fn,exitEntry,label,ix]; rfl

end FiniRegion
end ProvableZdr.Llama2c.Main.Exit
