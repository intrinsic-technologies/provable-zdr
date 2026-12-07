import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Basic.Release
import ProvableZdr.Llama2c.Img.Evals34

namespace ProvableZdr.Llama2c.Calls.Transformer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_transformer
set_option maxRecDepth 18000

theorem lookup : Img.image.func "build_transformer" = some (ir Img.place_build_transformer) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨fn,Img.place_build_transformer⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "build_transformer")) rfl

abbrev Out := Output Value KernelData Reg.count
abbrev Frames := List (Frame KernelData)
noncomputable def returnPC := Img.place_build_transformer.pc code 9

theorem returnLinked : returnPC = 0x4021c8 := by decide +kernel

def block (i : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) (s : Frames) : Thread KernelData :=
  ⟨"build_transformer",i,0,⟨v,body,m⟩,s⟩

def readStack (s : Frames) : Frames := .call "build_transformer" 1 (some ⟨64,0x4021c8⟩) :: s
def pushed (c : Call) := memStore (memStore c.mem (c.rsp-8) (word c.args 3)) (c.rsp-16) (0x4021c8 : BitVec 64)

/-- Registers assigned by the prologue to read_checkpoint, including the six
SysV arguments for path, config, weights, fd, data and file size. -/
def readArgs (v : Regs) : Regs :=
  #v[v[0], ⟨64,word v 7+264⟩, ⟨64,word v 7+32⟩, ⟨64,word v 7⟩, ⟨64,word v 4-16⟩, v[5], ⟨64,word v 7⟩,
     ⟨64,word v 6⟩, ⟨64,word v 7+272⟩, ⟨64,word v 7+280⟩, v[10], v[11], v[12], v[13],
     v[14], v[15], v[16], v[17], v[18], v[19], v[20],
     v[21], v[22], v[23], v[24], v[25], v[26], v[27],
     v[28], v[29], v[30], v[31], v[32], v[33], v[34],
     v[35], v[36], v[37], v[38], v[39], v[40], v[41],
     v[42], v[43], v[44], v[45], v[46], v[47], v[48],
     v[49], v[50], v[51], v[52], v[53], v[54]]

/-- The pop restores RBX and the tail call receives the state and config pointers. -/
def allocArgs (v : Regs) (m : KernelData) : Regs :=
  #v[v[0], v[1], v[2], ⟨64,memLoad m (word v 4) 64⟩, ⟨64,word v 4+8⟩, v[5], ⟨64,word v 3⟩,
     ⟨64,word v 3+136⟩, v[8], v[9], v[10], v[11], v[12], v[13],
     v[14], v[15], v[16], v[17], v[18], v[19], v[20],
     v[21], v[22], v[23], v[24], v[25], v[26], v[27],
     v[28], v[29], v[30], v[31], v[32], v[33], v[34],
     v[35], v[36], v[37], v[38], v[39], v[40], v[41],
     v[42], v[43], v[44], v[45], v[46], v[47], v[48],
     v[49], v[50], v[51], v[52], v[53], v[54]]

noncomputable def start (c : Call) (s : Frames) := block 0 (b0 Img.place_build_transformer) c.args c.mem s
noncomputable def resume (o : Out) (s : Frames) := block 1 (b1 Img.place_build_transformer) o.values o.store s

theorem enter (c : Call) (s : Frames) :
    Thread.enterFn Img.image "build_transformer" c.args c.mem s = some (start c s) := by
  rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup]
  rfl

theorem checkpointCall (c : Call) (s : Frames) (saved : Writable Img.image.code c.mem (c.rsp-8) 8)
    (ret : Writable Img.image.code c.mem (c.rsp-16) 8) :
    (start c s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "read_checkpoint" (readArgs c.args) (pushed c) (readStack s)) := by
  have live := (KeptBytes.store c.mem (c.rsp-8) (word c.args 3)).writable ret
  change Writable _ _ (Value.get 64 c.args[4]-8) 8 at saved
  change Writable _ (memStore c.mem (Value.get 64 c.args[4]-8) (Value.get 64 c.args[3])) (Value.get 64 c.args[4]-16) 8 at live
  unfold start block
  rw [Thread.blockStep_enter lookup,b0_eval]
  dsimp only
  rw [ite_eq_left saved,ite_eq_left live,Thread.transfer_call_fn,show Img.place_build_transformer.pc code 9 = _ from returnLinked]
  rfl

theorem hardwareReturn (o : Out) (s : Frames) (tag : o.tag = some ⟨64,0x4021c8⟩) :
    Thread.ret Img.image (readStack s) o = .next (resume o s) := by
  unfold readStack
  rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookup]
  rfl

theorem allocatorTail (o : Out) (s : Frames) (saved : Readable o.store (word o.values 4) 8) :
    (resume o s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "malloc_run_state" (allocArgs o.values o.store) o.store s) := by
  change Readable _ (Value.get 64 o.values[4]) 8 at saved
  unfold resume block
  rw [Thread.blockStep_enter lookup,b1_eval,ite_eq_left saved,Thread.transfer_jump_fn]
  rfl

end ProvableZdr.Llama2c.Calls.Transformer
