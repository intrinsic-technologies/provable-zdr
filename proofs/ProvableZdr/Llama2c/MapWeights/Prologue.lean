import ProvableZdr.Llama2c.RunState.Frame
import ProvableZdr.Llama2c.MapWeights.MallocSites
import ProvableZdr.Llama2c.Img.Evals19

namespace ProvableZdr.Llama2c.MapWeights.Prologue
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.memory_map_weights
set_option maxRecDepth 16000

def locals (c : Call) := memStore (memStore (RunState.saved c) (c.rsp-112) (word c.args 6))
  (c.rsp-92) ((word c.args 1).setWidth 32)

structure Started (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-136
  dim : word v 0=4096
  config : word v 6=word c.args 6
  cursor : word v 7=word c.args 2
  weights : word v 12=word c.args 7
  df : v[22]=c.args[22]
  controls : savedControls v=savedControls c.args

theorem enter (c : Call) (s : Frames) :
    Thread.enterFn Img.image "memory_map_weights" c.args c.mem s=some (block 0 (b0 π) c.args c.mem s) := by
  rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup]; rfl

theorem start (c : Call) (s : Frames) (saves : StackWords.Room 6 c)
    (dim : RunState.Field.Has32 (RunState.saved c) (word c.args 6) 4096)
    (config : Writable Img.image.code c.mem (c.rsp-112) 8) (shared : Writable Img.image.code c.mem (c.rsp-92) 4) :
    ∃ w, StepsLe Img.image 12 (block 0 (b0 π) c.args c.mem s) (block 1 (b1 π) w (locals c) s) ∧ Started c w := by
  have r : Readable c.mem (Value.get 64 c.args[6]) 4 := ⟨dim.1.1,
    Accessible.of_space' (StackWords.save_kept c (RunState.savedWords c) c.mem).space.symm dim.1.2⟩
  have wr (i : Fin 7) (nz : i≠0) :
      Writable Img.image.code c.mem (Value.get 64 c.args[4]-BitVec.ofNat 64 (8*i.val)) 8 := saves.write i nz
  have go : ∃ w, (block 0 (b0 π) c.args c.mem s).blockStep Img.image=.next (block 1 (b1 π) w (locals c) s) ∧ Started c w := by
    unfold block; rw [Thread.blockStep_enter lookup,b0_eval]; dsimp only
    simp only [writable_memStore_iff,readable_memStore_iff]
    erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),
      ite_eq_left (wr 4 (by decide)),ite_eq_left (wr 5 (by decide)),ite_eq_left (wr 6 (by decide)),
      ite_eq_left r,ite_eq_left config,ite_eq_left shared,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨_,rfl,⟨rfl,?_,rfl,rfl,rfl,rfl,rfl⟩⟩
    change (memLoad (RunState.saved c) (word c.args 6) 32).setWidth 64=4096
    rw [dim.2]; decide
  obtain ⟨w,step,h⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide),h⟩

def dimStore (v : Regs) (m : KernelData) := memStore m (word v 4) ((word v 0).setWidth 32)
def headStore (v : Regs) (m : KernelData) :=
  memStore (dimStore v m) (word v 4+56) (memLoad m (word v 6+12) 32)
def rmsStore (v : Regs) (m : KernelData) :=
  memStore (headStore v m) (word v 12+16) (word v 7)
def setupStore (v : Regs) (m : KernelData) :=
  memStore (rmsStore v m) (word v 4+16) (128 : BitVec 32)

structure Geometry (v : Regs) (m : KernelData) : Prop where
  dim : word v 0=4096
  heads : Readable m (word v 6+12) 4 ∧ memLoad m (word v 6+12) 32=32
  layers : Readable m (word v 6+8) 4 ∧ memLoad (dimStore v m) (word v 6+8) 32=32
  dimSlot : Writable Img.image.code m (word v 4) 4 ∧ Readable m (word v 4) 4 ∧ memLoad (headStore v m) (word v 4) 32=4096
  headsSlot : Writable Img.image.code m (word v 4+56) 4
  rms : Writable Img.image.code m (word v 12+16) 8
  divSlot : Writable Img.image.code m (word v 4+16) 4

structure Counts (v w : Regs) : Prop where
  dimLayers : word w 0=131072
  dim : word w 6=4096
  layers : word w 15=32
  cursor : word w 7=word v 7
  weights : word w 12=word v 12
  config : word w 1=word v 6
  sp : word w 4=word v 4
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

theorem counts (v : Regs) (m : KernelData) (s : Frames) (phys : Geometry v m) :
    ∃ w, StepsLe Img.image 12 (block 1 (b1 π) v m s) (block 2 (b2 π) w (setupStore v m) s) ∧ Counts v w := by
  obtain ⟨dim,⟨heads,nh⟩,⟨layers,nl⟩,⟨write,read,nd⟩,spill,rms,div⟩ := phys
  have denom : IdivDefined (cwdSpec (4096 : BitVec 32)++(4096 : BitVec 32)) (32 : BitVec 32) := by decide
  have quotient : (idivResult (cwdSpec (4096 : BitVec 32)++(4096 : BitVec 32)) (32 : BitVec 32)).fst=128 := by decide
  have go : ∃ w, (block 1 (b1 π) v m s).blockStep Img.image=.next (block 2 (b2 π) w (setupStore v m) s) ∧ Counts v w := by
    unfold word at dim heads nh layers write read spill rms div
    unfold block; rw [Thread.blockStep_enter lookup,b1_eval]; dsimp only
    simp only [readable_memStore_iff,writable_memStore_iff,heads,write,layers,spill,read,rms,div,ite_true]
    rw [ite_eq_left (show IdivDefined (cwdSpec ((Value.get 64 v[0]).setWidth 32)++(Value.get 64 v[0]).setWidth 32)
        (memLoad m (Value.get 64 v[6]+12) 32) from by rw [dim,nh]; exact denom)]
    rw [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    have quot : (idivResult (cwdSpec ((Value.get 64 v[0]).setWidth 32)++(Value.get 64 v[0]).setWidth 32)
        (memLoad m (Value.get 64 v[6]+12) 32)).fst=128 := by rw [dim,nh]; exact quotient
    rw [quot]
    refine ⟨_,rfl,⟨?tot,?d,?layersSet,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    case tot => change ((memLoad (headStore v m) (word v 4) 32 * memLoad (dimStore v m) (word v 6+8) 32).setWidth 64)=131072; rw [nd,nl]; decide
    case d => change (memLoad (headStore v m) (word v 4) 32).setWidth 64=4096; rw [nd]; decide
    case layersSet => change (memLoad (dimStore v m) (word v 6+8) 32).setWidth 64=32; rw [nl]; decide
  obtain ⟨w,step,fields⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide),fields⟩

/-- The next calling block stores the remaining two RMS pointers before its
    first malloc, immediately after 32 arrays of 4096 floats in each family. -/
theorem normals {v m map} (cursor : word v 7=map+256) (n : word v 0=131072) :
    Allocation.prepared (.descriptor .tokens) v m = memStore
      (memStore m (word v 12+24) (map+524544)) (word v 12+88) (map+1048832) := by
  unfold Allocation.prepared
  rw [cursor,n]
  have offset : (cbwSpec 64 ((131072 : BitVec 64).setWidth 32) <<< 2)=524288 := by decide
  rw [offset]
  rw [show map+256+524288=map+524544 by bv_omega,show map+524544+524288=map+1048832 by bv_omega]

end ProvableZdr.Llama2c.MapWeights.Prologue
