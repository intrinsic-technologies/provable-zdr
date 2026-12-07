import ProvableZdr.Llama2c.Img.Evals242
import ProvableZdr.Llama2c.Img.Evals243
import ProvableZdr.Llama2c.Musl.Stdio.SeekInv
import ProvableZdr.Llama2c.Musl.Stdio.FflushEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Ftell
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "__ftello_unlocked"=some (Fn.__ftello_unlocked.ir place___ftello_unlocked) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__ftello_unlocked.fn,place___ftello_unlocked⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__ftello_unlocked")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"__ftello_unlocked",i,0,⟨v,body place___ftello_unlocked,m⟩,s⟩

abbrev fp (c : Call) := word c.args 7
abbrev Slot := Fin 3
def spills (c : Call) : List (Slot × Ptr) := [(1,word c.args 3)]
abbrev pushed (c : Call) := save c (spills c) c.mem
abbrev pushFrame (c : Call) := save_kept c (spills c) c.mem
abbrev seekSlot (c : Call) := slot c (2 : Slot)
abbrev seekPC : Ptr := 0x408b63
abbrev frames (s : List (Frame KernelData)) := Frame.call "__ftello_unlocked" 3 (some ⟨64,seekPC⟩)::s

structure Entry (c : Call) : Prop where
  rep : FileRep c.mem (fp c) .checkpoint
  file : FileAccess c.mem (fp c)
  room : Room 2 c
  separate : ∀ i : Slot, Apart c.mem (slot c i) 8 (fp c) fileBytes
  ret : c.Returnable

structure Live (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-8
  file : word v 3=fp c
  bp : word v 5=word c.args 5
  r12 : word v 12=word c.args 12
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

theorem pushedField {c} (h : Entry c) (off bits : Nat) (hi : off+bits/8≤fileBytes) (lo : 0<bits/8) :
    field (pushed c) (fp c) off bits=field c.mem (fp c) off bits := by
  apply (pushFrame c).load (h.file.readAt off _ hi lo).1
  intro w hw; obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hw
  exact (h.file.apartFrame (h.separate pair.1) off _ hi lo).symm

private theorem noAppend {k p} (h : FileRep k p .checkpoint) : memLoad k p 8 &&& 128=0 := by
  have flags : memLoad k p 32 &&& ~~~48=8 := by simpa [field,FileKind.baseFlags] using h.flags
  have bit := congrArg (fun f : BitVec 32 => f.getLsbD 7) flags
  rw [BitVec.getLsbD_and] at bit
  change (BitVec.getLsbD (memLoad k p 32) 7 && true)=false at bit
  simp only [Bool.and_true] at bit
  have low : (memLoad k p 32).extractLsb' 0 8=memLoad k p 8 := by
    simpa using LinuxUserProofs.VM.extractLsb'_memLoad k p (n:=32) 0 8 (by decide) (by decide) (by decide)
  change memLoad k p 8 &&& BitVec.twoPow 8 7=0
  rw [←low,BitVec.and_twoPow]
  rw [BitVec.getLsbD_eq_getElem (h:=by decide)] at bit
  simp [bit]

set_option maxHeartbeats 950000 in
/-- A read-only checkpoint has no append flag. The binary selects SEEK_CUR
and loads the FILE's concrete seek callback after saving RBX. -/
theorem enter {c} (h : Entry c) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "__ftello_unlocked" c.args c.mem s=some t ∧
      StepsLe image 6 t (block 2 Fn.__ftello_unlocked.b2 w (pushed c) s) ∧ Live c w ∧
      word w 0=link "__stdio_seek" ∧ word w 2=1 := by
  have start : Thread.enterFn image "__ftello_unlocked" c.args c.mem s=some (block 0 Fn.__ftello_unlocked.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have flag : memLoad (pushed c) (fp c) 8 &&& 128=0 := by
    have keep := pushedField h 0 8 (by decide) (by decide)
    simp [field] at keep; rw [keep]; exact noAppend h.rep
  have flagExact : memLoad (memStore c.mem (Value.get 64 c.args[4]-8) (Value.get 64 c.args[3])) (Value.get 64 c.args[7]) 8 &&& 128=0 := flag
  have rd : Readable c.mem (fp c) 1 := by simpa using h.file.readAt 0 1 (by decide) (by decide)
  have target := (pushedField h 80 64 (by decide) (by decide)).trans h.rep.callbacks.2.1
  have step : ∃ w, (block 0 Fn.__ftello_unlocked.b0 c.args c.mem s).blockStep image=.next (block 2 Fn.__ftello_unlocked.b2 w (pushed c) s) ∧
      Live c w ∧ word w 0=link "__stdio_seek" ∧ word w 2=1 := by
    rw [Thread.blockStep_enter lookup,Fn.__ftello_unlocked.b0_eval]
    dsimp only
    simp only [image_code,readable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)),ite_eq_left (h.file.readAt 80 8 (by decide) (by decide)),ite_eq_left rd]
    rw [flagExact]
    simp only [testFlags,Option.getD_some,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.__ftello_unlocked.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,target,rfl⟩
  obtain ⟨w,go,post⟩ := step
  exact ⟨_,w,start,StepsLe.blockAt lookup go (by decide),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.Ftell
