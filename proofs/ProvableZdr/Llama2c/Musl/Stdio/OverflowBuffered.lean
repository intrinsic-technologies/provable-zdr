import ProvableZdr.Llama2c.Musl.Stdio.OverflowWindow

namespace ProvableZdr.Llama2c.Musl.Stdio.Overflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev putWrites (c : Call) : List Range := [(fp c+40,8),(pos c,1)]
abbrev pointed (c : Call) := memStore (setup c) (fp c+40) (pos c+1)
abbrev stored (c : Call) := memStore (pointed c) (pos c) (byte c)
theorem putFrame (c : Call) : KeptBytes (setup c) (stored c) (putWrites c) :=
  (KeptBytes.store (setup c) (fp c+40) (pos c+1)).trans (KeptBytes.store (pointed c) (pos c) (byte c))

structure BufferedRoom (c : Call) : Prop where
  entry : Entry c
  allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false
  buffer : ¬flush c
  write : Writable code (setup c) (pos c) 1
  file : Apart (setup c) (pos c) 1 (fp c) fileBytes
  stack : ∀ i : Slot, i.val≤1 → Apart (setup c) (slot c i) 8 (pos c) 1
  byte : Apart (setup c) (byteSlot c) 1 (pos c) 1

structure BufferedPost (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop where
  abi : c.Returns o
  result : word o.values 0=value c
  memory : o.store=stored c
  byte : memLoad o.store (pos c) 8=Overflow.byte c
  position : field o.store (fp c) 40 64=pos c+1
  frame : KeptBytes c.mem o.store (setupWrites c++putWrites c)

def bufferedSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ BufferedRoom c
  post := BufferedPost

theorem bufferedReturn {c v} (h : BufferedRoom c) (r : Live c v) (rax : word v 0=value c) (dst : word v 2=pos c) :
    ∃ o, ExecWithin image 7 (block 3 Fn.__overflow.b3 v (setup c)) o ∧ BufferedPost c o := by
  have geometry := setupFrame c
  have file := WriteRequest.fileAccessOfSpace h.entry.file geometry.space
  have wr := file.writeAt 40 8 (by decide) (by decide)
  have point := KeptBytes.store (setup c) (fp c+40) (pos c+1)
  have wrByte := point.writable h.write
  have bv := memLoad_memStore_kernel code _ _ (by decide) (by decide) (byte c) wrByte
  have posAfter : field (stored c) (fp c) 40 64=pos c+1 := by
    apply ((KeptBytes.store (pointed c) (pos c) (byte c)).load (file.readAt 40 8 (by decide) (by decide)).1 (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' point.space (file.apartFrame h.file 40 8 (by decide) (by decide)).symm)).trans
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have frame := h.entry.exitSetup.kept (putFrame c) (by
    intro i hi w hw; simp only [putWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact Apart.of_space' geometry.space (h.entry.file.apartFrame (h.entry.separate i) 40 8 (by decide) (by decide))
    · exact h.stack i hi) (by
    intro w hw; simp only [putWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact Apart.of_space' geometry.space (h.entry.file.apartFrame h.entry.byteApart 40 8 (by decide) (by decide))
    · exact h.byte)
  change Value.get 64 v[0]=value c at rax
  change Value.get 64 v[2]=pos c at dst
  have ptr : Value.get 64 v[3]=fp c := r.file
  have step : ∃ w, (block 3 Fn.__overflow.b3 v (setup c)).blockStep image=.next (block 11 Fn.__overflow.b11 w (stored c)) ∧
      Live c w ∧ word w 0=value c := by
    rw [Thread.blockStep_enter lookup,Fn.__overflow.b3_eval,ptr,dst,rax]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left wr,ite_eq_left h.write]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__overflow.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    have low : (value c).setWidth 8=byte c := by unfold value byte; bv_omega
    rw [low]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rax⟩
  obtain ⟨w,go,wr',ax⟩ := step
  obtain ⟨o,ep,abi,val,mem⟩ := finish wr' frame
  exact ⟨o,(StepsLe.blockAt lookup go (by decide : max 1 (Fn.__overflow.counts 3).length≤4)).exec ep,
    ⟨abi,val.trans ax,mem,mem ▸ bv,mem ▸ posAfter,mem ▸ geometry.trans (putFrame c)⟩⟩

theorem bufferedWithin : SatisfiesWithin image "__overflow" bufferedSpec (fun _ => 45) := by
  intro c v m pre
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t,w,start,front,live,args⟩ := choose h.entry h.allowed []
  rw [ite_eq_right h.buffer] at front
  obtain ⟨o,ep,result⟩ := bufferedReturn h live (args h.buffer).1 (args h.buffer).2
  exact ⟨t,o,start,front.exec ep,result⟩

end ProvableZdr.Llama2c.Musl.Stdio.Overflow
