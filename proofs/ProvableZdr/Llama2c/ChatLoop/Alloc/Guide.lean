import ProvableZdr.Llama2c.ChatLoop.Alloc.Heap
import ProvableZdr.Llama2c.Calls.HeapStatics
import ProvableZdr.Llama2c.Img.Evals128

namespace ProvableZdr.Llama2c.ChatLoop.Alloc
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img.Fn.chat
open ForwardSite (lookup)
set_option maxRecDepth 14000

private noncomputable def tested (v : Regs) (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",3,0,⟨v,b3 Img.place_chat,m⟩,s⟩
noncomputable def guide (v : Regs) (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",87,0,⟨v,b87 Img.place_chat,m⟩,s⟩

def bufferSaved (c : Call) (o : Output Value KernelData Reg.count) := memStore o.store (sp c+8) (word o.values 0)

/-- The release argv gives 512 positions and a null CLI system prompt. Chat
    takes these two branches for both the success and failure returns of malloc. -/
theorem toGuide {c o} (abi : (call c).Returns o) (count : (word c.args 9).setWidth 32=512)
    (system : word c.args 8=0) (room : Musl.Fmt.Region o.store (sp c) 2384) (s : List (Frame KernelData)) :
    ∃ v, StepsLe Img.image 5 (resumed o.values o.store s) (guide v (bufferSaved c o) s) ∧
      Keep o.values v ∧ v[22]=o.values[22] ∧ memLoad (bufferSaved c o) (sp c+8) 64=word o.values 0 := by
  have rsp : word o.values 4=sp c := by
    apply abi.2.1.trans; change bottom c+1024+8=sp c; unfold sp; bv_omega
  have bx := abi.2.2.1
  change word o.values 3=((word c.args 9).setWidth 32).setWidth 64 at bx
  rw [count] at bx
  have raw : (o.values[3].get 64).setWidth 32=512 := by rw [show o.values[3].get 64=512 from bx]; rfl
  have r14 : word o.values 14=0 := abi.2.2.2.2.2.2.1.trans system
  have wr : Writable Img.image.code o.store (sp c+8) 8 := room.writeAt 8 8 (by decide) (by decide)
  have rawSp : o.values[4].get 64=sp c := rsp
  have first : ∃ w, (resumed o.values o.store s).blockStep Img.image=.next (tested w (bufferSaved c o) s) ∧
      Keep o.values w ∧ w[22]=o.values[22] := by
    unfold resumed; rw [Thread.blockStep_enter lookup,b2_eval]
    dsimp only; rw [rawSp,ite_eq_left wr,raw]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _)=_ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,one,k,df⟩ := first
  have raw14 : w[14].get 64=0 := (congrArg (Value.get 64) k.2.2.2.2.2.1).trans r14
  have second : ∃ z, (tested w (bufferSaved c o) s).blockStep Img.image=.next (guide z (bufferSaved c o) s) ∧
      Keep w z ∧ z[22]=w[22] := by
    unfold tested; rw [Thread.blockStep_enter lookup,b3_eval,raw14]
    change ∃ z, Thread.transfer _ _ _ _ (.jump _)=_ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨z,two,k',df'⟩ := second
  exact ⟨z,(StepsLe.blockAt lookup one (by decide : max 1 (counts 2).length≤3)).trans
    (StepsLe.blockAt lookup two (by decide : max 1 (counts 3).length≤2)),k.trans k',df'.trans df,
    memLoad_memStore_kernel Img.code o.store _ (by decide) (by decide) _ wr⟩

/-- Saving malloc's result in chat's local slot leaves the returned heap
    invariant and kernel requirements available at the guide. -/
theorem heapAfterSave {c E H tp ck rest o H'} (post : Mallocng.HeapPost (heap c E H tp ck rest) o H')
    (room : Musl.Fmt.Region o.store (sp c) 2384) (high : 0x419000≤(sp c).toNat) :
    Mallocng.HeapInv E (bufferSaved c o) H' ∧ Mallocng.HeapSys (bufferSaved c o) := by
  have member : (sp c,2384)∈(heap c E H tp ck rest).keep := .tail _ (.head _)
  have atSlot : (sp c+8).toNat=(sp c).toNat+8 := toNat_add_ofNat room.read.1 (by decide : 8<2384)
  have within_ : Mallocng.Within (sp c+8,8) (sp c,2384) := by
    change (sp c).toNat≤(sp c+8).toNat ∧ (sp c+8).toNat+8≤(sp c).toNat+2384
    rw [atSlot]; omega
  apply Calls.HeapStatics.preserve post.inv post.sys post.inj (KeptBytes.store o.store (sp c+8) (word o.values 0))
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  refine ⟨(room.writeAt 8 8 (by decide) (by decide)).1,.inl ⟨Nat.le_trans high within_.1,?_⟩⟩
  intro r hr
  exact Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ within_ (((post.keepAfter _ member).1 r hr).symm)

theorem localsAfterSave {c o} (room : Musl.Fmt.Region o.store (sp c) 2384) (old : Locals c o.store) :
    Locals c (bufferSaved c o) := by
  have keep (i bits : Nat) (low : 16≤i) (fits : i+bits/8≤2384) (nz : 0<bits/8) :
      memLoad (bufferSaved c o) (sp c+BitVec.ofNat 64 i) bits=memLoad o.store (sp c+BitVec.ofNat 64 i) bits :=
    room.load_store_apart i 8 (word o.values 0) fits (by decide) nz (by decide) (Or.inr low)
  have eq : sp c+BitVec.ofNat 64 2376=c.rsp := by unfold sp bottom; bv_omega
  refine ⟨(keep 24 64 (by decide) (by decide) (by decide)).trans old.transformer,
    (keep 32 64 (by decide) (by decide) (by decide)).trans old.tokenizer,
    (keep 44 32 (by decide) (by decide) (by decide)).trans old.steps,
    (keep 92 32 (by decide) (by decide) (by decide)).trans old.count,
    fun i => (keep _ 64 (by omega) (by have := i.isLt; omega) (by decide)).trans (old.saved i),?_⟩
  have same := keep 2376 64 (by decide) (by decide) (by decide)
  rw [eq] at same; exact same.trans old.returnWord

end ProvableZdr.Llama2c.ChatLoop.Alloc
