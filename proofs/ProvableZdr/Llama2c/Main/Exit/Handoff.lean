import ProvableZdr.Llama2c.Main.Exit.Block

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs
open LinuxUserProofs.Musl.ExitProof (exitAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

private theorem exitEntry : image.entry "exit" = some ⟨Fn.exit.fn,place_exit⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.exit.fn,place_exit⟩) (i:=entries.findIdx (fun e => e.fn.name == "exit")) rfl

private theorem rawEntry : image.entry "_Exit" = some ⟨Fn._Exit.fn,place__Exit⟩ :=
  Image.ofList_entry namesNodup (i:=114) rfl

private noncomputable abbrev raw (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"_Exit",0,0,⟨v,Fn._Exit.b0 place__Exit,m⟩,st⟩

private theorem enterRaw (v m st) : Thread.enterFn image "_Exit" v m st = some (raw v m st) := by
  rw [Thread.enterFn_of_func (Image.func_of_entry rawEntry),Thread.enter_of_blocks (Image.func_of_entry rawEntry) rfl]; rfl

private def RawStart (status : BitVec 32) (u : Thread KernelData) : Prop := ∃ v st, u = raw v u.cursor.store st ∧ v[7].get 32 = status

private theorem handoffClean : shutdownDecode 0x40107f = true ∧
    shutdownDecode 0x401081 = true := by
  delta shutdownDecode Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

private theorem handoffLocal (π : Placement) : ExpiryLocal code (Fn.exit.b10 π) := by
  unfold Fn.exit.b10
  repeat' apply expiryLocal_cons
  · intros; apply out_eval_expired (F:=[]); exact LocalWith.ofLocal (by simp only [x86_local])
  · intros; rw [exec_rip_kernel (by intro t; rfl),exec_rip_kernel (by intro t; rfl)]; rfl
  · intros; apply out_eval_expired (F:=[]); exact (callEffect_footprint (0#64) _ _).isLocal
  · intros; simp only [callEffect_exec_kernel,read_opState_expired,writable_expired,memStore_expiredKernel]; split <;> rfl
  · intros; rfl
  · trivial

private theorem handoffStores (π : Placement) : Guarded (Fn.exit.b10 π) := by
  simp only [Fn.exit.b10,Guarded,and_true]
  repeat' constructor
  all_goals intro args m v k ev
  all_goals first
    | (change some (_,m)=some (v,k) at ev; cases ev; exact .same)
    | (rw [exec_rip_kernel (by intro t; rfl)] at ev; cases ev; exact .same)
    | (rw [callEffect_exec_kernel] at ev; split at ev <;> cases ev; exact .write _ _ (by assumption))

private theorem handoffWalk {status : BitVec 32} {w : Regs} {m : KernelData} (rs : List (Frame KernelData))
    (codeAt : w[3].get 32 = status) (wr : Writable image.code m (w[4].get 64-8) 8) :
    ShutdownWalk (RawStart status) 2 (exitAt 10 (Fn.exit.b10 place_exit) w m rs) := by
  obtain ⟨a,call,_,arg,_⟩ := Exit.exit_call10 (stack:=rs) wr
  let pushed := memStore m (w[4].get 64-8) (place_exit.pc Fn.exit.code 21)
  let frames : List (Frame KernelData) := .call "exit" 11 (some ⟨64,place_exit.pc Fn.exit.code 21⟩)::rs
  have ent := enterRaw a pushed frames
  rw [ent] at call
  have path := StepsN.of_blockStep (F:=Fn.exit.ir place_exit) Exit.func_exit call
  apply prependBlock (k:=0) path Exit.func_exit (by change 2 ≤ 2; decide) (handoffLocal _) (handoffStores _)
  · intro t name label _ bound
    change t.fn="exit" at name
    change t.label=10 at label
    change t.index < 2 at bound
    have atPC : Thread.pc image t=some (place_exit.pc Fn.exit.code (19+t.index)) := by
      change (image.entry t.fn).map _ = _; rw [name,exitEntry,label]; rfl
    rcases (show t.index=0 ∨ t.index=1 by omega) with h | h <;> rw [h] at atPC
    · exact ⟨_,atPC,by decide,by decide,handoffClean.1,.inl (by decide)⟩
    · exact ⟨_,atPC,by decide,by decide,handoffClean.2,.inl (by decide)⟩
  · refine .stop ⟨a,frames,rfl,?_⟩
    have low : (w[3].get 64).setWidth 32 = status :=
      (BitVec.setWidth_setWidth_of_le w[3].bits (by decide : 32≤64)).trans codeAt
    rw [arg,low]
    change (status.setWidth 64).setWidth 32 = status
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

/-- From the native continuation of stdio shutdown, the saved EBX is moved to EDI
and CALL writes its real return PC before the kernel receives the restored status. -/
theorem finishAfterCleanupOfStatus {l : Launch} {status : BitVec 32} (allowed : status=0 ∨ status=1) {x : State image} {w m rs}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (exitAt 10 (Fn.exit.b10 place_exit) w m rs))
    (held : TravelReady l x.machine) (codeAt : w[3].get 32=status)
    (wr : Writable image.code m (w[4].get 64-8) 8) :
    ExitPath l x.machine (10 + armedCount x.machine.external) := by
  apply (handoffWalk rs codeAt wr).toCut (suffix:=8) _ _ ag run held _ (Nat.le_refl _)
  · rintro u f st dl tm ⟨v,frames,eq,z⟩
    exact ⟨v,frames,congrArg (fun t : Thread KernelData => t.withStore (expiredKernel u.cursor.store f st dl tm)) eq,z⟩
  · intro y u agrees running facts start
    obtain ⟨v,frames,eq,z⟩ := start
    obtain ⟨task,h,mode⟩ := running.user
    have store := ((agrees.tasks l.tid _ running.position).user h mode).2.2.2.2.2
    have entered := (enterRaw v y.machine.external frames).trans (congrArg some (eq.trans (by rw [store])).symm)
    exact finishRawOfStatus allowed entered z agrees running facts.safe facts.exit facts.only facts.owner facts.absent

theorem finishAfterCleanup {l : Launch} {x : State image} {w m rs}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (exitAt 10 (Fn.exit.b10 place_exit) w m rs))
    (held : TravelReady l x.machine) (zero : w[3].get 32=0)
    (wr : Writable image.code m (w[4].get 64-8) 8) :
    ExitPath l x.machine (10 + armedCount x.machine.external) :=
  finishAfterCleanupOfStatus (.inl rfl) ag run held zero wr

end ProvableZdr.Llama2c.Main.Exit
