import ProvableZdr.Llama2c.Musl.Stdio.FopenFinish
import ProvableZdr.Llama2c.Musl.Stdio.FopenVM
import ProvableZdr.Llama2c.Musl.Stdio.CloseEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem closeSite : SysCall image "fopen" (Fn.fopen.ir place_fopen) 17 18 := by
  let item : Entry KernelData := ⟨Fn.fopen.fn,place_fopen⟩
  have found : image.entry "fopen"=some item := Image.ofList_entry (code:=code) namesNodup (e:=item)
    (i:=entries.findIdx (fun e => e.fn.name=="fopen")) rfl
  exact ⟨lookup,⟨rfl,_,rfl,rfl⟩,0x40886b,Image.blockAddr_of_entry found 17,Image.blockAddr_of_entry found 18⟩

set_option maxRecDepth 8192 in
theorem closeAddr : image.blockAddr "fopen" 18=some 0x40886d := Image.ofList_blockAddr (code:=code) namesNodup
  (e:=⟨Fn.fopen.fn,place_fopen⟩) (i:=entries.findIdx (fun e => e.fn.name=="fopen")) rfl 18

theorem closeStep (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    (block 17 Fn.fopen.b17 v m s).step image=.kernel v m (.block "fopen" 17 18 s) := by
  apply KernelStep.instruction closeSite
  rw [Thread.blockStep_enter lookup,Fn.fopen.b17_eval,Thread.transfer_call_sys]
  congr 1
  change v.select (RegMap.args (entryMap (Fn.fopen.live 17)) 55)=v
  have id : ∀ j : Fin Reg.count, (RegMap.args (entryMap (Fn.fopen.live 17)) 55)[j]=j := by decide +kernel
  apply Vector.ext; intro i hi
  simp only [Values.getElem_select]
  exact congrArg (fun j : Fin Reg.count => v[j]) (id ⟨i,hi⟩)

theorem Cleanup.captured {c token v w} (h : Cleanup c v token) (num : callNumber w=callNumber v)
    (atSite : ∀ i (hi : i<Reg.count), Live (Fn.fopen.live 17) i → w[i]=v[i]) : Cleanup c w token := by
  have same (i : Nat) (hi : i<Reg.count) (live : Live (Fn.fopen.live 17) i) := congrArg (Value.get 64) (atSite i hi live)
  refine ⟨⟨(same 4 (by decide) (by decide)).trans h.sp,(same 14 (by decide) (by decide)).trans h.r14,
    (same 15 (by decide) (by decide)).trans h.r15,?_⟩,num.trans h.number,(same 7 (by decide) (by decide)).trans h.arg,
    (same 2 (by decide) (by decide)).trans h.zero⟩
  exact (savedControls_of_eq (same 53 (by decide) (by decide))
    (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) (atSite 39 (by decide) (by decide)))).trans h.ctrl

theorem Footer.ofMemory {c m k} (f : Footer c m) (space : k.currentSpace?=m.currentSpace?)
    (backing : k.backing=m.backing) : Footer c k := by
  apply f.restore
  · intro i h; exact ⟨(f.rd i h).1,Accessible.of_space' (congrArg (·.getD {}) space) (f.rd i h).2⟩
  · intro i _; exact Musl.memLoad_of_memory space backing _ _

theorem cleanupEveryCount {K : Knows} {L : Lifting image K} {x : VM.State image} {tid c token v s file}
    (r : Cleanup c v token) (agree : Agrees L x) (p : PendingCall x tid "fopen" 17 18 s v) (only : OnlyTask x.machine tid)
    (live : DescriptorIs x.machine.external (fd token).toNat (.file file)) (nk : NoKvm x.machine.external)
    (q : CurrentQuiet x.machine.external) (handler : ¬HandlerAt x.machine.external tid 0x40886d)
    (f : Footer c x.machine.external) (ret : c.Returnable) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers)=.reject ∨
      ∃ k scope z, CloseOutcome x.machine.external (callArguments v) 0 k ∧
        CallReturns L x answers tid "fopen" 18 s (Fn.fopen.b18 place_fopen) k scope z ∧
        z.machine.external.currentFileTable?=x.machine.external.currentFileTable?.map (·.erase (fd token).toNat) ∧
        armedCount z.machine.external ≤ armedCount x.machine.external ∧ scope[22]=v[22] ∧ ∃ o, ExecWithin image 8 (block 18 Fn.fopen.b18 scope z.machine.external []) o ∧
          c.Returns o ∧ word o.values 0=0 ∧ o.store=z.machine.external := by
  have low : ((callArguments v).arg1.setWidth 32).toNat=(fd token).toNat := by rw [r.arg]; cases token <;> rfl
  have ready := Close.readyOfFile (args:=callArguments v) (low ▸ live) nk
  refine ⟨replyEvery_of_memory agree p only (CloseOutcome x.machine.external (callArguments v)) q r.number
    (fun a => close_every_of_ready _ _ a ready) (fun _ _ h => h.memory nk) (fun _ _ h => h.processes nk)
    (fun _ _ h => h.restart) (fun _ _ h => h.armedCount nk) (close_reply_exists _ _ ready profileCpu) lookup (by rfl) closeAddr handler,?_⟩
  intro answers
  rcases p.reply_close_every agree q r.number ready lookup (by rfl) closeAddr handler answers with reject|⟨raw,k,out,scope,z,regs,resume⟩
  · exact .inl reject
  · have rawEq := Close.live_result (low ▸ live) out
    subst raw
    obtain ⟨cur,tasks,spaces,backing⟩ := out.kept nk
    have selected : k.currentSpace?=x.machine.external.currentSpace? := by
      have table : k.task?=x.machine.external.task? := by funext t; unfold KernelData.task?; rw [tasks]
      simp only [KernelData.currentSpace?,KernelData.currentTask?,KernelData.space?,cur,table,spaces]
    have current := cur.trans p.current
    obtain ⟨phaseSpace,bytes⟩ := resume.store.memory current
    have footer := f.ofMemory (phaseSpace.trans selected) (bytes.trans backing)
    have count := Nat.le_trans (Nat.le_of_eq resume.store.armedCount) (out.armedCount nk)
    have keep := KernelStep.returned_keeps regs
    have after_ : Remain c scope := ⟨(congrArg (Value.get 64) keep.2.1).trans r.sp,
      (congrArg (Value.get 64) keep.2.2.2.2.2.1).trans r.r14,
      (congrArg (Value.get 64) keep.2.2.2.2.2.2.1).trans r.r15,keep.2.2.2.2.2.2.2.trans r.ctrl⟩
    have dx := (congrArg (Value.get 64) (regs.2 2 (by decide) (by decide) (by decide) (by decide))).trans r.zero
    exact .inr ⟨k,scope,z,out,resume,(Close.phase_table resume.store current).trans (low ▸ Close.erased ready out),
      count,regs.2 22 (by decide) (by decide) (by decide) (by decide),closeReturn after_ dx footer ret⟩

theorem cleanupEvery {K : Knows} {L : Lifting image K} {x : VM.State image} {tid c token v s file}
    (r : Cleanup c v token) (agree : Agrees L x) (p : PendingCall x tid "fopen" 17 18 s v) (only : OnlyTask x.machine tid)
    (live : DescriptorIs x.machine.external (fd token).toNat (.file file)) (nk : NoKvm x.machine.external)
    (q : CurrentQuiet x.machine.external) (handler : ¬HandlerAt x.machine.external tid 0x40886d)
    (nt : NoArmedTimer x.machine.external) (f : Footer c x.machine.external) (ret : c.Returnable) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers)=.reject ∨
      ∃ k scope z, CloseOutcome x.machine.external (callArguments v) 0 k ∧
        CallReturns L x answers tid "fopen" 18 s (Fn.fopen.b18 place_fopen) k scope z ∧
        z.machine.external.currentFileTable?=x.machine.external.currentFileTable?.map (·.erase (fd token).toNat) ∧
        NoArmedTimer z.machine.external ∧ scope[22]=v[22] ∧ ∃ o, ExecWithin image 8 (block 18 Fn.fopen.b18 scope z.machine.external []) o ∧
          c.Returns o ∧ word o.values 0=0 ∧ o.store=z.machine.external := by
  obtain ⟨progress, replies⟩ := cleanupEveryCount r agree p only live nk q handler f ret
  refine ⟨progress, fun answers => ?_⟩
  rcases replies answers with reject | ⟨k, scope, z, out, resume, table, count, rest⟩
  · exact .inl reject
  · rw [armedCount_eq_zero nt] at count
    exact .inr ⟨k, scope, z, out, resume, table, noArmedTimer_of_armedCount (Nat.eq_zero_of_le_zero count), rest⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
