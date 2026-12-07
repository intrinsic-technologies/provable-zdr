import ProvableZdr.Llama2c.Musl.Stdio.FopenBranch
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
theorem openSite : SysCall image "fopen" (Fn.fopen.ir place_fopen) 4 5 := by
  let item : Entry KernelData := ⟨Fn.fopen.fn,place_fopen⟩
  have found : image.entry "fopen"=some item := Image.ofList_entry (code:=code) namesNodup (e:=item)
    (i:=entries.findIdx (fun e => e.fn.name=="fopen")) rfl
  exact ⟨lookup,⟨rfl,_,rfl,rfl⟩,0x408804,Image.blockAddr_of_entry found 4,Image.blockAddr_of_entry found 5⟩

set_option maxRecDepth 8192 in
theorem openAddr : image.blockAddr "fopen" 5=some 0x408806 := Image.ofList_blockAddr (code:=code) namesNodup
  (e:=⟨Fn.fopen.fn,place_fopen⟩) (i:=entries.findIdx (fun e => e.fn.name=="fopen")) rfl 5

theorem capture {c raw v} (r : OpenEntry.Request c raw) (num : callNumber v=callNumber raw)
    (atSite : ∀ i (hi : i<Reg.count), Live (Fn.fopen.live 4) i → v[i]=raw[i]) :
    OpenEntry.Request c v ∧ v[22]=raw[22] := by
  have same (i : Nat) (hi : i<Reg.count) (l : Live (Fn.fopen.live 4) i) := congrArg (Value.get 64) (atSite i hi l)
  refine ⟨⟨num.trans r.number,(same 7 (by decide) (by decide)).trans r.path,(same 6 (by decide) (by decide)).trans r.flags,
    (same 2 (by decide) (by decide)).trans r.createMode,(same 4 (by decide) (by decide)).trans r.stack,
    (same 3 (by decide) (by decide)).trans r.mode,(same 12 (by decide) (by decide)).trans r.r12,
    (same 13 (by decide) (by decide)).trans r.r13,(same 14 (by decide) (by decide)).trans r.r14,
    (same 15 (by decide) (by decide)).trans r.r15,?_⟩,atSite 22 (by decide) (by decide)⟩
  apply Eq.trans _ r.ctrl
  exact savedControls_of_eq (same 53 (by decide) (by decide))
    (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) (atSite 39 (by decide) (by decide)))

theorem memory {k t c f v dst} (r : OpenEntry.Returned k t c f v dst) :
    dst.current=k.current ∧ dst.tasks=k.tasks ∧ dst.spaces=k.spaces ∧ dst.backing=k.backing ∧
      dst.processes=k.processes ∧ dst.currentSpace?=k.currentSpace? := by
  rcases r with ⟨_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Opening a regular file installs a fresh, unarmed description. -/
theorem openArmedCount {k t c f v dst} (r : OpenEntry.Returned k t c f v dst) :
    armedCount dst = armedCount k := by
  rcases r with ⟨_, _, rfl⟩ | ⟨_, _, _, task, _, rfl⟩
  · rfl
  apply Std.TreeMap.Equiv.size_eq
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro q
  change ((k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile _)).filter
    (fun _ file => isArmed file))[q]? = (armedTimers k)[q]?
  simp only [armedTimers, Std.TreeMap.getElem?_filter', Std.TreeMap.getElem?_insert]
  by_cases eq : k.freshOpenFile = q
  · subst q
    have fresh := OpenLookup.freshDescription k
    rw [Std.TreeMap.get?_eq_getElem?] at fresh
    simp [fresh, OpenLookup.releaseFile, isArmed]
  · have cmp : compare k.freshOpenFile q ≠ .eq := by simpa using eq
    simp [cmp]

theorem quiet {k t c f v dst} (r : OpenEntry.Returned k t c f v dst) (nt : NoArmedTimer k) : NoArmedTimer dst := by
  rcases r with ⟨_,_,rfl⟩|⟨_,_,_,task,_,rfl⟩
  · exact nt
  · intro id description state deadline found timer
    change (k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile _)).get? id=some description at found
    rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; contradiction
    · exact nt id description state deadline found timer

/-- Every pending reply on the actual VM either rejects or resumes fopen with
the classified kernel result and all of the syscall's saved registers. -/
theorem everyOfReplies {K : Knows} {L : Lifting image K} {x : VM.State image} {tid ckpt tok token v s}
    (agree : Agrees L x) (p : PendingCall x tid "fopen" 4 5 s v) (only : OnlyTask x.machine tid)
    (all_ : ∀ answers, (∃ err, Syscalls.execute x.machine.external (callNumber v) (callArguments v) answers profileCpu =
        .error (.input err)) ∨ ∃ raw dst, OpenEntry.Returned x.machine.external token ckpt tok raw dst ∧
        Syscalls.execute x.machine.external (callNumber v) (callArguments v) answers profileCpu = .ok ⟨.returns raw,dst,[]⟩)
    (some_ : ∃ answers raw dst, OpenEntry.Returned x.machine.external token ckpt tok raw dst ∧
        Syscalls.execute x.machine.external (callNumber v) (callArguments v) answers profileCpu = .ok ⟨.returns raw,dst,[]⟩)
    (q : CurrentQuiet x.machine.external) (handler : ¬HandlerAt x.machine.external tid 0x408806) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers)=.reject ∨
      ∃ raw k, OpenEntry.Returned x.machine.external token ckpt tok raw k ∧ ∃ scope z, ReturnedRegs v raw scope ∧
        CallReturns L x answers tid "fopen" 5 s (Fn.fopen.b5 place_fopen) k scope z := by
  let R := OpenEntry.Returned x.machine.external token ckpt tok
  have mem (v k) (h : R v k) := memory h
  have space (v k) (h : R v k) : k.current=x.machine.external.current ∧ k.tasks=x.machine.external.tasks ∧
      k.spaces=x.machine.external.spaces ∧ CodeKept x.machine.external k code :=
    ⟨(mem v k h).1,(mem v k h).2.1,(mem v k h).2.2.1,CodeKept.of_backing (mem v k h).2.2.2.1⟩
  have proc (v k) (h : R v k) := (mem v k h).2.2.2.2.1
  have arm (v k) (h : R v k) : armedCount k≤armedCount x.machine.external := Nat.le_of_eq (openArmedCount h)
  have restart (v k) (h : R v k) := OpenEntry.Returned.noRestart h
  exact ⟨replyEvery_of_memory agree p only R q rfl all_ space proc restart arm some_ lookup (by rfl) openAddr handler,
    p.reply_memory_every agree R q rfl all_ space proc restart lookup (by rfl) openAddr handler⟩

theorem every {K : Knows} {L : Lifting image K} {x : VM.State image} {tid initial entryTid sess ckpt tok token c v s}
    (files : Spec.Llama2c.FilesAre initial entryTid sess ckpt tok) (r : OpenEntry.Request c v)
    (agree : Agrees L x) (p : PendingCall x tid "fopen" 4 5 s v) (only : OnlyTask x.machine tid)
    (env : OpenEntry.KernelRoom x.machine.external (word c.args 7) token)
    (fs : x.machine.external.fileSystem=initial.external.fileSystem) (q : CurrentQuiet x.machine.external)
    (_nt : NoArmedTimer x.machine.external) (handler : ¬HandlerAt x.machine.external tid 0x408806) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers)=.reject ∨
      ∃ raw k, OpenEntry.Returned x.machine.external token ckpt tok raw k ∧ ∃ scope z, ReturnedRegs v raw scope ∧
        CallReturns L x answers tid "fopen" 5 s (Fn.fopen.b5 place_fopen) k scope z := by
  obtain ⟨all_, some_⟩ := OpenEntry.replies files r env fs profileCpu
  exact everyOfReplies agree p only all_ some_ q handler

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
