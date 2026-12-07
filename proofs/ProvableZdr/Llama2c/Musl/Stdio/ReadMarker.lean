import ProvableZdr.Llama2c.Musl.Stdio.Input
import LinuxUserProofs.VM.Read

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

namespace ReadMarker

def advance (terminal : Tty) := { terminal with inputCursor := terminal.inputCursor+1 }

private theorem copy_empty {k : KernelData} {space : AddressSpace} (selected : k.currentSpace? = some space)
    (p : Nat) : k.copyToUser p [] = some k := by
  cases ht : k.currentTask? with
  | none => simp [KernelData.currentSpace?,ht] at selected
  | some task =>
    simp only [KernelData.copyToUser,ht,Option.bind_eq_bind,Option.bind_some,List.length_nil]
    have unchanged : k.copyFilePages task.space p 0 = k := rfl
    rw [unchanged,selected]; rfl

private theorem effect {k : KernelData} {space : AddressSpace} {args : RawArguments} {id : TtyId}
    {terminal : Tty} {tail : List Tty.Input} {value : BitVec 64} {dst : KernelData}
    (canon : terminal.canonical = true) (queue : terminal.remainingInput = .endOfFile :: tail)
    (pos : args.arg3.toNat ≠ 0) (selected : k.currentSpace? = some space)
    (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
    (out : ReadTtyOutcome k space args id terminal [] value dst) :
    value = 0 ∧ dst = k.modifyTty id (fun _ => advance terminal) := by
  cases out with
  | outside bad => rw [range] at bad; contradiction
  | read _ bytes next mem consumed copied =>
    have empty := (read_marker canon queue (count := readDequeued args.arg3.toNat 0 (readBound k space args [])) pos).1
    simp only [List.length_nil] at consumed
    rw [empty] at consumed
    cases consumed
    simp only [List.take_nil,copy_empty selected,Option.some.injEq] at copied
    subst mem
    exact ⟨by simp [readResult],rfl⟩

private theorem same_tty {k : KernelData} {a : RawArguments} {f g : OpenFile} {i j : TtyId}
    (one : ReadTtyFile k a f i) (two : ReadTtyFile k a g j) : i = j := by
  obtain ⟨t,e,ta,entry,file,tty,_⟩ := one
  obtain ⟨u,d,tb,item,description,other,_⟩ := two
  rw [ta] at tb
  cases tb
  rw [entry] at item
  cases item
  rw [file] at description
  cases description
  rw [tty] at other
  exact OpenTarget.tty.inj other

/-- If a readable stdin selects a canonical tty with VEOF at its head, the
kernel outcome is zero and advances exactly one input entry. No user buffer
or unrelated kernel field is changed. -/
theorem outcome {k : KernelData} {args : RawArguments} {id : TtyId} {terminal : Tty}
    {tail : List Tty.Input} {file : OpenFile} {value : BitVec 64} {dst : KernelData}
    (tty : ReadTtyFile k args file id) (present : k.tty? id = some terminal)
    (canon : terminal.canonical = true) (queue : terminal.remainingInput = .endOfFile :: tail)
    (pos : args.arg3.toNat ≠ 0) (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
    (out : ReadOutcome k args value dst) :
    value = 0 ∧ dst = k.modifyTty id (fun _ => advance terminal) ∧ (advance terminal).remainingInput = tail := by
  have available : terminal.availableInput? = some [] := by
    simp only [Tty.availableInput?,canon,↓reduceIte,queue]; rfl
  have suffix := (read_marker canon queue (count := 0) pos).2
  cases out with
  | badf missing =>
    obtain ⟨t,e,tab,entry,descr,_,allowed⟩ := tty
    exact (missing ⟨t,e,file,tab,entry,descr,allowed⟩).elim
  | @tty id' term' line space value dst fromFile atTty atLine selected trans =>
    obtain ⟨t,e,g,tab,entry,descr,target,readable⟩ := fromFile
    have eq := same_tty tty (show ReadTtyFile k args g id' from ⟨t,e,tab,entry,descr,target,readable⟩)
    subst id'
    rw [present] at atTty
    cases atTty
    rw [available] at atLine
    cases atLine
    obtain ⟨zero,next⟩ := effect canon queue pos selected range trans
    exact ⟨zero,next,suffix⟩
  | ttyOutside _ _ bad => rw [range] at bad; contradiction
  | ttyZero _ _ zero _ => contradiction
  | ttyAgain fromFile atTty _ empty _ _ =>
    have eq := same_tty tty fromFile
    subst_vars
    rw [present] at atTty
    cases atTty
    rw [available] at empty
    contradiction


/-- The marker read requires no oracle answers. The empty list succeeds,
advances just the terminal cursor and writes no user bytes. Each nonempty
answer list is rejected for its extra answers. -/
theorem execute {k : KernelData} {args : RawArguments} {id : TtyId} {terminal : Tty}
    {tail : List Tty.Input} {file : OpenFile} (ready : ReadReady k args) (tty : ReadTtyFile k args file id)
    (present : k.tty? id = some terminal) (canon : terminal.canonical = true)
    (queue : terminal.remainingInput = .endOfFile :: tail)
    (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true) (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k 0 args answers cpu = if answers = [] then
      .ok ⟨.returns 0,k.modifyTty id (fun _ => advance terminal),[]⟩ else .error (.input .extra) := by
  obtain ⟨table,entry,tab,slot,descr,ft,readable⟩ := tty
  obtain ⟨tab',eq,matching⟩ := ready.table
  rw [tab] at eq; cases eq
  obtain ⟨f,found,valid⟩ := matching entry slot
  rw [descr] at found; cases found
  obtain ⟨id',term',line,target,get,master,_,available,access⟩ := valid readable
  rw [ft] at target; cases target
  rw [present] at get; cases get
  have emptyLine : terminal.availableInput? = some [] := by simp only [Tty.availableInput?,canon,↓reduceIte,queue]; rfl
  rw [emptyLine] at available; cases available
  obtain ⟨space,selected,_⟩ := ready.space
  obtain ⟨c,idEq,termEq,buf,request,lineEq,bound,run⟩ :=
    read_execute_run_tty (growths := some []) (cpu := cpu) k args answers table entry file space id terminal []
      tab slot descr ft readable present master canon selected range ready.count emptyLine (access range)
  have input : c.tty.readInput c.request (readDequeued c.request c.line.length c.bound) = some ([],advance terminal) := by
    rw [termEq,request]
    exact (read_marker canon queue ready.count).1
  have effect := readTtyEffect_run (growths := some []) (cpu := cpu) k c answers [] (advance terminal) input
  rw [effect] at run
  simp only [List.take_nil,copy_empty selected,idEq,readResult,List.isEmpty_nil,Bool.not_true,Bool.and_false,
    Bool.false_eq_true,↓reduceIte,List.length_nil] at run
  have active : k.currentTask?.isSome = true := by
    cases ht : k.currentTask? with
    | none => simp [KernelData.currentSpace?,ht] at selected
    | some => rfl
  exact runOutcome_release_rest k _ answers answers _ 0
    (growingStacks_run_ok _ ⟨k,answers,[],none,cpu⟩ _ _ run) (by rw [←ready.kvm]; rfl) active

end ReadMarker
end ProvableZdr.Llama2c.Musl.Stdio
