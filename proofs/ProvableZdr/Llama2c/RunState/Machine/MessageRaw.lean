import ProvableZdr.Llama2c.RunState.Machine.MessageGroup
import ProvableZdr.Llama2c.RunState.Machine.MessageCall
import ProvableZdr.Llama2c.RunState.Machine.MessageExitSites

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Img Spec Composition Composition.CallLegs Llama2c.Main.Exit
open LinuxUserProofs.Musl.ExitProof (exitAt)

private abbrev rawBlock (b : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"_Exit",b,0,⟨v,body,m⟩,stack⟩

private theorem groupSite {l : Launch} {v m rs} {x : LinuxUserProofs.VM.State image}
    (nr : callNumber v=Syscalls.ExitGroup.number) (status : (callArguments v).arg1=1)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (rawBlock 1 (Fn._Exit.b1 place__Exit) v m rs))
    (ready : TravelReady l x.machine) (pipe : PipeFrame l x.machine) :
    TerminalGame l x (6+armedCount x.machine.external) := by
  let body := Fn._Exit.b1 place__Exit
  let u := rawBlock 1 body v m rs
  have sel : Exit.Raw.AtSyscall 1 u := ⟨v,rs,rfl,nr,status⟩
  obtain ⟨task,found,phase⟩ := run.user
  have physical := ((ag.tasks l.tid _ run.position).user found phase).2.2.2.2.2
  have memory : m=x.machine.external := physical
  obtain ⟨args,kernel,number,same⟩ : ∃ args, (∀ k, (u.withStore k).step image=.kernel args k (.block "_Exit" 1 2 rs)) ∧
      callNumber args=callNumber v ∧ (callArguments args).arg1=(callArguments v).arg1 := by
    refine ⟨?actual,?exec,?number,?argument⟩
    case exec =>
      intro k
      rw [Thread.step_last (Image.func_of_entry MessageExitSites.rawEntry) (by change ¬1<1;decide)]
      change Thread.transfer image _ _ _ ((UnderscoreExit.Generated.Fn._Exit.b1 place__Exit).eval _ v k)=_
      rw [UnderscoreExit.Generated.Fn._Exit.b1_eval];rfl
    · rfl
    · rfl
  have pc (k : KernelData) : OrdinaryPC (u.withStore k) := by
    exact ⟨0x40cb28,(sel.withStore k).pc,by decide,by decide,by shutdown_decoder,.inl (by decide)⟩
  have location : Running x l.tid (u.withStore x.machine.external) := by
    rw [←memory];exact run
  have syscall : SysCall image "_Exit" (Fn._Exit.fn.ir place__Exit) 1 2 := by
    refine ⟨Image.func_of_entry MessageExitSites.rawEntry,⟨rfl,_,rfl,rfl⟩,_,Image.blockAddr_of_entry MessageExitSites.rawEntry 1,?_⟩
    rw [Image.blockAddr_of_entry MessageExitSites.rawEntry 2];rfl
  apply messageCallGame (u:=u) (suffix:=5) syscall kernel pc (fun _ => True) (fun _ _ _ _ _ => trivial) _
    _ ag location ready pipe trivial (memory ▸ .refl _) (by omega)
  rintro y regs prior ay vr pp _ _ _ pending captured live
  apply groupPendingGame pending (captured.trans (number.trans nr)) _ ay vr pp
  change regs[7].get 64=1
  have isLive : Live ((Fn._Exit.fn.ir place__Exit).live 1) 7 := by decide +kernel
  rw [live 7 (by decide) isLive]
  exact same.trans status

/-- The final libc CALL and two register instructions reach the modeled
    exit_group entry with the argument restored by the cleanup. -/
theorem messageRawGame {l : Launch} {v m stack} {x : LinuxUserProofs.VM.State image}
    (codeAt : v[3].get 32=1) (space : Writable code m (word v 4-8) 8)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (exitAt 10 (Fn.exit.b10 place_exit) v m stack))
    (ready : TravelReady l x.machine) (pipe : PipeFrame l x.machine) : TerminalGame l x (10+armedCount x.machine.external) := by
  obtain ⟨args,call,_,arg,_⟩ := Exit.exit_call10 (stack:=stack) space
  let k := memStore m (word v 4-8) (place_exit.pc Fn.exit.code 21)
  let frames := .call "exit" 11 (some ⟨64,place_exit.pc Fn.exit.code 21⟩)::stack
  obtain ⟨w,moves,nr,raw⟩ := Exit.Raw.moves args k frames
  have start : Thread.enterFn image "_Exit" args k frames=some (rawBlock 0 (Fn._Exit.b0 place__Exit) args k frames) := by
    rw [Thread.enterFn_of_func (Image.func_of_entry MessageExitSites.rawEntry)];rfl
  change (exitAt 10 _ v m stack).blockStep image=.ofOption (Thread.enterFn image "_Exit" args k frames) at call
  rw [start] at call
  have first := (MessageExitSites.callRaw.checked Exit.func_exit (by rfl)).edge Exit.func_exit (by decide) call
  have lookup := Image.func_of_entry MessageExitSites.rawEntry
  have second := (MessageExitSites.setupRaw.checked lookup (by rfl)).span lookup ⟨2,Nat.le_refl _,moves⟩ (by decide)
  have low : (v[3].get 64).setWidth 32=1 := (BitVec.setWidth_setWidth_of_le v[3].bits (by decide : 32≤64)).trans codeAt
  have a : args[7].get 32=1 := by rw [arg,low];rfl
  have value : (callArguments w).arg1=1 := by rw [raw,a];rfl
  exact messageSpanGame (suffix:=6) (first.trans second) (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun ay running vr pp _ _ => groupSite nr value ay running vr pp) ag run ready pipe trivial

end ProvableZdr.Llama2c.RunState.Machine
