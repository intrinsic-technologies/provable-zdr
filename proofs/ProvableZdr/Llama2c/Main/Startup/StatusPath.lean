import ProvableZdr.Llama2c.Main.Startup.StatusScope
import LinuxUserProofs.VM.Frames
import LinuxUserProofs.VM.CallContract

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl
abbrev MachineState := LinuxUserProofs.VM.State Img.image
noncomputable abbrev vm := linuxUserVM Img.image Img.instrs.knows

/-- A productive prefix on the actual machine, recording the pending processor
    at each reply. The step after a reply starts at its actual successor. -/
inductive Path (tid : Tid) : MachineState → Thread KernelData → MachineState → Thread KernelData →
    List (KernelState × Decision) → Prop where
  | refl {x t} : Path tid x t x t []
  | next {x y z t u v i rs} (ag : Agrees Img.instrs.lifting x) (hr : Running x tid t)
      (hs : t.step Img.image = .next u) (actual : vm.step x (.run i) = .next y [])
      (running : Running y tid u) (rest : Path tid y u z v rs) : Path tid x t z v rs
  | call {x y z last t u v i rs args m f F site cont stack regs answers}
      (ag : Agrees Img.instrs.lifting x) (hr : Running x tid t)
      (hs : t.step Img.image = .kernel args m (.block f site cont stack)) (sys : SysCall Img.image f F site cont)
      (actual : vm.step x (.run i) = .next y []) (phase : PhaseChanged x.machine.external y.machine.external tid)
      (pending : PendingCall y tid f site cont stack regs)
      (reply : vm.step y (.reply answers) = .next z []) (running : Running z tid u)
      (rest : Path tid z u last v rs) : Path tid x t last v ((y.machine,.reply answers)::rs)

/-- The abstract every-reply invariant can always finish on the same real
    machine. Its final transcript extends the exact observations already made. -/
theorem completeOfProgress {tid} {Q : List (KernelState × Decision) → Thread KernelData → Prop} {Inv}
    (game : CallsProgress Img.instrs.lifting tid (fun s d => [(s,d)]) Q Inv)
    (n : Nat) {acc x t} (hx : Inv n acc t) (ag : Agrees Img.instrs.lifting x)
    (hr : Running x tid t) (only : OnlyTask x.machine tid) :
    ∃ y u rs, Path tid x t y u rs ∧ Running y tid u ∧ Agrees Img.instrs.lifting y ∧
      OnlyTask y.machine tid ∧ Q (acc++rs) u := by
  induction n using Nat.strongRecOn generalizing acc x t with
  | ind n ih =>
    rcases game n acc t hx with stop | ⟨k,u,rfl,step,next⟩ |
      ⟨k,args,m,f,F,site,cont,stack,P,rfl,_,step,sys,ready,every,tail⟩
    · exact ⟨x,t,[],.refl,hr,ag,only,by simpa using stop⟩
    · obtain ⟨y,run,ru,ay⟩ := Img.instrs.run_step step ag hr default
      have store := thread_step_store step
      rw [(runningRel ag hr).store,(runningRel ay ru).store] at store
      have oy : OnlyTask y.machine tid := TaskAlone.of_tasks only (by rw [store])
      obtain ⟨z,v,rs,path,rv,az,oz,post⟩ := ih k (by omega) next ay ru oy
      exact ⟨z,v,rs,.next ag hr step run ru path,rv,az,oz,post⟩
    · obtain ⟨y,run,ay,phase,regs,pending,num,live⟩ := ag.run_call Img.instrs hr step sys default
      have atCall : CallAt Img.instrs.lifting tid args F f site cont stack P y regs x.machine.external :=
        ⟨ay,pending,num,live,phase.onlyTask only,(runningRel ag hr).store ▸ ready,phase⟩
      have continuations := every y regs x.machine.external atCall
      obtain ⟨answers,z,reply⟩ := continuations.some
      rcases continuations.every answers with reject | ⟨z',u,reply',ru,oz,_,_⟩
      · rw [reply] at reject; cases reject
      have same : z'=z := (StepResult.next.inj (reply'.symm.trans reply)).1
      subst z'
      have accepted := tail y regs _ answers z u atCall reply ru
      obtain ⟨last,v,rs,path,rv,al,ol,post⟩ := ih k (by omega) accepted (ay.reply reply) ru oz
      exact ⟨last,v,_,.call ag hr step sys run phase pending reply ru path,rv,al,ol,by simpa using post⟩

theorem complete {tid} {Q : List (KernelState × Decision) → Thread KernelData → Prop} {Inv}
    (game : CallsInvariant Img.instrs.lifting tid (fun s d => [(s,d)]) Q Inv)
    (n : Nat) {acc x t} (hx : Inv n acc t) (ag : Agrees Img.instrs.lifting x)
    (hr : Running x tid t) (only : OnlyTask x.machine tid) :
    ∃ y u rs, Path tid x t y u rs ∧ Running y tid u ∧ Agrees Img.instrs.lifting y ∧
      OnlyTask y.machine tid ∧ Q (acc++rs) u :=
  completeOfProgress game.next n hx ag hr only

/-- Factor the CRT caller frames out of a reached initializer while keeping the
    same processor, kernel, registers and user memory. The empty logical stack
    makes the outer return a terminal instruction of the isolated invocation. -/
theorem isolate {x : MachineState} {tid t args m stack}
    (enter : Thread.enterFn Img.image "__init_libc" args m stack = some t)
    (ag : Agrees Img.instrs.lifting x) (hr : Running x tid t) :
    ∃ y : MachineState, y.machine = x.machine ∧ Agrees Img.instrs.lifting y ∧
      Running y tid (t.withStack []) ∧ Scope.inside (t.withStack []) ∧
      Thread.enterFn Img.image "__init_libc" args m [] = some (t.withStack []) := by
  obtain ⟨y,same,ay,pos⟩ := ag.withoutFrames Img.instrs hr.position
  have newEntry := Thread.enterFn_stack (img:=Img.image) (f:="__init_libc") (args:=args) (m:=m) (stack:=stack) []
  rw [enter] at newEntry
  have fn := Thread.enterFn_eq_some enter
  obtain ⟨_,_,_,_,rfl⟩ := fn
  exact ⟨y,same,ay,⟨same ▸ hr.current,pos,same ▸ hr.user⟩,⟨by change "__init_libc" ∈ Scope.names; decide, trivial⟩,newEntry⟩

end ProvableZdr.Llama2c.Main.Startup.Status
