import ProvableZdr.Llama2c.Main.Exit.Syscall
import ProvableZdr.Llama2c.CallLegs.LocalExpiry
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnBlock
import ProvableZdr.Llama2c.Img.Fn._Exit

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Spec Spec.Llama2c Composition Composition.CallLegs

private noncomputable abbrev setup (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"_Exit",0,0,⟨v,Img.Fn._Exit.b0 Img.place__Exit,m⟩,st⟩

private theorem entry : Img.image.entry "_Exit" = some ⟨Img.Fn._Exit.fn,Img.place__Exit⟩ :=
  Image.ofList_entry Img.namesNodup (i := 114) rfl

private theorem localMoves : ExpiryLocal Img.code (Img.Fn._Exit.b0 Img.place__Exit) := by
  unfold Img.Fn._Exit.b0 UnderscoreExit.Generated.Fn._Exit.b0
  repeat' apply expiryLocal_cons
  all_goals first | trivial | intro args k file st dl tm
  all_goals first
    | (apply out_eval_expired (F := []); apply LocalWith.ofLocal; solve | simp only [x86_local])
    | (rw [exec_rip_kernel (by intro t; rfl),exec_rip_kernel (by intro t; rfl)]; rfl)

private theorem pureMoves : ReturnBlock.ReadOnly (Img.Fn._Exit.b0 Img.place__Exit) := by
  simp only [Img.Fn._Exit.b0,UnderscoreExit.Generated.Fn._Exit.b0,ReturnBlock.ReadOnly,and_true]
  repeat' constructor
  all_goals intro args m v k ev
  all_goals first
    | (change some (_,m) = some (v,k) at ev; cases ev; rfl)
    | (rw [exec_rip_kernel (by intro t; rfl)] at ev; cases ev; rfl)

private def DecodeAt (u : Thread KernelData) : Prop := ∃ pc, Thread.pc Img.image u = some pc ∧
  0x401000 ≤ pc.toNat ∧ pc.toNat + 15 ≤ 0x401000+69718 ∧ Startup.Instruction.ordinary pc = true ∧ outsideSites pc = true

private inductive RawWalk (status : BitVec 32) : Nat → Thread KernelData → Prop where
  | stop {u} (site : Exit.Raw.AtSyscall status u) : RawWalk status 0 u
  | move {n u v} (decode : DecodeAt u) (locality : ExpiryLocal Img.code u.cursor.body)
      (next : u.step Img.image = .next v) (store : v.cursor.store = u.cursor.store)
      (tail : RawWalk status n v) : RawWalk status (n+1) u

private theorem RawWalk.expire {status n u} (walk : RawWalk status n u) (f st dl tm) :
    RawWalk status n (u.withStore (expiredKernel u.cursor.store f st dl tm)) := by
  induction walk with
  | stop site => exact .stop (site.withStore _)
  | move decode locality next store _ ih =>
    exact .move decode locality (BuildTokenizerSampler.stepExpiredOfLocal locality next f st dl tm)
      (congrArg (fun k => expiredKernel k f st dl tm) store) ih

private theorem cleanMove : Startup.Instruction.ordinary 0x40cb20 = true ∧
    Startup.Instruction.ordinary 0x40cb23 = true := by
  delta Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

private theorem setupWalk (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {status : BitVec 32} (codeAt : v[7].get 32 = status) :
    RawWalk status 2 (setup v m st) := by
  obtain ⟨w,all,nr,arg⟩ := Exit.Raw.moves v m st
  have walk := LocalExpiry.Walk.ofBlock all (Image.func_of_entry entry) (by change 2 ≤ 2; decide) localMoves
  cases walk with
  | @succ _ _ mid _ l0 first rest =>
    cases rest with
    | succ l1 second done_ =>
      cases done_
      have one : StepsN Img.image 1 (setup v m st) mid := .succ first (.zero _)
      have ⟨name,label,index,mem⟩ := ReturnBlock.interior one (Image.func_of_entry entry) (by change 1 < 2; decide) pureMoves
      have pc₀ : Thread.pc Img.image (setup v m st) = some 0x40cb20 := by
        change (Img.image.entry "_Exit").map _ = _
        rw [entry]; rfl
      have pc₁ : Thread.pc Img.image mid = some 0x40cb23 := by
        change (Img.image.entry mid.fn).map _ = _
        rw [name,show (setup v m st).fn = "_Exit" from rfl,entry]
        rw [label,index]
        change some (Img.place__Exit.pc Img.Fn._Exit.code 1) = some 0x40cb23
        rfl
      exact .move ⟨_,pc₀,by decide,by decide,cleanMove.1,by decide⟩ l0 first mem
        (.move ⟨_,pc₁,by decide,by decide,cleanMove.2,by decide⟩ l1 second mem.symm
          (.stop ⟨w,st,rfl,nr,by rw [codeAt] at arg; exact arg⟩))

private theorem walkFinish {l : Launch} {status : BitVec 32} (allowed : status=0 ∨ status=1) (budget : Nat) {n x u}
    (walk : RawWalk status n u) (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (safe : Safe l.initial x.machine l.tid l.ports) (ready : ExitReady x.machine.external l.tid)
    (only : OnlyTask x.machine l.tid)
    (owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, x.machine.external.socket? id = none) (room : n+6+armedCount x.machine.external ≤ budget) :
    ExitPath l x.machine budget := by
  induction budget generalizing n x u with
  | zero => omega
  | succ b ih =>
    cases walk with
    | stop h => exact finishSiteOfStatus allowed _ ag run h safe ready only owner absent room
    | @move n u v decode loc next mem tail =>
      obtain ⟨t,was,phase⟩ := run.user
      have store := ((ag.tasks l.tid _ run.position).user was phase).2.2.2.2.2
      obtain ⟨_,enabled,_⟩ := Img.instrs.run_step next ag run {}
      obtain ⟨pc,at_,lo,hi,good,away⟩ := decode
      apply ExitPath.turn (SiteState.running ag run at_ (.inl away))
        (StateFacts.of_running ag run) safe (advanceOfProductive (step_next enabled).1 rfl)
      intro d passive
      rcases ag.lone_running Img.instrs run only next d with rej | ⟨rfl,sched⟩ |
        ⟨i,y,rfl,go,runs,agrees,one,_⟩ | ⟨file,as,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
      · exact .inl (.inl (step_reject.mp rej))
      · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
      · obtain ⟨t',found,user⟩ := runs.user
        have current := ((agrees.tasks l.tid _ runs.position).user found user).2.2.2.2.2
        have kernel := current.symm.trans (mem.trans store)
        have obs := ordinaryObserved ag run at_ lo hi good i
        exact .inr ⟨_,(step_next go).1,obs,
          ih tail agrees runs (safeAtKernel kernel safe) (kernel ▸ ready) one (kernel ▸ owner)
            (kernel ▸ absent) (by rw [kernel]; omega)⟩
      · rcases ag.trigger_every file as with rejected | ⟨_,st,dl,tm,found,target,_,go,spent⟩
        · exact .inl (.inl (step_reject.mp rejected))
        · have moved := (RawWalk.move ⟨pc,at_,lo,hi,good,away⟩ loc next mem tail).expire file st dl tm
          rw [store] at moved
          exact .inr ⟨_,(step_next go).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
            ih moved (ag.expired ..) (run.expired ..) (BuildTokenizerSampler.safeAfterExpiry dl tm safe found target)
              ready.expired (onlyTask_expiredKernel only file st dl tm) owner absent (by omega)⟩
      · obtain ⟨_,_,alone,_⟩ := ready.alone
        exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
      · exact .inl (.inl (engine_network_absent id ev (absent id)))
      · exact passive.elim

/-- The native _Exit entry for status zero or one, including its register setup,
syscall, yielding replies, staged cleanup and final child exit event. -/
theorem finishRawOfStatus {l : Launch} {status : BitVec 32} (allowed : status=0 ∨ status=1) {x : State Img.image} {u : Thread KernelData} {v st}
    (entered : Thread.enterFn Img.image "_Exit" v x.machine.external st = some u)
    (codeAt : v[7].get 32 = status) (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (safe : Safe l.initial x.machine l.tid l.ports) (ready : ExitReady x.machine.external l.tid)
    (only : OnlyTask x.machine l.tid)
    (owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, x.machine.external.socket? id = none) :
    ExitPath l x.machine (8 + armedCount x.machine.external) := by
  have ent : Thread.enterFn Img.image "_Exit" v x.machine.external st = some (setup v x.machine.external st) := by
    rw [Thread.enterFn_of_func (Image.func_of_entry entry),Thread.enter_of_blocks (Image.func_of_entry entry) rfl]; rfl
  obtain rfl := Option.some.inj (entered.symm.trans ent)
  exact walkFinish allowed _ (setupWalk v _ st codeAt) ag run safe ready only owner absent (Nat.le_refl _)

theorem finishRaw {l : Launch} {x : State Img.image} {u : Thread KernelData} {v st}
    (entered : Thread.enterFn Img.image "_Exit" v x.machine.external st = some u)
    (zero : v[7].get 32 = 0) (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (safe : Safe l.initial x.machine l.tid l.ports) (ready : ExitReady x.machine.external l.tid)
    (only : OnlyTask x.machine l.tid)
    (owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, x.machine.external.socket? id = none) :
    ExitPath l x.machine (8 + armedCount x.machine.external) :=
  finishRawOfStatus (.inl rfl) entered zero ag run safe ready only owner absent

end ProvableZdr.Llama2c.Main.Exit
