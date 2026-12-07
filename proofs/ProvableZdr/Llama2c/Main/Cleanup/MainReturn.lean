import ProvableZdr.Llama2c.Main.Cleanup.SavedAtBack
import ProvableZdr.Llama2c.Main.Cleanup.Locality
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix
import ProvableZdr.Llama2c.Main.Cleanup.Sites
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnMemory
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnBlock
import ProvableZdr.Llama2c.Main.Startup.InstructionFetch
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionSpan

namespace ProvableZdr.Llama2c.Main.Cleanup.Epilogue

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Composition.CallLegs
open LinuxUserProofs.Platform Spec.Llama2c

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

private theorem readsOnly : ReturnBlock.ReadOnly (Img.Fn.main.b30 Img.place_main) := by
  simp only [Img.Fn.main.b30,ReturnBlock.ReadOnly,and_true]
  repeat' constructor
  all_goals intro args m v k ev
  all_goals first
    | (change some (_,m) = some (v,k) at ev; cases ev; rfl)
    | (rw [exec_rip_kernel (by intro t; rfl)] at ev; cases ev; rfl)
    | (rw [exec_pop_kernel (by intro t; rfl)] at ev; split at ev <;> cases ev; rfl)
    | (rw [exec_ret_kernel (by intro t; rfl)] at ev; split at ev <;> cases ev; rfl)

private noncomputable def pcAt (j : Nat) : BitVec 64 :=
  Img.place_main.pc Img.Fn.main.code (Img.Fn.main.code.firsts.get 30 + j)

private theorem clean : ∀ j : Fin 9, Startup.Instruction.ordinary (pcAt j) = true := by
  delta Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

private theorem bounds : ∀ j : Fin 9, 0x401293 ≤ (pcAt j).toNat ∧ (pcAt j).toNat < 0x4012d0 := by decide +kernel

private theorem frameAfter {l s t base} (history : ReturnStores s.external t.external)
    (res : Resources l s base)
    (fs : (argsOf (ThreadContext.capture t))[53] = (argsOf (ThreadContext.capture s))[53])
    (df : (argsOf (ThreadContext.capture t))[22] = (argsOf (ThreadContext.capture s))[22]) :
    Resources l t base := by
  have geo {m} (path : ReturnStores s.external m) :
      Mallocng.ErrnoOk (heapEnv l) m 0x418078 ∧ Memory.space m = Memory.space s.external := by
    induction path with
    | start => exact ⟨res.errno,rfl⟩
    | expire _ _ _ _ _ ih => exact ⟨⟨ih.1.1,ih.1.2.1,ih.1.2.2.1,ih.1.2.2.2⟩,ih.2⟩
  obtain ⟨errno,space⟩ := geo history
  exact ⟨(congrArg (Value.get 64) fs).trans res.fs,errno,(congrArg (Value.get 1) df).trans res.df,
    res.aligned,res.window.of_space space,res.foreignStack,res.stackBase⟩

/-- 'j' counts the instructions retired in main. 'turns' is the concrete
decision list, retaining every accepted trigger and schedule. -/
private structure Cursor (l : Launch) (ds turns : List Decision) (j : Nat)
    (x : State Img.image) (t : Thread KernelData) : Prop where
  prefix_ : OutsidePrefix l ds turns
  state : atPrefix l (ds++turns) = x.machine
  stores : ReturnStores (atPrefix l ds).external x.machine.external
  agree : Agrees Img.instrs.lifting x
  run : Running x l.tid t
  only : OnlyTask x.machine l.tid
  count : j ≤ 9
  path : StepsN Img.image j (before (argsOf (ThreadContext.capture (atPrefix l ds))) x.machine.external) t

variable {l : Launch} {ds turns : List Decision} {j : Nat} {x : State Img.image} {t : Thread KernelData}

private theorem Cursor.replay {H} (c : Cursor l ds turns j x t) (cut : CutState l .transformerFreed ds H) :
    let v := argsOf (ThreadContext.capture (atPrefix l ds))
    ∃ w, Popped v x.machine.external w ∧ StepsN Img.image 9 (before v x.machine.external) (CRT.before w x.machine.external []) := by
  intro v
  have sp : word v 4 = reg (atPrefix l ds) .rsp := argsOf_get64 _ 4 (by decide)
  obtain ⟨rd,pc⟩ := stack cut.saved
  exact walk _ _ (fun _ h => sp ▸ c.stores.readable (rd _ h)) (by rw [sp,c.stores.load,pc])

private theorem Cursor.boundary {H} (c : Cursor l ds turns 9 x t) (cut : CutState l .transformerFreed ds H)
    (at_ : At l .transformerFreed (atPrefix l ds)) : SiteBoundary l .mainBack (ds++turns) := by
  obtain ⟨w,popped,all⟩ := c.replay cut
  have last := ReturnBlock.unique c.path all
  have running := last ▸ c.run
  obtain ⟨_,bound⟩ := runningAt c.agree running
  obtain ⟨e,entry,pc⟩ := bound.rip
  obtain ⟨_,_,_,_,addr⟩ := Cut.mainBack.linkedBlock
  have rip : x.machine.RIP = Cut.mainBack.pc :=
    pc.trans (Option.some.inj ((Image.blockAddr_of_entry entry 2).symm.trans addr))
  have physical := registers Img.instrs c.agree running
  have states : ∀ i ∈ [0,3,4,5,12,13,14,15,22,53], ∀ h : i < Reg.count,
      (argsOf (ThreadContext.capture (atPrefix l (ds++turns))))[i] = w[i] := by rwa [c.state]
  obtain ⟨saved,layout,sp⟩ := savedAtBack cut.saved popped (fun a => c.stores.load a 64) states
  have hist : ReturnStores (atPrefix l ds).external (atPrefix l (ds++turns)).external := c.state ▸ c.stores
  have res := frameAfter hist cut.extra.1 ((states 53 (by decide) (by decide)).trans popped.fs)
    ((states 22 (by decide) (by decide)).trans popped.df)
  have extra : MainBackSlot l H (atPrefix l (ds++turns)) := by
    refine ⟨?_,cut.extra.2⟩
    change Resources _ _ (reg _ .rsp-976)
    rwa [sp,BitVec.add_sub_cancel]
  exact hist.boundary cut (by decide) at_ c.prefix_ (c.state ▸ c.run.current) (c.state ▸ c.run.user)
    (c.state ▸ rip) layout cut.budget (c.state ▸ Reentry.ofRunning Img.instrs rfl c.agree running .mainBack rip) saved extra

private theorem Cursor.location (c : Cursor l ds turns j x t) (lt : j < 9) :
    x.machine.RIP = pcAt j ∧ t.cursor.store = x.machine.external := by
  have loc := ReturnBlock.interior c.path (F:=Img.Fn.main.ir Img.place_main) mainFn
    (by change 0+j < 9; omega) readsOnly
  obtain ⟨e,entry,rip⟩ := (runningAt c.agree c.run).2.rip
  have name : t.fn = "main" := loc.1
  rw [name] at entry
  obtain rfl := Option.some.inj ((show Img.image.entry "main" = some ⟨Img.Fn.main.fn,Img.place_main⟩ from rfl).symm.trans entry)
  have label : t.label = 30 := loc.2.1
  have index : t.index = j := by simpa only [before,Nat.zero_add] using loc.2.2.1
  rw [label,index] at rip
  exact ⟨rip,loc.2.2.2⟩

private theorem Cursor.range (c : Cursor l ds turns j x t) (lt : j < 9) :
    0x401293 ≤ x.machine.RIP.toNat ∧ x.machine.RIP.toNat < 0x4012d0 :=
  by rw [(c.location lt).1]; exact bounds ⟨j,lt⟩

private theorem Cursor.observed (c : Cursor l ds turns j x t) (lt : j < 9) (i) :
    Observed l x.machine (.run i) := by
  have range := c.range lt
  have fetch := (Startup.Instruction.fetch c.agree c.run).2 (by change 0x401000 ≤ x.machine.RIP.toNat; omega)
    (by change x.machine.RIP.toNat+15 ≤ 0x401000+69718; omega)
  change fetchBytes x.machine = Startup.Instruction.window x.machine.RIP at fetch
  rw [(c.location lt).1] at fetch
  have good := clean ⟨j,lt⟩
  change Startup.Instruction.cleanForm (X86.Decode.selectForm features64 (Startup.Instruction.window (pcAt j))) = true at good
  rw [←fetch] at good
  cases f : X86.Decode.selectForm features64 (fetchBytes x.machine) with
  | error _ => rw [f] at good; contradiction
  | ok form =>
    rw [f] at good
    have allowed : (!Forbidden form) = true := good
    refine ⟨by simp [Composition.callAt],?_⟩
    intro q h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨form,f,by simp only [Llama2c.AllowedIn,Llama2c.allowedAt,allowed,Bool.true_or]⟩

private theorem Cursor.noHeap (c : Cursor l ds turns j x t) (lt : j < 9) :
    publicRequest x.machine x.machine.RIP = none := by
  have range := c.range lt
  have miss (pc : BitVec 64) (above : 0x4012d0 ≤ pc.toNat) : x.machine.RIP ≠ pc := by
    intro eq; rw [eq] at range; omega
  simp only [publicRequest,ite_eq_right (miss 0x40639d (by decide)),ite_eq_right (miss 0x406040 (by decide)),ite_eq_right (miss 0x406127 (by decide))]


private theorem Cursor.nextInstruction {H} (c : Cursor l ds turns j x t) (lt : j < 9)
    (cut : CutState l .transformerFreed ds H) : ∃ u, t.step Img.image = .next u := by
  obtain ⟨_,_,all⟩ := c.replay cut
  have rest := ReturnBlock.tail c.path c.count all
  rw [show 9-j = (8-j)+1 by omega] at rest
  cases rest with | succ next _ => exact ⟨_,next⟩

private theorem Cursor.afterRun {H y u i} (c : Cursor l ds turns j x t) (lt : j < 9)
    (cut : CutState l .transformerFreed ds H) (step : t.step Img.image = .next u)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [])
    (agree : Agrees Img.instrs.lifting y) (run : Running y l.tid u) (only : OnlyTask y.machine l.tid) :
    Cursor l ds (turns++[.run i]) (j+1) y u := by
  have path := c.path.trans (.succ step (.zero _))
  have store : u.cursor.store = x.machine.external := by
    by_cases small : j+1 < 9
    · exact (ReturnBlock.interior path (F:=Img.Fn.main.ir Img.place_main) mainFn
        (by change 0+(j+1) < 9; omega) readsOnly).2.2.2
    · have allSteps : j+1 = 9 := by omega
      rw [allSteps] at path
      obtain ⟨_,_,all⟩ := c.replay cut
      rw [ReturnBlock.unique path all]
      rfl
  have eq := (runningAt agree run).1.symm.trans store
  have span := c.prefix_.next (by rw [c.state]; exact (step_next go).1) (by rw [c.state]; exact c.noHeap lt)
  refine ⟨span.1,span.2,eq ▸ c.stores,agree,run,only,by omega,?_⟩
  rwa [eq]

private theorem localCursor {v m n t} (path : StepsN Img.image n (before v m) t) (bound : n < 9) :
    ExpiryLocal Img.code t.cursor.body := by
  exact (BuildTokenizerSampler.localInsideBlock path mainFn (by change 0+n < 9; omega) epilogueLocality.1).2.2.2

private theorem Cursor.afterTrigger
    (c : Cursor l ds turns j x t) (away : publicRequest x.machine x.machine.RIP = none) {file answers f st dl tm}
    (found : x.machine.external.openFiles.openFiles.get? file = some f)
    (target : f.target = .timerfd st) (armed : st.timer = .armed dl)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.trigger file answers) =
      .next (expiredState x file st dl tm) []) :
    Cursor l ds (turns++[.trigger file answers]) j (expiredState x file st dl tm)
      (t.withStore (expiredKernel x.machine.external file st dl tm)) := by
  obtain ⟨span,arrived⟩ := c.prefix_.next (by rw [c.state]; exact (step_next go).1) (by rw [c.state]; exact away)
  have shift := BuildTokenizerSampler.expiredPath c.path (fun pre lt => localCursor pre (Nat.lt_of_lt_of_le lt c.count)) file st dl tm
  rw [(runningAt c.agree c.run).1] at shift
  exact ⟨span,arrived,c.stores.expire found target armed tm,c.agree.expired ..,c.run.expired ..,
    onlyTask_expiredKernel c.only file st dl tm,c.count,shift⟩

private theorem Cursor.notEnd {H} (c : Cursor l ds turns j x t)
    (cut : CutState l .transformerFreed ds H) (at_ : At l .transformerFreed (atPrefix l ds))
    (before : ¬Here carry l .mainBack x.machine) : j < 9 := by
  have le := c.count
  by_cases lt : j < 9
  · exact lt
  obtain rfl : j = 9 := by omega
  exact (before (c.state ▸ (c.boundary cut at_).1)).elim

private theorem Cursor.endCount (c : Cursor l ds turns j x t)
    (pc : x.machine.RIP = Cut.mainBack.pc) : j = 9 := by
  have le := c.count
  by_cases lt : j < 9
  · have range := c.range lt
    rw [pc] at range
    exact ((by decide : ¬ Cut.mainBack.pc.toNat < 0x4012d0) range.2).elim
  omega

private theorem Cursor.advance {H d y}
    (cut : CutState l .transformerFreed ds H) (at_ : At l .transformerFreed (atPrefix l ds))
    (c : Cursor l ds turns j x t) (before : ¬Here carry l .mainBack x.machine)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) :
    ∃ k u, Cursor l ds (turns++[d]) k y u := by
  have lt := c.notEnd cut at_ before
  obtain ⟨u,step⟩ := c.nextInstruction lt cut
  rcases c.agree.lone_running Img.instrs c.run c.only step d with reject|⟨rfl,sched⟩|
    ⟨_,_,rfl,moved,run,ag,only,_⟩|⟨file,answers,rfl,_⟩|⟨pid,rfl,_⟩|⟨id,event,rfl,_⟩|⟨_,rfl,_⟩
  · rw [reject] at go; cases go
  · rw [sched] at go; cases go
    obtain ⟨span,state⟩ := c.prefix_.next (c.state.symm ▸ (step_next sched).1) (c.state.symm ▸ c.noHeap lt)
    exact ⟨_,_,span,state.trans c.state,c.stores,c.agree,c.run,c.only,c.count,c.path⟩
  · rw [moved] at go; cases go
    exact ⟨_,_,c.afterRun lt cut step moved ag run only⟩
  · rcases c.agree.trigger_every file answers with reject|⟨_,_,_,_,found,target,armed,moved,_⟩
    · rw [reject] at go; cases go
    rw [moved] at go; cases go
    exact ⟨_,_,c.afterTrigger (c.noHeap lt) found target armed moved⟩
  · have material := c.stores.resources (t:=x.machine) (ReturnStores.Resources.atCut cut at_ (by decide))
    obtain ⟨_,_,staged,_,_⟩ := material.kernel.staged
    have edge := (step_next go).1
    rw [engine_reap_noExternalZombie pid staged.zombies] at edge
    cases edge
  · have material := c.stores.resources (t:=x.machine) (ReturnStores.Resources.atCut cut at_ (by decide))
    have edge := (step_next go).1
    rw [engine_network_absent id event (material.kernel.socketAbsent id)] at edge
    cases edge
  · exact (LinuxUserProofs.engine_externalPipeEnd_ne_next (step_next go).1).elim

private def facts {H} (cut : CutState l .transformerFreed ds H) (at_ : At l .transformerFreed (atPrefix l ds)) :
    InstructionFacts.SpanFacts l Img.instrs .mainBack ds where
  holds p x := ∃ j t, Cursor l ds p j x t
  safe := by
    rintro p x ⟨_,_,c⟩
    exact (c.stores.resources (t:=x.machine) (ReturnStores.Resources.atCut cut at_ (by decide))).safe
  network := by
    rintro p x ⟨_,_,c⟩ id event
    have k := (c.stores.resources (t:=x.machine) (ReturnStores.Resources.atCut cut at_ (by decide))).kernel
    exact engine_network_absent id event (k.socketAbsent id)
  zombies := by
    rintro p x ⟨_,_,c⟩
    have k := (c.stores.resources (t:=x.machine) (ReturnStores.Resources.atCut cut at_ (by decide))).kernel
    obtain ⟨_,_,staged,_,_⟩ := k.staged
    exact staged.zombies
  outside := by
    rintro p x ⟨_,_,c⟩ before
    exact c.noHeap (c.notEnd cut at_ before)
  sites := by
    rintro p x ⟨_,_,c⟩ before
    apply siteInCaller
    rw [c.state]
    exact .inl (c.range (c.notEnd cut at_ before))
  observe := by
    rintro p x i ⟨_,_,c⟩ before
    exact c.observed (c.notEnd cut at_ before) i
  keepRun := by
    rintro p x y i ⟨_,_,c⟩ before go
    exact c.advance cut at_ before go
  keepSchedule := by
    rintro p x ⟨_,_,c⟩ before go
    exact c.advance cut at_ before go
  keepTrigger := by
    rintro p x y file answers ⟨_,_,c⟩ before go
    exact c.advance cut at_ before go
  endpoint := by
    rintro p x ⟨j,_,c⟩ _ _ pc
    obtain rfl : j=9 := c.endCount pc
    exact c.boundary cut at_

/-- The cursor, heap and restored-register handoff all refer to the exact
decision history presented by the shared instruction-interval adapter. -/
theorem mainReturnHandoff {l ds} (normal : (Ladder.trace P l.initial ds).ending = .exhausted)
    (start : SiteBoundary l .transformerFreed ds) :
    ∃ (F : InstructionFacts.SpanFacts l Img.instrs .mainBack ds) (x : State Img.image),
      atPrefix l ds = x.machine ∧ F.Cursor x [] x 9 ∧
      armedCount x.machine.external ≤ armedCount l.initial.external := by
  obtain ⟨here,H,cut⟩ := start
  let v := argsOf (ThreadContext.capture (atPrefix l ds))
  let t := before v (atPrefix l ds).external
  let x := launchThread Img.image (atPrefix l ds) l.tid (some t)
  obtain ⟨ag,run,only⟩ := admitted here Img.instrs
  have init : Cursor l ds [] 0 x t :=
    ⟨OutsidePrefix.start normal,by rw [List.append_nil]; rfl,.start,ag,run,only,by decide,.zero _⟩
  obtain ⟨w,_,walk⟩ := init.replay cut
  have pc : Thread.pc Img.image (CRT.before w x.machine.external []) = some Cut.mainBack.pc := by
    rw [Thread.pc_entry _ _ rfl]
    exact Image.ofList_blockAddr (code:=Img.code) Img.namesNodup (i:=32) rfl 2
  refine ⟨facts cut here.1,x,rfl,?_,cut.kernel.armedBound⟩
  refine ⟨.start,⟨0,t,init⟩,t,_,ag,run,only,?_,pc⟩
  exact InstructionFacts.LocalPath.ofPrefixes walk (fun pre lt => localCursor pre lt)

/-- Musl resumes at the original return address. Each interval prefix either
precedes that RET or contains the handoff at its actual decision position. -/
theorem mainReturnAndSites (l : Launch) :
    Leg carry l .transformerFreed .mainBack ∧ SiteInterval l .transformerFreed (some .mainBack) := by
  apply InstructionFacts.SpanFacts.legAndInterval (G:=Img.instrs) (by decide) (9+armedCount l.initial.external)
  intro ds normal start
  obtain ⟨F,x,state,path,timers⟩ := mainReturnHandoff normal start
  exact ⟨F,x,9,state,path,Nat.add_le_add_left timers 9⟩

theorem mainReturn (l : Launch) : Leg carry l .transformerFreed .mainBack := (mainReturnAndSites l).1

theorem mainReturnSites (l : Launch) : SiteInterval l .transformerFreed (some .mainBack) := (mainReturnAndSites l).2

end ProvableZdr.Llama2c.Main.Cleanup.Epilogue
