import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadCall
import ProvableZdr.Llama2c.BuildTokenizer.BuildErrors

/-! The comparison block after a one-item fread (`cmp rax,1; jne`), from the
RET's successor to the field's success block, or to the shared short-read
diagnostic at block 22, as a timer-aware span. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000

/-- The comparison block on a given store. -/
noncomputable abbrev guardThread (f : Build.Field) (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block (f.label+1) f.afterBody v m entryStack

/-- The block chosen by the item count. -/
noncomputable def guardNextThread (f : Build.Field) (v w : Regs) (m : KernelData) : Thread KernelData :=
  if Llama2c.word v 0 = 1 then Build.block (f.label+2) f.successBody w m entryStack
  else Build.block 22 Fn.build_tokenizer.b22 w m entryStack

/-- Its address. -/
noncomputable def guardTarget (f : Build.Field) (v : Regs) : BitVec 64 :=
  if Llama2c.word v 0 = 1 then place_build_tokenizer.pc (Fn.build_tokenizer.fn).code
      ((Fn.build_tokenizer.fn).code.firsts.get (f.label+2) + 0)
  else place_build_tokenizer.pc (Fn.build_tokenizer.fn).code ((Fn.build_tokenizer.fn).code.firsts.get 22 + 0)

theorem guardNextPc (f : Build.Field) (v w : Regs) (m : KernelData) :
    Thread.pc image (guardNextThread f v w m) = some (guardTarget f v) := by
  unfold guardNextThread guardTarget
  split <;> exact builderPc rfl

private theorem guardLength (f : Build.Field) :
    ((Fn.build_tokenizer.ir place_build_tokenizer).counts (f.label+1)).length = 2 := by
  cases f <;> decide +kernel

theorem guardLocal (f : Build.Field) : ExpiryLocal code (f.afterBody place_build_tokenizer) := by
  cases f
  · exact Locality.b9 _ _
  · exact Locality.b13 _ _
  · exact Locality.b15 _ _
  · exact Locality.b18 _ _

/-- The comparison blocks only set flags. -/
theorem guardBodies : BodyKeeps (Fn.build_tokenizer.b9 place_build_tokenizer) ∧
    BodyKeeps (Fn.build_tokenizer.b13 place_build_tokenizer) ∧
    BodyKeeps (Fn.build_tokenizer.b15 place_build_tokenizer) ∧
    BodyKeeps (Fn.build_tokenizer.b18 place_build_tokenizer) := by
  simp only [Fn.build_tokenizer.b9,Fn.build_tokenizer.b13,Fn.build_tokenizer.b15,Fn.build_tokenizer.b18,
    BodyKeeps,and_true]
  repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_,m)=some (val,k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl | (simp only [cmpR64Imm8Effect_components,cmpR32Imm8Effect_components,cmpR64Imm32Effect_components]; rfl))] at ev; cases ev; exact h)

theorem guardBody (f : Build.Field) : BodyKeeps (f.afterBody place_build_tokenizer) := by
  cases f
  · exact guardBodies.1
  · exact guardBodies.2.1
  · exact guardBodies.2.2.1
  · exact guardBodies.2.2.2

/-- The comparison block reaches the block chosen by the count. -/
theorem guardProgram (f : Build.Field) (v : Regs) (m : KernelData) :
    ∃ w, StepsN image 2 (guardThread f v m) (guardNextThread f v w m) ∧ RegistersKeptBut [19] v w := by
  by_cases one : Llama2c.word v 0 = 1
  · obtain ⟨w,step,kept⟩ := Build.fullRead f v m entryStack one
    have path := StepsN.of_blockStep (F:=Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup step
    have len : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts (guardThread f v m).label).length -
        (guardThread f v m).index) = 2 := by
      change max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts (f.label+1)).length - 0) = 2
      rw [guardLength]; rfl
    refine ⟨w,?_,kept⟩
    unfold guardNextThread; simp only [one,↓reduceIte]
    exact len ▸ path
  · obtain ⟨w,step,kept⟩ := Build.shortRead f v m entryStack one
    have path := StepsN.of_blockStep (F:=Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup step
    have len : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts (guardThread f v m).label).length -
        (guardThread f v m).index) = 2 := by
      change max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts (f.label+1)).length - 0) = 2
      rw [guardLength]; rfl
    refine ⟨w,?_,kept⟩
    unfold guardNextThread; simp only [one,↓reduceIte]
    exact len ▸ path

/-- Expiries in sequence keep the kernel facts, with the physical facts. -/
theorem kernelRetimed {l} {s : KernelState} {k : KernelData} (kernel : KernelFacts l s)
    (phys : Calls.AllocatorReplies.PhysicalFacts l s) (times : TimersExpired s.external k) :
    KernelFacts l {s with external := k} := by
  generalize hs : s.external = a at times
  induction times generalizing s with
  | refl => subst hs; exact kernel
  | @expire a a' file opened state deadline time found target armed rest ih =>
    subst hs
    let e : Expiration := ⟨file,state,deadline,time⟩
    have arm : e.armed s.external := ⟨opened,found,target,armed⟩
    exact ih (s := e.atState s) (e.kernel kernel phys.safe arm)
      ⟨safeAfterExpiry deadline time phys.safe found target,pipeFrameAfterExpiry deadline time phys.pipe found target,
        ⟨phys.space.regions,phys.space.ordered,⟨phys.space.allocated.files,phys.space.allocated.mapped⟩⟩,phys.apart⟩ rfl

/-- Strictly inside the comparison block. -/
theorem guardInside {f v m t j} (path : StepsN image j (guardThread f v m) t) (lt : j < 2)
    (apart : Basic.Space.FilesApart m) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some (guardTarget f v) ∧
      Files m t.cursor.store := by
  have inside : (guardThread f v m).index + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts (guardThread f v m).label).length := by
    change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts (f.label+1)).length
    rw [guardLength]; omega
  obtain ⟨fn,label,index,loc⟩ := localInsideBlock path Build.lookup inside (guardLocal f)
  have files := insideBlock path Build.lookup inside (guardBody f) ⟨apart,rfl,fun _ _ _ _ => rfl⟩
  refine ⟨fn,loc,?_,files.2⟩
  rw [builderPc fn,label,index,show (guardThread f v m).label = f.label+1 from rfl,
    show (guardThread f v m).index = 0 from rfl]
  unfold guardTarget
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl|rfl <;> split <;> cases f <;> decide +kernel

/-- The facts at the RET's successor that the walk uses. -/
structure GuardSource (l : Launch) (x : State image) : Prop where
  kernel : KernelFacts l x.machine
  phys : Calls.AllocatorReplies.PhysicalFacts l x.machine

/-- A reached state of the comparison block. -/
def GuardPos (f : Build.Field) (l : Launch) (start : List Decision) (x : State image) (v : Regs)
    (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (guardThread f v k) t ∧ j ≤ 2 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem storedGuard {f v k t j} {y : State image} {tid} (path : StepsN image j (guardThread f v k) t)
    (active : AtThread tid y t) : y.machine.external={k with backing:=y.machine.external.backing} := by
  rw [←active.relation.store]
  exact stepsN_store path

theorem GuardPos.inside {f l start x v now y u} (_src : GuardSource l x)
    (h : GuardPos f l start x v now y) (run : Running y l.tid u) (away : Thread.pc image u ≠ some (guardTarget f v)) :
    ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (guardThread f v k) t ∧ j < 2 ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_,_,k,t,j,times,path,le,active,only⟩ := h
  have same := runningUnique run active.running
  subst same
  refine ⟨k,u,j,times,path,?_,active,only,rfl⟩
  rcases Nat.lt_or_ge j 2 with lt | ge
  · exact lt
  · obtain rfl : j = 2 := by omega
    obtain ⟨w,walk,_⟩ := guardProgram f v k
    have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
    simp only [Nat.sub_self] at rest
    cases rest
    exact (away (guardNextPc f v w k)).elim

theorem GuardPos.physical {f l x v k t j} {y : State image} (src : GuardSource l x)
    (times : TimersExpired x.machine.external k) (path : StepsN image j (guardThread f v k) t) (lt : j < 2)
    (active : AtThread l.tid y t) :
    t.fn = "build_tokenizer" ∧ Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧
    (∀ id, y.machine.external.socket? id=none) ∧ NoExternalZombie y.machine.external := by
  have kernel := kernelRetimed src.kernel src.phys times
  have phys := PhysicalFacts.timers src.phys times
  have mem := storedGuard path active
  obtain ⟨fn,_,_,files⟩ := guardInside path lt kernel.filesApart
  refine ⟨fn,safeBacking phys.safe mem (by rw [←active.relation.store]; exact files.2.2),fun id => ?_,?_⟩
  · rw [mem]; exact kernel.socketAbsent id
  · obtain ⟨_,_,staged,_,_⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

theorem GuardPos.notBack {f l start x v now y} (src : GuardSource l x)
    (h : GuardPos f l start x v now y) (s₀ : KernelState) (done_ : RowStop l .tokenizer s₀ y.machine) : False := by
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  obtain ⟨_,state,k,t,j,times,path,le,active,only⟩ := h
  rcases Nat.lt_or_ge j 2 with lt | ge
  · have fn := (guardInside path lt (kernelRetimed src.kernel src.phys times).filesApart).1
    exact builderNotAtBack active state.symm fn (state ▸ rip)
  · obtain rfl : j = 2 := by omega
    obtain ⟨w,walk,_⟩ := guardProgram f v k
    have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
    simp only [Nat.sub_self] at rest
    cases rest
    have fn : (guardNextThread f v w k).fn = "build_tokenizer" := by unfold guardNextThread; split <;> rfl
    exact builderNotAtBack active state.symm fn (state ▸ rip)

theorem guardNext {f v m t j} (path : StepsN image j (guardThread f v m) t) (lt : j < 2) :
    ∃ t', t.step image = .next t' := by
  obtain ⟨w,walk,_⟩ := guardProgram f v m
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path walk (by omega)) (by omega)

/-- The comparison-block span, handing over at the block chosen by the count. -/
noncomputable def guardSpan {f l entry x} (v : Regs) (src : GuardSource l x) (start : List Decision) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) (guardTarget f v) where
  holds := GuardPos f l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact (GuardPos.physical src times path lt active).2.1
  network h run away id event := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact engine_network_absent id event ((GuardPos.physical src times path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact (GuardPos.physical src times path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact builderSiteFacts active h.2.1.symm (GuardPos.physical src times path lt active).1
  boundary h done_ := (h.notBack src _ done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,only,rfl⟩ := h.inside src run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    have fn := (GuardPos.physical src times path lt active).1
    obtain ⟨t',step⟩ := guardNext path lt
    obtain ⟨after_,alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p++[.run i],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      k,t',j+1,times,path.trans (.succ step (.zero _)),by omega,after_,alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,only,rfl⟩ := h.inside src run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    have fn := (GuardPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p++[.schedule d],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      k,u,j,times,path,by omega,active,only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,only,rfl⟩ := h.inside src run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    have apart := (kernelRetimed src.kernel src.phys times).filesApart
    have fn := (GuardPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every fl a with no|⟨opened,st,dl,tm,found,kind,armed,go',_⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles=k.openFiles := by rw [storedGuard path active]
    have path' := expiredPath path (fun pre short => (guardInside pre (by omega) apart).2.1) fl st dl tm
    have runs : Running (expiredState y fl st dl tm) l.tid (u.withStore (expiredKernel u.cursor.store fl st dl tm)) := by
      rw [active.relation.store]; exact active.running.expired ..
    exact ⟨⟨p++[.trigger fl a],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      _,_,j,times.appendExpiry tm (same ▸ found) kind armed,path',by omega,
      ⟨active.agrees.expired fl st dl tm,runs⟩,onlyTask_expiredKernel only fl st dl tm⟩
  decode := by
    intro now y z i u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    refine ⟨by simp [Composition.callAt],?_⟩
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact builderDecoded active (GuardPos.physical src times path lt active).1

/-- From the RET's successor, the comparison block runs to the block chosen
by the count; the caller continues there with any reached position. -/
theorem guardWalk {f l entry start x v} (src : GuardSource l x)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (guardThread f v x.machine.external))
    (only : OnlyTask x.machine l.tid) {b : Nat}
    (next : ∀ {now y th}, GuardPos f l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some (guardTarget f v) →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (2 + armedCount x.machine.external)) := by
  have apart := src.kernel.filesApart
  obtain ⟨w,walk,_⟩ := guardProgram f v x.machine.external
  have held : GuardPos f l start x v start x :=
    ⟨⟨[],by simp,OutsidePrefix.start ex⟩,state,x.machine.external,_,0,.refl _,.zero _,by omega,⟨ag,run⟩,only⟩
  have walk' := Walk.ofSteps walk (fun pre short => (guardInside pre short apart).2.1)
  exact (guardSpan (entry := entry) v src start).indexedThen next _ ⟨_,_,held,ag,run,only,walk',guardNextPc f v w _⟩ (Nat.le_refl _)

/-- What the walk delivers at the chosen block: the retimed store and the
    entered thread with the comparison's registers. -/
theorem GuardPos.atTarget {f l start x v now y th} (src : GuardSource l x)
    (h : GuardPos f l start x v now y) (run : Running y l.tid th) (pc : Thread.pc image th = some (guardTarget f v)) :
    ∃ p k w, now = start ++ p ∧ OutsidePrefix l start p ∧ atPrefix l now = y.machine ∧
      TimersExpired x.machine.external k ∧ RegistersKeptBut [19] v w ∧ y.machine.external = k ∧
      th = guardNextThread f v w k ∧ AtThread l.tid y th ∧ OnlyTask y.machine l.tid := by
  obtain ⟨⟨p,rfl,outside⟩,state,k,t,j,times,path,le,active,only⟩ := h
  have same := runningUnique run active.running
  subst same
  rcases Nat.lt_or_ge j 2 with lt | ge
  · exact ((guardInside path lt (kernelRetimed src.kernel src.phys times).filesApart).2.2.1 pc).elim
  obtain rfl : j = 2 := by omega
  obtain ⟨w,walk,kept⟩ := guardProgram f v k
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  have store : y.machine.external = k := by
    rw [←active.relation.store]; unfold guardNextThread; split <;> rfl
  exact ⟨p,k,w,rfl,outside,state,times,kept,store,rfl,active,only⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
