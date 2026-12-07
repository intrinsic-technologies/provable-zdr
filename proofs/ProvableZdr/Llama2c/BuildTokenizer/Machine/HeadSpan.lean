import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadTransport
import ProvableZdr.Llama2c.BuildTokenizer.Machine.EntrySpan
import ProvableZdr.Llama2c.BuildTokenizer.BuildEdges

/-! From the completed header read (block 10 at 0x40442e) to the first loop
head (block 12 at 0x404440): `xor ebx,ebx; test r15d,r15d; jle` and the
alignment `nop`, as a timer-aware span. The position keeps the header state
`x`, the expiries since `x`, and the thread exactly `j` instructions into the
walk from the retimed source. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000

/-- Block 10 on a given store. -/
noncomputable abbrev headThread (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 10 Fn.build_tokenizer.b10 v m entryStack

/-- The alignment block on a given store. -/
noncomputable abbrev alignThread (u : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 11 Fn.build_tokenizer.b11 u m entryStack

/-- The loop head (block 12) on a given store. -/
noncomputable abbrev loopThread (w : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 12 Fn.build_tokenizer.b12 w m entryStack

/-- `Build.firstRecord`, split at the boundary of block 10. -/
theorem headProgram (v : Regs) (m : KernelData) (count : (word v 15).setWidth 32 = 32000) :
    ∃ u w, StepsN image 3 (headThread v m) (alignThread u m) ∧ StepsN image 1 (alignThread u m) (loopThread w m) ∧
      w[3]=⟨64,0⟩ ∧ RegistersKeptBut [3,19,20,21] v w := by
  change (Value.get 64 v[15]).setWidth 32=32000 at count
  have first : ∃ u, (headThread v m).blockStep image=.next (alignThread u m) ∧
      u[3]=⟨64,0⟩ ∧ RegistersKeptBut [3,19,20,21] v u := by
    rw [Thread.blockStep_enter Build.lookup,Fn.build_tokenizer.b10_eval]
    simp only [count,BitVec.and_self]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    rw [Thread.transfer_jump_local,Thread.enter_of_func Build.lookup]
    exact ⟨_,rfl,rfl,by program_kept_but⟩
  obtain ⟨u,init,bx,kept⟩ := first
  have pass : ∃ w, (alignThread u m).blockStep image=.next (loopThread w m) ∧ RegistersKeptBut [] u w := by
    rw [Thread.blockStep_enter Build.lookup,Fn.build_tokenizer.b11_eval,Thread.transfer_jump_local,
      Thread.enter_of_func Build.lookup]
    exact ⟨_,rfl,by program_kept_but⟩
  obtain ⟨w,pass,allKept⟩ := pass
  exact ⟨u,w,StepsN.of_blockStep (F:=Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup init,
    StepsN.of_blockStep (F:=Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup pass,
    (allKept.get 3 (by decide) (by decide)).trans bx,fun i hi => (allKept i (by simp)).trans (kept i hi)⟩

private theorem headLength :
    ((Fn.build_tokenizer.ir place_build_tokenizer).counts 10).length = 3 := by decide +kernel

/-- Block 10's two register operations keep the file pages. -/
theorem headBody : BodyKeeps (Fn.build_tokenizer.b10 place_build_tokenizer) := by
  simp only [Fn.build_tokenizer.b10,BodyKeeps,and_true]
  repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_,m)=some (val,k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl | (simp only [xorR32R32Effect_components,testR32R32Effect_components]; rfl))] at ev; cases ev; exact h)

/-- The program counter of a builder thread at a given block and index. -/
theorem builderPc {t : Thread KernelData} (fn : t.fn = "build_tokenizer") :
    Thread.pc image t = some (place_build_tokenizer.pc (Fn.build_tokenizer.fn).code
      ((Fn.build_tokenizer.fn).code.firsts.get t.label + t.index)) := by
  change (image.entry t.fn).map _ = _
  rw [fn]
  rfl

/-- What the walk's prefixes look like: the builder, expiry-local, away from the
    loop head, with the store of the source up to backing and its file pages. -/
theorem headInside {v m t j} (count : (word v 15).setWidth 32 = 32000) (apart : Basic.Space.FilesApart m)
    (path : StepsN image j (headThread v m) t) (lt : j < 4) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some 0x404440 ∧
      Files m t.cursor.store := by
  obtain ⟨u,w,first,_,_,_⟩ := headProgram v m count
  rcases Nat.lt_or_ge j 3 with short | three
  · have inner := localInsideBlock path Build.lookup
      (by change 0+j<((Fn.build_tokenizer.ir place_build_tokenizer).counts 10).length; rw [headLength]; omega)
      (Locality.b10 _ _)
    obtain ⟨fn,label,index,loc⟩ := inner
    have files := insideBlock path Build.lookup
      (by change 0+j<((Fn.build_tokenizer.ir place_build_tokenizer).counts 10).length; rw [headLength]; omega)
      headBody ⟨apart,rfl,fun _ _ _ _ => rfl⟩
    refine ⟨fn,loc,?_,files.2⟩
    rw [builderPc fn,label,index,show (headThread v m).label = 10 from rfl,show (headThread v m).index = 0 from rfl]
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl <;> decide +kernel
  · obtain rfl : j = 3 := by omega
    have rest := Musl.Fmt.Scan.stepsPrefix' path first (Nat.le_refl _)
    simp only [Nat.sub_self] at rest
    cases rest
    refine ⟨rfl,Locality.b11 _ _,?_,⟨apart,rfl,fun _ _ _ _ => rfl⟩⟩
    rw [builderPc rfl,show (alignThread u m).label = 11 from rfl,show (alignThread u m).index = 0 from rfl]
    decide +kernel

theorem loopPc (w : Regs) (m : KernelData) : Thread.pc image (loopThread w m) = some 0x404440 := by
  rw [builderPc rfl,show (loopThread w m).label = 12 from rfl,show (loopThread w m).index = 0 from rfl]
  decide +kernel

/-- Every thread of the walk, the loop head included, is the builder's. -/
theorem headFn {v m t j} (count : (word v 15).setWidth 32 = 32000) (apart : Basic.Space.FilesApart m)
    (path : StepsN image j (headThread v m) t) (le : j ≤ 4) : t.fn = "build_tokenizer" := by
  rcases Nat.lt_or_ge j 4 with lt | ge
  · exact (headInside count apart path lt).1
  · obtain rfl : j = 4 := by omega
    obtain ⟨u,w,first,second,_,_⟩ := headProgram v m count
    have rest := Musl.Fmt.Scan.stepsPrefix' path (first.trans second) (Nat.le_refl _)
    simp only [Nat.sub_self] at rest
    cases rest
    rfl

/-- After all four instructions the thread is the loop head. -/
theorem headEnd {v m t} (count : (word v 15).setWidth 32 = 32000) (path : StepsN image 4 (headThread v m) t) :
    ∃ w, t = loopThread w m ∧ w[3]=⟨64,0⟩ ∧ RegistersKeptBut [3,19,20,21] v w := by
  obtain ⟨u,w,first,second,bx,kept⟩ := headProgram v m count
  have rest := Musl.Fmt.Scan.stepsPrefix' path (first.trans second) (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  exact ⟨w,rfl,bx,kept⟩

/-- Before the loop head, the thread has a next instruction on the walk. -/
theorem headNext {v m t j} (count : (word v 15).setWidth 32 = 32000) (path : StepsN image j (headThread v m) t)
    (lt : j < 4) : ∃ t', t.step image = .next t' := by
  obtain ⟨u,w,first,second,_,_⟩ := headProgram v m count
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path (first.trans second) (by omega)) (by omega)

/-- A reached state of the head walk from the header state `x`, whose thread is
    block 10 with registers `v`. -/
def HeadPos (l : Launch) (start : List Decision) (x : State image) (v : Regs) (now : List Decision)
    (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (headThread v k) t ∧ j ≤ 4 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

/-- The facts of the header state that the walk uses. -/
structure HeadSource (l : Launch) (entry : List Decision) (H₀ : HeapState) (x : State image) (v : Regs) : Prop where
  frame : ∃ ds J, TokFrame l entry H₀ ds J x.machine 72
  safe : Llama2c.Safe l.initial x.machine l.tid l.ports
  count : (word v 15).setWidth 32 = 32000

/-- The retimed header state keeps its kernel facts and safety. -/
theorem HeadSource.retimed {l entry H₀ x v k} (src : HeadSource l entry H₀ x v)
    (times : TimersExpired x.machine.external k) :
    KernelFacts l {x.machine with external := k} ∧ Llama2c.Safe l.initial {x.machine with external := k} l.tid l.ports := by
  obtain ⟨ds,J,frame⟩ := src.frame
  have moved := frame.timers src.safe times
  exact ⟨moved.1.kernel,moved.2⟩

private theorem storedAt {v k t j} {y : State image} {tid} (path : StepsN image j (headThread v k) t)
    (active : AtThread tid y t) : y.machine.external={k with backing:=y.machine.external.backing} := by
  rw [←active.relation.store]
  exact stepsN_store path

/-- A thread away from the loop head is strictly inside the walk. -/
theorem HeadPos.inside {l entry H₀ start x v now y u} (src : HeadSource l entry H₀ x v)
    (h : HeadPos l start x v now y) (run : Running y l.tid u) (away : Thread.pc image u ≠ some 0x404440) :
    ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (headThread v k) t ∧ j < 4 ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_,_,k,t,j,times,path,le,active,only⟩ := h
  have same := runningUnique run active.running
  subst same
  refine ⟨k,u,j,times,path,?_,active,only,rfl⟩
  rcases Nat.lt_or_ge j 4 with lt | ge
  · exact lt
  · obtain rfl : j = 4 := by omega
    obtain ⟨w,rfl,_,_⟩ := headEnd src.count path
    exact (away (loopPc w k)).elim

/-- The physical facts strictly inside the walk, read off the retimed header state. -/
theorem HeadPos.physical {l entry H₀ x v k t j} {y : State image} (src : HeadSource l entry H₀ x v)
    (times : TimersExpired x.machine.external k) (path : StepsN image j (headThread v k) t) (lt : j < 4)
    (active : AtThread l.tid y t) :
    t.fn = "build_tokenizer" ∧ Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧
    (∀ id, y.machine.external.socket? id=none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨kernel,safe⟩ := src.retimed times
  have mem := storedAt path active
  obtain ⟨fn,_,_,files⟩ := headInside src.count kernel.filesApart path lt
  refine ⟨fn,safeBacking safe mem (by rw [←active.relation.store]; exact files.2.2),fun id => ?_,?_⟩
  · rw [mem]; exact kernel.socketAbsent id
  · obtain ⟨_,_,staged,_,_⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

/-- The walk never reaches main's return. -/
theorem HeadPos.notBack {l entry H₀ start x v now y} (src : HeadSource l entry H₀ x v) (h : HeadPos l start x v now y)
    (s₀ : KernelState) (done_ : RowStop l .tokenizer s₀ y.machine) : False := by
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  obtain ⟨_,state,k,t,j,times,path,le,active,only⟩ := h
  have fn := headFn src.count (src.retimed times).1.filesApart path le
  exact builderNotAtBack active state.symm fn (state ▸ rip)

/-- The head span, handing over at the first loop head. -/
noncomputable def headSpan {l entry H₀ x v} (src : HeadSource l entry H₀ x v) (start : List Decision) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) 0x404440 where
  holds := HeadPos l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact (HeadPos.physical src times path lt active).2.1
  network h run away id event := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact engine_network_absent id event ((HeadPos.physical src times path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact (HeadPos.physical src times path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact builderSiteFacts active h.2.1.symm (HeadPos.physical src times path lt active).1
  boundary h done_ := (h.notBack src _ done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,only,rfl⟩ := h.inside src run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    have fn := (HeadPos.physical src times path lt active).1
    obtain ⟨t',step⟩ := headNext src.count path lt
    obtain ⟨after_,alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p++[.run i],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      k,t',j+1,times,path.trans (.succ step (.zero _)),by omega,after_,alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,only,rfl⟩ := h.inside src run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    have fn := (HeadPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p++[.schedule d],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      k,u,j,times,path,by omega,active,only⟩
  keepTrigger := by
    intro now y z f a u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,only,rfl⟩ := h.inside src run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    have apart := (src.retimed times).1.filesApart
    have fn := (HeadPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every f a with no|⟨opened,st,dl,tm,found,kind,armed,go',_⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles=k.openFiles := by rw [storedAt path active]
    have path' := expiredPath path (fun pre short => (headInside src.count apart pre (by omega)).2.1) f st dl tm
    have runs : Running (expiredState y f st dl tm) l.tid (u.withStore (expiredKernel u.cursor.store f st dl tm)) := by
      rw [active.relation.store]; exact active.running.expired ..
    exact ⟨⟨p++[.trigger f a],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      _,_,j,times.appendExpiry tm (same ▸ found) kind armed,path',by omega,
      ⟨active.agrees.expired f st dl tm,runs⟩,onlyTask_expiredKernel only f st dl tm⟩
  decode := by
    intro now y z i u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    refine ⟨by simp [Composition.callAt],?_⟩
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact builderDecoded active (HeadPos.physical src times path lt active).1

/-- From the header state, the walk runs to the first loop head; the caller
continues there with any reached position. -/
theorem headWalk {l entry H₀ start x v} (src : HeadSource l entry H₀ x v)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (headThread v x.machine.external))
    (only : OnlyTask x.machine l.tid) {b : Nat}
    (next : ∀ {now y th}, HeadPos l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some 0x404440 →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (4 + armedCount x.machine.external)) := by
  have apart := (src.retimed (.refl _)).1.filesApart
  obtain ⟨u,w,first,second,_,_⟩ := headProgram v x.machine.external src.count
  have held : HeadPos l start x v start x :=
    ⟨⟨[],by simp,OutsidePrefix.start ex⟩,state,x.machine.external,_,0,.refl _,.zero _,by decide,⟨ag,run⟩,only⟩
  have walk := Walk.ofSteps (first.trans second) (fun pre short => (headInside src.count apart pre short).2.1)
  exact (headSpan src start).indexedThen next _ ⟨_,_,held,ag,run,only,walk,loopPc w _⟩ (Nat.le_refl _)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
