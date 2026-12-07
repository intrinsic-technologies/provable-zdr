import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadSpan
import ProvableZdr.Llama2c.BuildTokenizer.BuildNullRead

/-! The builder block that calls `fread` for a record field (the header at
block 8, the score at the loop head, the length scratch and the piece), from
its first instruction to the public `fread` entry, as a timer-aware span.
Expiries are moved before the block, onto the retimed store `k`; the call
pushes its return word into `k`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000

/-- The calling block on a given store. -/
noncomputable abbrev readThread (f : Build.Field) (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block f.label f.body v m entryStack

/-- The public fread entered by the calling block. -/
noncomputable abbrev freadTarget (f : Build.Field) (w : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"fread",0,0,⟨w,Img.Fn.fread.b0 Img.place_fread,m⟩,Build.frames (f.label+1) f.pc entryStack⟩

/-- The number of instructions of the calling block, its CALL included. -/
noncomputable def callLength : Build.Field → Nat
  | .header => ((Fn.build_tokenizer.ir place_build_tokenizer).counts 8).length
  | .score => ((Fn.build_tokenizer.ir place_build_tokenizer).counts 12).length
  | .length => ((Fn.build_tokenizer.ir place_build_tokenizer).counts 14).length
  | .piece => ((Fn.build_tokenizer.ir place_build_tokenizer).counts 17).length

theorem callLength_eq (f : Build.Field) :
    callLength f = ((Fn.build_tokenizer.ir place_build_tokenizer).counts f.label).length := by
  cases f <;> rfl

theorem callLength_pos (f : Build.Field) : 0 < callLength f := by
  cases f <;> decide +kernel

theorem fieldLocal (f : Build.Field) : ExpiryLocal code (f.body place_build_tokenizer) := by
  cases f
  · exact Locality.b8 _ _
  · exact Locality.b12 _ _
  · exact Locality.b14 _ _
  · exact Locality.b17 _ _

/-- The calling block reaches the public fread with the field's arguments. -/
theorem readProgram (f : Build.Field) (v : Regs) (m : KernelData) (room : f.room v m)
    (push : Writable image.code m (Build.slot v) 8) :
    ∃ w, Build.ReadArgs f v w m ∧
      Thread.enterFn image "fread" w (Build.pushed v (f.store v m) f.pc) (Build.frames (f.label+1) f.pc entryStack) =
        some (freadTarget f w (Build.pushed v (f.store v m) f.pc)) ∧
      StepsN image (callLength f) (readThread f v m) (freadTarget f w (Build.pushed v (f.store v m) f.pc)) := by
  obtain ⟨w,call,args⟩ := Build.readCall f v m entryStack room push
  have fn : image.func "fread"=some (Img.Fn.fread.ir Img.place_fread) := rfl
  have entered : Thread.enterFn image "fread" w (Build.pushed v (f.store v m) f.pc) (Build.frames (f.label+1) f.pc entryStack)=
      some (freadTarget f w (Build.pushed v (f.store v m) f.pc)) := by
    rw [Thread.enterFn_of_func fn,Thread.enter_of_func fn]; rfl
  rw [entered] at call
  have path := StepsN.of_blockStep (F:=Img.Fn.build_tokenizer.ir Img.place_build_tokenizer) Build.lookup call
  have len : max 1 (((Img.Fn.build_tokenizer.ir Img.place_build_tokenizer).counts (readThread f v m).label).length -
      (readThread f v m).index) = callLength f := by
    have pos := callLength_pos f
    rw [callLength_eq] at pos ⊢
    change max 1 (((Img.Fn.build_tokenizer.ir Img.place_build_tokenizer).counts f.label).length - 0) = _; omega
  exact ⟨w,args,entered,len ▸ path⟩

theorem freadPc (f : Build.Field) (w : Regs) (m : KernelData) :
    Thread.pc image (freadTarget f w m) = some (Img.place_fread.pc (Img.Fn.fread.fn).code
      ((Img.Fn.fread.fn).code.firsts.get 0 + 0)) := rfl

/-- The calling blocks keep the file pages: register operations, the score
    table load, the piece pointer's store and the CALL's push. -/
theorem fieldBodies : BodyKeeps (Fn.build_tokenizer.b8 place_build_tokenizer) ∧
    BodyKeeps (Fn.build_tokenizer.b12 place_build_tokenizer) ∧
    BodyKeeps (Fn.build_tokenizer.b14 place_build_tokenizer) ∧
    BodyKeeps (Fn.build_tokenizer.b17 place_build_tokenizer) := by
  simp only [Fn.build_tokenizer.b8,Fn.build_tokenizer.b12,Fn.build_tokenizer.b14,Fn.build_tokenizer.b17,BodyKeeps,and_true]
  repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_,m)=some (val,k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl | (simp only [movR64R64Effect_components,movR32Imm32Effect_components,leaR64Effect_components,movR32R32Effect_components,addR64R64Effect_components,shlR64Effect_components,xorR32R32Effect_components,testR32R32Effect_components,movsxdR64R32Effect_components]; rfl))] at ev; cases ev; exact h)
    | (rw [exec_load_kernel (by intro t; first | rfl | (simp only [movR32M32LowEffect_components,movR64M64Effect_components]; rfl))] at ev; split at ev <;> cases ev; exact h)
    | (rw [exec_push_kernel] at ev; split at ev <;> cases ev; exact h.store (by assumption))
    | skip
  all_goals
    erw [exec_store_kernel (by intro t; simp only [movM64R64Effect_components,movM32R32LowEffect,storeEffect_components]; rfl)] at ev
    simp only [movM64R64Effect,movM32R32LowEffect,applyWrites_storeEffect_external_on,Op.state_external_kernel] at ev
    split at ev <;> cases ev
    apply h.store
    assumption

theorem fieldBody (f : Build.Field) : BodyKeeps (f.body place_build_tokenizer) := by
  cases f
  · exact fieldBodies.1
  · exact fieldBodies.2.1
  · exact fieldBodies.2.2.1
  · exact fieldBodies.2.2.2

/-- The public fread's entry address. -/
noncomputable abbrev freadEntry : BitVec 64 :=
  Img.place_fread.pc (Img.Fn.fread.fn).code ((Img.Fn.fread.fn).code.firsts.get 0 + 0)

noncomputable def avoidsAddr (a : BitVec 64) : Bool :=
  (0::Linux.Decode.tableVals (Fn.build_tokenizer.fn).code.offsets).all fun off =>
    place_build_tokenizer.base + BitVec.ofNat 64 off != a

/-- A builder thread is never at a given address that no builder offset reaches. -/
theorem builderPcNe {t : Thread KernelData} (fn : t.fn = "build_tokenizer") {a : BitVec 64}
    (ok : avoidsAddr a = true) : Thread.pc image t ≠ some a := by
  rw [builderPc fn]
  intro same
  have member := List.all_eq_true.mp ok _
    (List.mem_cons.mpr (Linux.Decode.get_mem_vals (Fn.build_tokenizer.fn).code.offsets
      ((Fn.build_tokenizer.fn).code.firsts.get t.label + t.index)))
  change (place_build_tokenizer.base + BitVec.ofNat 64 _ != a) = true at member
  have eq : place_build_tokenizer.pc (Fn.build_tokenizer.fn).code
      ((Fn.build_tokenizer.fn).code.firsts.get t.label + t.index) = a := Option.some.inj same
  unfold Placement.pc at eq
  rw [eq] at member
  simp at member

private theorem freadAvoided : avoidsAddr freadEntry = true := by decide +kernel

/-- Strictly inside the calling block the thread is the builder's, expiry-local,
    away from the fread entry, with the source store's file pages. -/
theorem readInside {f v m t j} (path : StepsN image j (readThread f v m) t) (lt : j < callLength f)
    (apart : Basic.Space.FilesApart m) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some freadEntry ∧
      Files m t.cursor.store := by
  have inside : (readThread f v m).index + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts (readThread f v m).label).length := by
    change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts f.label).length
    rw [←callLength_eq]; omega
  obtain ⟨fn,_,_,loc⟩ := localInsideBlock path Build.lookup inside (fieldLocal f)
  have files := insideBlock path Build.lookup inside (fieldBody f) ⟨apart,rfl,fun _ _ _ _ => rfl⟩
  exact ⟨fn,loc,builderPcNe fn freadAvoided,files.2⟩

/-- After the whole block the thread is the fread entry on the pushed store. -/
theorem readEnd {f v m t} (room : f.room v m) (push : Writable image.code m (Build.slot v) 8)
    (path : StepsN image (callLength f) (readThread f v m) t) :
    ∃ w, Build.ReadArgs f v w m ∧ t = freadTarget f w (Build.pushed v (f.store v m) f.pc) ∧
      Thread.enterFn image "fread" w (Build.pushed v (f.store v m) f.pc) (Build.frames (f.label+1) f.pc entryStack) =
        some t := by
  obtain ⟨w,args,entered,walk⟩ := readProgram f v m room push
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  exact ⟨w,args,rfl,entered⟩

theorem readNext {f v m t j} (room : f.room v m) (push : Writable image.code m (Build.slot v) 8)
    (path : StepsN image j (readThread f v m) t) (lt : j < callLength f) : ∃ t', t.step image = .next t' := by
  obtain ⟨w,_,_,walk⟩ := readProgram f v m room push
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path walk (by omega)) (by omega)

/-- Readability and writability are memory facts, which expiries keep. -/
theorem readableTimers {a b : KernelData} {p n} (h : Readable a p n) (times : TimersExpired a b) : Readable b p n := by
  have rest := timers_rest times
  rw [←rest] at h
  exact h

theorem writableTimers {a b : KernelData} {p n} (h : Writable image.code a p n) (times : TimersExpired a b) :
    Writable image.code b p n := by
  have rest := timers_rest times
  rw [←rest] at h
  exact h

theorem roomTimers {f : Build.Field} {v : Regs} {a b : KernelData} (h : f.room v a) (times : TimersExpired a b) : f.room v b := by
  cases f
  · exact trivial
  · exact readableTimers h times
  · exact trivial
  · exact writableTimers h times

/-- The facts of the calling state that the walk uses. -/
structure ReadSource (l : Launch) (entry : List Decision) (H₀ : HeapState) (f : Build.Field)
    (x : State image) (v : Regs) : Prop where
  frame : ∃ ds J, TokFrame l entry H₀ ds J x.machine 72
  safe : Llama2c.Safe l.initial x.machine l.tid l.ports
  room : f.room v x.machine.external
  push : Writable image.code x.machine.external (Build.slot v) 8

theorem ReadSource.retimed {l entry H₀ f x v k} (src : ReadSource l entry H₀ f x v)
    (times : TimersExpired x.machine.external k) :
    KernelFacts l {x.machine with external := k} ∧ Llama2c.Safe l.initial {x.machine with external := k} l.tid l.ports ∧
      f.room v k ∧ Writable image.code k (Build.slot v) 8 := by
  obtain ⟨ds,J,frame⟩ := src.frame
  have moved := frame.timers src.safe times
  exact ⟨moved.1.kernel,moved.2,roomTimers src.room times,writableTimers src.push times⟩

/-- A reached state of the calling block from the state `x`, whose thread is
    the block with registers `v`. -/
def ReadPos (f : Build.Field) (l : Launch) (start : List Decision) (x : State image) (v : Regs)
    (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (readThread f v k) t ∧ j ≤ callLength f ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem storedRead {f v k t j} {y : State image} {tid} (path : StepsN image j (readThread f v k) t)
    (active : AtThread tid y t) : y.machine.external={k with backing:=y.machine.external.backing} := by
  rw [←active.relation.store]
  exact stepsN_store path

theorem ReadPos.inside {f l entry H₀ start x v now y u} (src : ReadSource l entry H₀ f x v)
    (h : ReadPos f l start x v now y) (run : Running y l.tid u) (away : Thread.pc image u ≠ some freadEntry) :
    ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (readThread f v k) t ∧ j < callLength f ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_,_,k,t,j,times,path,le,active,only⟩ := h
  have same := runningUnique run active.running
  subst same
  refine ⟨k,u,j,times,path,?_,active,only,rfl⟩
  rcases Nat.lt_or_ge j (callLength f) with lt | ge
  · exact lt
  · obtain rfl : j = callLength f := by omega
    obtain ⟨_,_,_,push⟩ := src.retimed times
    obtain ⟨w,_,rfl,_⟩ := readEnd (src.retimed times).2.2.1 push path
    exact (away rfl).elim

theorem ReadPos.physical {f l entry H₀ x v k t j} {y : State image} (src : ReadSource l entry H₀ f x v)
    (times : TimersExpired x.machine.external k) (path : StepsN image j (readThread f v k) t) (lt : j < callLength f)
    (active : AtThread l.tid y t) :
    t.fn = "build_tokenizer" ∧ Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧
    (∀ id, y.machine.external.socket? id=none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨kernel,safe,_,_⟩ := src.retimed times
  have mem := storedRead path active
  obtain ⟨fn,_,_,files⟩ := readInside path lt kernel.filesApart
  refine ⟨fn,safeBacking safe mem (by rw [←active.relation.store]; exact files.2.2),fun id => ?_,?_⟩
  · rw [mem]; exact kernel.socketAbsent id
  · obtain ⟨_,_,staged,_,_⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

theorem ReadPos.notBack {f l entry H₀ start x v now y} (src : ReadSource l entry H₀ f x v)
    (h : ReadPos f l start x v now y) (s₀ : KernelState) (done_ : RowStop l .tokenizer s₀ y.machine) : False := by
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  obtain ⟨_,state,k,t,j,times,path,le,active,only⟩ := h
  rcases Nat.lt_or_ge j (callLength f) with lt | ge
  · have fn := (readInside path lt (src.retimed times).1.filesApart).1
    exact builderNotAtBack active state.symm fn (state ▸ rip)
  · obtain rfl : j = callLength f := by omega
    obtain ⟨_,_,room,push⟩ := src.retimed times
    obtain ⟨w,_,rfl,_⟩ := readEnd room push path
    have at_ := ripOfPc active.agrees active.running
      (show Thread.pc image (freadTarget f w (Build.pushed v (f.store v k) f.pc)) = some freadEntry from rfl)
    rw [at_] at rip
    exact absurd rip (by decide +kernel)

/-- The calling-block span, handing over at the public fread entry. -/
noncomputable def readSpan {f l entry H₀ x v} (src : ReadSource l entry H₀ f x v) (start : List Decision) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) freadEntry where
  holds := ReadPos f l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact (ReadPos.physical src times path lt active).2.1
  network h run away id event := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact engine_network_absent id event ((ReadPos.physical src times path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact (ReadPos.physical src times path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨k,t,j,times,path,lt,active,_,rfl⟩ := h.inside src run away
    exact builderSiteFacts active h.2.1.symm (ReadPos.physical src times path lt active).1
  boundary h done_ := (h.notBack src _ done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,only,rfl⟩ := h.inside src run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    obtain ⟨_,_,room,push⟩ := src.retimed times
    have fn := (ReadPos.physical src times path lt active).1
    obtain ⟨t',step⟩ := readNext room push path lt
    obtain ⟨after_,alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p++[.run i],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      k,t',j+1,times,path.trans (.succ step (.zero _)),by omega,after_,alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,only,rfl⟩ := h.inside src run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    have fn := (ReadPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p++[.schedule d],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      k,u,j,times,path,by omega,active,only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨k,t,j,times,path,lt,active,only,rfl⟩ := h.inside src run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    have apart := (src.retimed times).1.filesApart
    have fn := (ReadPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every fl a with no|⟨opened,st,dl,tm,found,kind,armed,go',_⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles=k.openFiles := by rw [storedRead path active]
    have path' := expiredPath path (fun pre short => (readInside pre (by omega) apart).2.1) fl st dl tm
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
    exact builderDecoded active (ReadPos.physical src times path lt active).1

/-- From the calling state, the block runs to the public fread entry; the
caller continues there with any reached position. -/
theorem readWalk {f l entry H₀ start x v} (src : ReadSource l entry H₀ f x v)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (readThread f v x.machine.external))
    (only : OnlyTask x.machine l.tid) {b : Nat}
    (next : ∀ {now y th}, ReadPos f l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some freadEntry →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (callLength f + armedCount x.machine.external)) := by
  have apart := (src.retimed (.refl _)).1.filesApart
  obtain ⟨w,_,_,walk⟩ := readProgram f v x.machine.external src.room src.push
  have held : ReadPos f l start x v start x :=
    ⟨⟨[],by simp,OutsidePrefix.start ex⟩,state,x.machine.external,_,0,.refl _,.zero _,by omega,⟨ag,run⟩,only⟩
  have walk' := Walk.ofSteps walk (fun pre short => (readInside pre short apart).2.1)
  exact (readSpan src start).indexedThen next _ ⟨_,_,held,ag,run,only,walk',rfl⟩ (Nat.le_refl _)

/-- What the walk delivers at the fread entry: the retimed store `k`, the
    field's arguments, and the entered thread on the pushed store. -/
theorem ReadPos.atEntry {f l entry H₀ start x v now y th} (src : ReadSource l entry H₀ f x v)
    (h : ReadPos f l start x v now y) (run : Running y l.tid th) (pc : Thread.pc image th = some freadEntry) :
    ∃ p k w, now = start ++ p ∧ OutsidePrefix l start p ∧ atPrefix l now = y.machine ∧
      TimersExpired x.machine.external k ∧ Build.ReadArgs f v w k ∧
      y.machine.external = Build.pushed v (f.store v k) f.pc ∧
      th = freadTarget f w (Build.pushed v (f.store v k) f.pc) ∧
      Thread.enterFn image "fread" w (Build.pushed v (f.store v k) f.pc) (Build.frames (f.label+1) f.pc entryStack) =
        some th ∧ AtThread l.tid y th ∧ OnlyTask y.machine l.tid := by
  obtain ⟨⟨p,rfl,outside⟩,state,k,t,j,times,path,le,active,only⟩ := h
  have same := runningUnique run active.running
  subst same
  rcases Nat.lt_or_ge j (callLength f) with lt | ge
  · exact ((readInside path lt (src.retimed times).1.filesApart).2.2.1 pc).elim
  obtain rfl : j = callLength f := by omega
  obtain ⟨_,_,room,push⟩ := src.retimed times
  obtain ⟨w,args,rfl,entered⟩ := readEnd room push path
  exact ⟨p,k,w,rfl,outside,state,times,args,active.relation.store.symm,rfl,entered,active,only⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
