import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Heap

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

namespace AllocatorLowPages

open LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Memory ScratchDepth.Interior

/-- A successful shrink starts above the ELF header. Carry the break floor
    even across replies that split or replace address-space regions. -/
structure Pages (sp : AddressSpace) : Prop extends LaunchState.LowPages sp where
  start : 0x419000 ≤ sp.programBreak.start

private theorem Pages.transfer {sp dst : AddressSpace} (h : Pages sp)
    (br : dst.programBreak = sp.programBreak)
    (header : dst.mappingAt? 0x400000 ≠ none)
    (origin : ∀ x mp, dst.mappingAt? x = some mp → mp.growsDown = true →
      ∃ old, sp.mappingAt? x = some old ∧ old.growsDown = true) : Pages dst := by
  refine ⟨⟨header, ?_⟩, br ▸ h.start⟩
  intro pg bound mp hit
  cases down : mp.growsDown with
  | false => rfl
  | true =>
    obtain ⟨old, mapped, grew⟩ := origin (pg * 4096) mp
      (by simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using hit) down
    have pre := h.nonStack pg bound old (by
      simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using mapped)
    simp_all

section Changes

variable {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (h : Pages (Memory.space k))
include cur found ok h

private theorem splitPages (a n : Nat) :
    Pages (Memory.space (k.modifySpace task.space (·.splitRange a n))) := by
  have eqn : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have maps := (Basic.Space.splitRange cur found a n ok.2).mappings
  apply h.transfer
  · rw [(Basic.Space.space_modify cur found _).1, eqn, AM.splitRange_programBreak]
  · rw [maps _ trivial]; exact h.header
  · intro x mp mapped down
    exact ⟨mp, (maps x trivial).symm.trans mapped, down⟩

private theorem unmapPages (a n : Nat) (outside : Basic.Space.Outside a n 0x400000) :
    Pages (Memory.space (k.unmapPages task.space a n)) := by
  have eqn : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have maps := (Basic.Space.unmap cur found ok a n).mappings
  have dst := (Basic.Space.space_modify cur found (·.unmapPages a n)).1
  apply h.transfer
  · rw [show Memory.space (k.unmapPages task.space a n) = _ from dst, eqn, AM.unmapPages_programBreak]
  · rw [maps _ outside]; exact h.header
  · intro x mp mapped down
    by_cases away : Basic.Space.Outside a n x
    · exact ⟨mp, (maps x away).symm.trans mapped, down⟩
    · change (Memory.space (k.modifySpace task.space (·.unmapPages a n))).mappingAt? x = _ at mapped
      rw [dst, LinuxUserProofs.Memory.Regions.mappingAt?_eq_mappings,
        LinuxUserProofs.Memory.Regions.unmapPages_mapping _ _ _ _ ok.1 ok.2,
        ite_eq_right (by unfold Basic.Space.Outside at away; omega)] at mapped
      contradiction

private theorem freshPages (a n : Nat) (perms : AddressSpace.Permissions) :
    Pages (Memory.space (k.mapFreshPages task.space a n perms)) := by
  have eqn : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have maps := (Basic.Space.fresh cur found ok a n perms).mappings
  apply h.transfer
  · rw [Basic.Space.fresh_space_eq cur found, eqn, AM.mapPages_programBreak]
  · by_cases away : Basic.Space.Outside a n 0x400000
    · rw [maps _ away]; exact h.header
    · rw [Basic.Space.fresh_mappingAt cur found ok a n perms away]; simp
  · intro x mp mapped down
    by_cases away : Basic.Space.Outside a n x
    · exact ⟨mp, (maps x away).symm.trans mapped, down⟩
    · rw [Basic.Space.fresh_mappingAt cur found ok a n perms away] at mapped
      cases mapped
      contradiction
end Changes

private theorem mmapPages {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask?=some task) (sel : k.currentSpace?=some sp) (clean : NoKvm k)
    (args : Mallocng.HeapMmapArgs raw) (ok : Basic.Space.RegionsOk sp) (h : Pages (Memory.space k))
    (away : (Mmap.Arguments.decode raw).replaces = true →
      Basic.Space.Outside (raw.arg1.toNat / BackingStore.pageSize) (Range.pageCount raw.arg2) 0x400000)
    (ran : Syscalls.execute k Mmap.number raw answers cpu=.ok ⟨.returns val,dest,[]⟩) :
    Pages (Memory.space dest) := by
  have found : k.space? task.space=some sp := by simpa only [KernelData.currentSpace?,cur,Option.bind_some] using sel
  let a := Mmap.Arguments.decode raw
  rcases Basic.Space.mmapAnon_every k task sp raw answers cpu cur sel clean args.2.1 with ⟨_,bad⟩|⟨ch,done_⟩
  · rw [ran] at bad; contradiction
  rw [ran] at done_
  cases done_
  obtain ⟨_,_,sharing,down⟩ := Basic.Space.anon_flags args.2.1
  unfold Mmap.effect
  split
  · exact h
  cases ch with
  | failed err allowed =>
    simp only [Mmap.Choice.resolve,Effect.returning]
    split
    · exact splitPages cur found ok h _ _
    · exact h
  | failedAfterUnmap err fixed bad =>
    simp only [Mmap.Choice.resolve]
    split
    · exact h
    · exact unmapPages cur found ok h _ _ (away fixed)
  | allocated addr =>
    simp only [Mmap.Choice.resolve]
    split
    · exact h
    · simp only [Mmap.install,sharing,down,Bool.false_eq_true,ite_false,Effect.returning]
      exact freshPages cur found ok h _ _ _

private theorem munmapPages {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask? = some task) (sel : k.currentSpace? = some sp) (clean : NoKvm k)
    (ok : Basic.Space.RegionsOk sp) (h : Pages (Memory.space k))
    (away : Basic.Space.Outside (raw.arg1.toNat / BackingStore.pageSize) (Range.pageCount raw.arg2) 0x400000)
    (ran : Syscalls.execute k Munmap.number raw answers cpu = .ok ⟨.returns val,dest,[]⟩) :
    Pages (Memory.space dest) := by
  have found : k.space? task.space = some sp := by simpa only [KernelData.currentSpace?,cur,Option.bind_some] using sel
  rcases Musl.Mman.Unmap.execute_every k task sp raw cpu cur sel clean answers with ⟨_,bad⟩|⟨ch,good⟩
  · rw [ran] at bad; contradiction
  rw [ran] at good; cases good
  let a := Munmap.Arguments.decode raw
  change Pages (Memory.space (Musl.Mman.Unmap.eff k task a ch).kernel)
  cases ch with
  | released =>
    by_cases valid : Munmap.valid a=true
    · simp only [Musl.Mman.Unmap.eff,Munmap.effect,valid,ite_true,Effect.returning]
      exact unmapPages cur found ok h _ _ away
    · simpa only [Musl.Mman.Unmap.eff,Munmap.effect,ite_eq_right valid,Effect.returning] using h
  | failed err bad =>
    by_cases valid : Munmap.valid a=true
    · simp only [Musl.Mman.Unmap.eff,Munmap.effect,valid,ite_true,Effect.returning]
      exact splitPages cur found ok h _ _
    · simpa only [Musl.Mman.Unmap.eff,Munmap.effect,ite_eq_right valid,Effect.returning] using h

private theorem mprotectPages {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask? = some task) (sel : k.currentSpace? = some sp) (clean : NoKvm k)
    (ok : Basic.Space.RegionsOk sp) (page : Mallocng.HeapProtectPage k raw)
    (hlow : Pages (Memory.space k))
    (ran : Syscalls.execute k Mprotect.number raw answers cpu = .ok ⟨.returns val, dest, []⟩) :
    Pages (Memory.space dest) := by
  let a := Mprotect.Arguments.decode raw
  have nx : a.permissions.execute = false := by
    change (raw.arg3 &&& PROT_EXEC != 0) = false; rw [page.protection]; decide
  have found : k.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, cur, Option.bind_some] using sel
  have hmem0 : Memory.space k = sp := by simp [Memory.space, sel]
  by_cases supported : Mprotect.supported sp a = true
  · rcases Basic.Space.mprotect_every k task sp raw answers cpu cur sel clean nx supported with
      ⟨_, bad⟩ | ⟨choice, eff, eqn, done_⟩
    · rw [ran] at bad; contradiction
    subst eff; rw [ran] at done_; cases done_
    cases valid : Mprotect.validate a with
    | some errno =>
      dsimp only [a] at valid
      simpa only [Mprotect.effect, valid, Effect.returning] using hlow
    | none =>
      have one : Range.pageCount a.length = 1 := by rw [show a.length = 4096 from page.length]; rfl
      have pos : (a.length == 0) = false := by rw [show a.length = 4096 from page.length]; rfl
      obtain ⟨next, _, dst, _, _, br, _, rel, _, _⟩ :=
        Basic.Space.mprotect_space cur found ok (eff := Mprotect.effect k task.space sp a choice)
          (choice := choice) rfl valid pos one
      have hmapEq (pg : Nat) :
          (Memory.space (Mprotect.effect k task.space sp a choice).kernel).mapping? pg = sp.mapping? pg ∨
          (Memory.space (Mprotect.effect k task.space sp a choice).kernel).mapping? pg =
            (sp.mapping? pg).map fun mp => { mp with permissions := a.permissions } := by
        have hrel := rel (pg * BackingStore.pageSize)
        rw [dst]
        have hdiv : pg * BackingStore.pageSize / BackingStore.pageSize = pg :=
          Nat.mul_div_cancel _ (by decide)
        simpa only [AddressSpace.mappingAt?, hdiv] using hrel
      refine ⟨⟨?_, ?_⟩, ?_⟩
      rotate_left 2
      · rw [dst, br, ← hmem0]; exact hlow.start
      · rcases hmapEq 0x400 with hsame | hmod
        · rw [hsame]; exact hmem0 ▸ hlow.header
        · rw [hmod]
          intro hnone
          exact (hmem0 ▸ hlow.header) (Option.map_eq_none_iff.mp hnone)
      · intro pg hpg mp hmp
        rcases hmapEq pg with hsame | hmod
        · rw [hsame] at hmp; exact (hmem0 ▸ hlow.nonStack) pg hpg mp hmp
        · rw [hmod] at hmp
          obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hmp
          exact (hmem0 ▸ hlow.nonStack) pg hpg old hold
  · have apic := Basic.Space.apicOverlaps_noKvm clean task.space a.address.toNat (Range.byteLength a.length)
    have bad : (Outcome.returns <$> Mprotect.execute a).run ⟨k, answers, [], none, cpu⟩ = .error .unsupported := by
      simp [Mprotect.execute, KernelData.driverProtects, apic, nx, supported, getCurrentTask,
        getAddressSpace, cur, sel, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, StateT.pure, Except.bind, Except.pure, Functor.map, StateT.map]
      rfl
    change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Mprotect.execute a)) cpu = _ at ran
    rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction

/-- The four address-space actions reachable after brk selects its task.
    A successful shrink or growth also updates the program break. -/
private inductive BrkChanges (sid : AddressSpaceId) : KernelData → KernelData → Prop where
  | same (k) : BrkChanges sid k k
  | split (k a n) : BrkChanges sid k (k.modifySpace sid (·.splitRange a n))
  | shrink (k a n) (away : Basic.Space.Outside a n 0x400000) : BrkChanges sid k (k.unmapPages sid a n)
  | grow (k a n) : BrkChanges sid k (k.mapFreshPages sid a n ⟨true,true,false⟩)
  | setBreak (k) (br : AddressSpace.ProgramBreak) (lo : 0x419000 ≤ br.start) : BrkChanges sid k (k.modifySpace sid fun sp => {sp with programBreak:=br})
  | trans {a b c} : BrkChanges sid a b → BrkChanges sid b c → BrkChanges sid a c

private theorem BrkChanges.memory {sid a b} (walk : BrkChanges sid a b) : Mallocng.ScratchDepth.Interior.MemoryOnly a b := by
  induction walk with
  | trans _ _ ha hb => exact ha.trans hb
  | _ => rfl

private theorem BrkChanges.pages {task : Task} {k out ckpt} (path : BrkChanges task.space k out)
    (cur : k.currentTask? = some task) (present : ∃ sp, k.space? task.space = some sp)
    (facts : Calls.AllocatorReplies.SpaceFacts ckpt k) (h : Pages (Memory.space k)) :
    Pages (Memory.space out) ∧ out.currentTask? = some task ∧
    (∃ sp, out.space? task.space = some sp) ∧ Calls.AllocatorReplies.SpaceFacts ckpt out := by
  induction path with
  | same => exact ⟨h,cur,present,facts⟩
  | trans _ _ first second =>
    obtain ⟨pages,cur',present',facts'⟩ := first cur present facts h
    exact second cur' present' facts' pages
  | split k a n =>
    obtain ⟨sp,sel⟩ := present
    have ok : Basic.Space.RegionsOk sp := by simpa [Memory.space,KernelData.currentSpace?,cur,sel] using facts.ordered
    exact ⟨splitPages cur sel ok h _ _,cur,⟨_,Musl.Mman.modify_space_some sel _⟩,(Calls.AllocatorReplies.splitUpdate cur sel facts _ _).facts⟩
  | shrink k a n away =>
    obtain ⟨sp,sel⟩ := present
    have ok : Basic.Space.RegionsOk sp := by simpa [Memory.space,KernelData.currentSpace?,cur,sel] using facts.ordered
    exact ⟨unmapPages cur sel ok h _ _ away,cur,⟨_,Musl.Mman.modify_space_some sel _⟩,(Calls.AllocatorReplies.unmapUpdate cur sel facts _ _).facts⟩
  | grow k a n =>
    obtain ⟨sp,sel⟩ := present
    have ok : Basic.Space.RegionsOk sp := by simpa [Memory.space,KernelData.currentSpace?,cur,sel] using facts.ordered
    have sel' := (Musl.InitTls.mapFresh_current cur sel a n (⟨true,true,false⟩ : AddressSpace.Permissions)).1
    have cur' : (k.mapFreshPages task.space a n ⟨true,true,false⟩).currentTask?=some task := cur
    exact ⟨freshPages cur sel ok h _ _ _,cur',⟨_,by simpa only [KernelData.currentSpace?,cur',Option.bind_some] using sel'⟩,
      (Calls.AllocatorReplies.freshUpdate cur sel facts _ _ _ rfl).facts⟩
  | setBreak k br lo =>
    obtain ⟨sp,sel⟩ := present
    have dst := (Basic.Space.space_modify cur sel (fun sp => {sp with programBreak := br})).1
    have before : Memory.space k = sp := by simp [Memory.space,KernelData.currentSpace?,cur,sel]
    refine ⟨?_,cur,⟨_,Musl.Mman.modify_space_some sel _⟩,(Calls.AllocatorReplies.breakUpdate cur sel facts br).facts⟩
    rw [dst]
    rw [before] at h
    exact ⟨⟨h.header,h.nonStack⟩,lo⟩

private def Follows {α} (sid : AddressSpaceId) (body : SysM α) : Prop :=
  ∀ ctx v out, body.run ctx=.ok (v,out) → BrkChanges sid ctx.kernel out.kernel ∧ out.events=ctx.events

private theorem bindPath {α β sid} {op : SysM α} {fn : α → SysM β}
    (first : Follows sid op) (rest : ∀ v, Follows sid (fn v)) : Follows sid (op >>= fn) := by
  intro ctx value out ran
  rw [StateT.run_bind] at ran
  cases read : op.run ctx with
  | error e => rw [read] at ran; contradiction
  | ok pair =>
    obtain ⟨v,m⟩ := pair
    rw [read] at ran
    obtain ⟨p,one⟩ := first _ _ _ read
    obtain ⟨q,two⟩ := rest _ _ _ _ ran
    exact ⟨.trans p q,two.trans one⟩

private theorem purePath {α sid} (v : α) : Follows sid (pure v) := by
  intro _ _ _ ran; cases ran; exact ⟨.same _,rfl⟩
private theorem throwPath {α sid} (e : Stop) : Follows sid (throw e : SysM α) := by
  intro _ _ _ ran; cases ran
private theorem getPath {sid} : Follows sid (get : SysM Context) := by
  intro _ _ _ ran; cases ran; exact ⟨.same _,rfl⟩
private theorem answerPath {sid} : Follows sid readAnswer := by
  intro ctx _ _ ran
  cases ctx with | mk kernel answers events growths cpu => cases answers <;> cases ran; exact ⟨.same _,rfl⟩
private theorem modPath {sid} (f : KernelData → KernelData) (valid : ∀ k, BrkChanges sid k (f k)) :
    Follows sid (modifyKernel f) := by
  intro ctx _ _ ran; cases ran; exact ⟨valid _,rfl⟩
private theorem ifPath {α sid} (p : Prop) [Decidable p] {left right : SysM α}
    (a : Follows sid left) (b : Follows sid right) : Follows sid (if p then left else right) := by split <;> assumption

private theorem selectedPath {α} {body : Task → AddressSpace → SysM α} {ctx task sp v out}
    (current : ctx.kernel.currentTask? = some task) (sel : ctx.kernel.currentSpace? = some sp)
    (path : Follows task.space (body task sp))
    (ran : (getCurrentTask >>= fun t => getAddressSpace >>= body t).run ctx = .ok (v,out)) :
    BrkChanges task.space ctx.kernel out.kernel ∧ out.events = ctx.events := by
  have read : getCurrentTask.run ctx = .ok (task,ctx) := by
    simp [getCurrentTask,StateT.run_bind,StateT.run_get,current]; rfl
  have space : getAddressSpace.run ctx = .ok (sp,ctx) := by
    simp [getAddressSpace,StateT.run_bind,StateT.run_get,sel]; rfl
  rw [StateT.run_bind,read] at ran
  change (getAddressSpace >>= body task).run ctx = _ at ran
  rw [StateT.run_bind,space] at ran
  exact path _ _ _ ran

set_option maxHeartbeats 2600000 in
private theorem brkPath {ctx t sp v out} (a : Brk.Arguments) (current : ctx.kernel.currentTask?=some t)
    (sel : ctx.kernel.currentSpace? = some sp) (lo : 0x419000 ≤ sp.programBreak.start)
    (addr : 0x419000 ≤ a.address.toNat) (ran : (Brk.execute a).run ctx=.ok (v,out)) : BrkChanges t.space ctx.kernel out.kernel ∧ out.events=ctx.events := by
  unfold Brk.execute at ran
  have away (n : Nat) : Basic.Space.Outside (BackingStore.pageCount a.address.toNat) n 0x400000 := by
    left
    change 1024 < (a.address.toNat + 4095) / 4096
    omega
  apply selectedPath current sel _ ran
  unfold getProcess
  unfold_brk_data_checks
  repeat' first
   | apply ifPath
   | exact getPath
   | exact answerPath
   | apply purePath
   | apply throwPath
   | exact modPath _ (fun _ => .split ..)
   | exact modPath _ (fun _ => .shrink _ _ _ (away _))
   | exact modPath _ (fun _ => .grow ..)
   | exact modPath _ (fun _ => .setBreak _ _ lo)
   | (apply bindPath; rotate_left; intro; rotate_left)
   | dsimp (config := {failIfUnchanged:=true}) only
   | split

private theorem brkPages {k dest : KernelData} {task sp raw answers cpu val ckpt}
    (cur : k.currentTask?=some task) (sel : k.currentSpace?=some sp) (clean : NoKvm k)
    (facts : Calls.AllocatorReplies.SpaceFacts ckpt k) (h : Pages (Memory.space k))
    (ran : Syscalls.execute k Brk.number raw answers cpu=.ok ⟨.returns val,dest,[]⟩) :
    Pages (Memory.space dest) := by
  have lo : 0x419000 ≤ sp.programBreak.start := by simpa [Memory.space,sel] using h.start
  by_cases high : 0x419000 ≤ raw.arg1.toNat
  case neg =>
    rcases Basic.Space.brk_unchanged_every k task sp cpu cur sel clean answers raw (.inr (.inl (by omega))) with ⟨_,bad⟩ | same
    · rw [ran] at bad; contradiction
    · rw [ran] at same; cases same; exact h
  let body := Brk.execute ⟨raw.arg1⟩
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> body)) cpu=_ at ran
  cases h : body.run ctx with
  | error e =>
    have bad : (Outcome.returns <$> body).run ctx=.error e := by rw [StateT.run_map,h]; rfl
    rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction
  | ok pair =>
    obtain ⟨v,⟨next,left,ev,growths,cpu'⟩⟩ := pair
    obtain ⟨path,events⟩ := brkPath _ (ctx:=ctx) cur sel lo high h
    change ev=[] at events
    subst ev
    have found : k.space? task.space=some sp := by simpa only [KernelData.currentSpace?,cur,Option.bind_some] using sel
    obtain ⟨pages,present,_,_⟩ := path.pages cur ⟨_,found⟩ facts ‹Pages (Memory.space k)›
    have ok : (Outcome.returns <$> body).run ctx=.ok (.returns v,⟨next,left,[],growths,cpu'⟩) := by rw [StateT.run_map,h]; rfl
    rcases runOutcome_release_every (fun _ u => Pages (Memory.space u)) pages ok
      (path.memory.noKvm clean).allKvmReferenced (by rw [present]; rfl) with ⟨_,bad⟩|⟨_,_,post,good⟩
    · rw [ran] at bad; contradiction
    · rw [ran] at good; cases good; exact post

private theorem pendingArguments {s : KernelState} {tid task e nr check}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .syscall e) (made : MadeCall s nr check) :
    e.context.get .rax &&& 0xffffffff = nr ∧ check (Engine.syscallArguments e.context) := by
  obtain ⟨tid', ref, lookup, num, args⟩ := made
  obtain rfl := Option.some.inj (current.symm.trans ref.selected)
  obtain ⟨_, seen, _, entry⟩ := pendingSyscall?_of current found phase
  obtain rfl := Option.some.inj (seen.symm.trans lookup)
  rw [entry, syscallNumber_eq] at num
  rw [entry] at args
  exact ⟨num, args⟩

private def RawPages (tid : Tid) (s : KernelState) : Prop :=
  ∀ {task e}, s.external.task? tid = some task → task.phase = .syscall e →
    ∀ answers val dest, Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val,dest,[]⟩ →
      MemoryOnly s.external dest ∧ Pages (Memory.space dest)

private theorem rawPages {i x ckpt} (state : WalkState i x)
    (facts : Calls.AllocatorReplies.SpaceFacts ckpt x.machine.external) (h : Pages (Memory.space x.machine.external))
    (outside : ∀ {task e}, x.machine.external.task? i.tid = some task → task.phase = .syscall e →
      let nr := e.context.get .rax &&& 0xffffffff
      let raw := Engine.syscallArguments e.context
      (nr = Munmap.number ∨ nr = Mmap.number ∧ (Mmap.Arguments.decode raw).replaces = true) →
      Basic.Space.Outside (raw.arg1.toNat / BackingStore.pageSize) (Range.pageCount raw.arg2) 0x400000) :
    RawPages i.tid x.machine := by
  intro task e found phase answers val dest ran
  cases state with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨_,seen,user⟩ := run.user
    rw [found] at seen; cases seen; rw [user] at phase; contradiction
  | pending ready keeps call replies tail held callers =>
    obtain ⟨_,_,go⟩ := (replies _ _ _ call).some
    have reply := WalkState.acceptedReply (i := i) (.pending ready keeps call replies tail held callers) go
    obtain ⟨t,sp,cur,sel⟩ := pending_space call.agrees call.pending
    have ok : Basic.Space.RegionsOk sp := by simpa [Memory.space,sel] using facts.ordered
    obtain ⟨v,k,brk | mmap | protect | unmap⟩ := reply.returnedAtSite
    all_goals
      obtain ⟨raw,policy,made,_⟩ := ‹Musl.CallReplied ..›
      obtain ⟨num,eqRaw⟩ := pendingArguments call.pending.current found phase made
      subst raw
      rw [num] at ran
    · exact ⟨brkFrame cur ready.kvm ran, brkPages cur sel ready.kvm facts h ran⟩
    · exact ⟨anonFrame cur sel ready.kvm policy.2.1 ran,
        mmapPages cur sel ready.kvm policy ok h (fun fixed => outside found phase (.inr ⟨num,fixed⟩)) ran⟩
    · exact ⟨protectFrame cur sel ready.kvm policy.protection ran,
        mprotectPages cur sel ready.kvm ok policy h ran⟩
    · exact ⟨unmapFrame cur sel ready.kvm ran,
        munmapPages cur sel ready.kvm ok h (outside found phase (.inl num)) ran⟩

private theorem replyPages {i x y answers} (state : WalkState i x) (raw : RawPages i.tid x.machine)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply answers) = .next y []) :
    Pages (Memory.space y.machine.external) := by
  have reply := state.acceptedReply go
  cases state with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨task,found,user⟩ := run.user
    rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
  | pending ready _ call every _ _ _ =>
    rcases (every _ _ _ call).every answers with rejected | ⟨z,t,step,run,_,_⟩
    · rw [rejected] at go; contradiction
    rw [go] at step; cases step
    obtain ⟨task,e,found,pending,_⟩ := call.pending.entry
    have finish {num check val dest} (record : Musl.CallReplied x.machine (.reply answers) num check val dest) :
        Pages (Memory.space y.machine.external) := by
      obtain ⟨_,_,execute⟩ := raw_of_record call.pending record
      obtain ⟨mem,pages⟩ := raw found pending answers val dest (execute task e found pending).1
      obtain ⟨_,_,ph⟩ := settled_memory call.pending go run ready.quiet
        (fun t e ht hp => (execute t e ht hp).1) mem
      have same := (ph.memory (mem.fields.1.trans call.pending.current)).1
      simpa only [Memory.space,same] using pages
    obtain ⟨_,_,b|m|p|u⟩ := reply.returnedAtSite
    all_goals apply finish <;> assumption

private theorem runStore {i x input y} (state : WalkState i x)
    (before : ∀ t o, Running x i.tid t → ¬ ReturnThread Img.image i.outer o t)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run input)=.next y []) :
    y.machine.external={x.machine.external with backing:=y.machine.external.backing} ∨
      PhaseChanged x.machine.external y.machine.external i.tid := by
  cases state with
  | user ag run only facts shift suffix active callers =>
    have rel := running_relation ag run
    obtain ⟨_,_,_,_,_,_,member,_⟩ := active
    have localBody := cursor_local (shift.boundary rel.boundary) (shift.member member)
    cases suffix with
    | stop endAt =>
      obtain ⟨out,ret⟩ := i.returned endAt
      obtain ⟨actual,pop⟩ := shift.returned localBody ret
      exact (before _ actual run pop).elim
    | step instruction tail =>
      obtain ⟨u,next,_⟩ := shift.next localBody instruction
      obtain ⟨z,fired,run',ag'⟩ := Img.instrs.run_step next ag run input
      rw [go] at fired; cases fired
      have store := thread_step_store next
      rw [rel.store,(running_relation ag' run').store] at store
      exact .inl store
    | call P keeps instruction site ready every tail =>
      have physical := shift.syscall (shift.boundary rel.boundary) instruction site
      obtain ⟨z,fired,_,phase,_,_,_,_⟩ := ag.run_call Img.instrs run physical site input
      rw [go] at fired; cases fired
      exact .inr phase
  | pending _ _ call _ _ _ _ =>
    rcases call.pending.any call.agrees (.run input) with rejected | ⟨bad,_⟩ | ⟨_,bad⟩ |
      ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩
    · rw [rejected] at go; contradiction
    all_goals contradiction

private theorem expiryPages {x y file answers} (src : Pages (Memory.space x.machine.external))
    (ag : Agrees Img.instrs.lifting x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.trigger file answers)=.next y []) :
    Pages (Memory.space y.machine.external) := by
  rcases ag.trigger_every file answers with rejected|⟨f,st,dl,tm,found,kind,_,step,_⟩
  · rw [rejected] at go; contradiction
  rw [go] at step; cases step
  exact src

private theorem otherPages {i x y d} (src : Pages (Memory.space x.machine.external)) (state : WalkState i x)
    (noRun : ∀ a, d≠.run a) (noReply : ∀ a, d≠.reply a)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y []) : Pages (Memory.space y.machine.external) := by
  cases state with
  | user ag run only facts shift tail active callers =>
    obtain ⟨task,found,user⟩ := run.user
    cases d with
    | run a => exact (noRun a rfl).elim
    | reply a => exact (noReply a rfl).elim
    | trigger f a => exact expiryPages src ag go
    | network id e => rw [vm_reject (engine_network_absent id e (facts.socketAbsent id))] at go; contradiction
    | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim
    | schedule t =>
      by_cases selected : t=i.tid
      · subst t; rw [ag.schedule_current run.current found (.inl user)] at go; cases go; exact src
      have absent : x.machine.external.task? t=none := by
        cases looked : x.machine.external.task? t with
        | none => rfl
        | some other => exact (selected (only _ _ looked)).elim
      rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | resume t a =>
      have rej := engine_resume_notBlocked (s:=x.machine) (p:=Machine.Profile.platform) t a (by
        intro other got e wait blocked
        obtain rfl := only t other got
        rw [found] at got; cases got; rw [user] at blocked; contradiction)
      rw [vm_reject rej] at go; contradiction
  | pending facts keeps call every tail held callers =>
    rcases call.pending.any call.agrees d with reject|⟨_,same⟩|⟨a,rfl⟩|⟨f,a,rfl,_⟩|⟨pid,rfl,_⟩|⟨id,e,rfl,_⟩|⟨_,rfl,_⟩
    · rw [reject] at go; contradiction
    · rw [same] at go; cases go; exact src
    · exact (noReply a rfl).elim
    · exact expiryPages src call.agrees go
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id e (facts.socketAbsent id))] at go; contradiction
    · exact (externalPipeEnd_ne_next go).elim

private theorem applyAtRoot {l row r} (a : ChatRoot.Admitted l row r)
    {P : Launch → List Decision → State Img.image → List (Frame KernelData) → Prop}
    (malloc : AdmittedProperty "malloc" (mallocSpec replyRule) P)
    (free : AdmittedProperty "free" (freeSpec replyRule) P) :
    P l r.invocation.key.entry r.invocation.start r.invocation.stack := by
  have prop : AdmittedProperty r.site.fn r.site.spec P := by
    cases r.site <;> first | exact malloc | exact free
  obtain ⟨t, enter, run⟩ := a.entered
  exact prop _ _ _ _ _ _ t a.pre enter a.agrees run a.phys.only a.floor
    a.phys.kernel.socketAbsent a.phys.noExternalZombie

private theorem walked {l row r} (a : ChatRoot.Admitted l row r) :
    Walked l r.invocation.key.entry r.invocation.start r.invocation.stack := by
  apply applyAtRoot a
  · exact admitted_walk (public_malloc_of_impl (Malloc.Public.malloc_satisfies replyRule)) (by decide)
      (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
      (fun c => ⟨c.call.mem.current,replyRule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
  · exact admitted_walk (public_free_satisfies replyRule) (by decide)
      (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
      (fun c => ⟨c.call.mem.current,replyRule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)

private theorem transport {l ds r q x} (admits : ChatRoot.Admitted l ds r)
    (header : AllocatorHeaderOutside l ds)
    (inside : AllocatorInterior l Img.instrs r.invocation.key.entry r.invocation.start r.invocation.stack q x) :
    Pages (Memory.space x.machine.external) ∧ RawPages l.tid x.machine := by
  have inv : HeapInv r.call.E r.invocation.start.machine.external r.call.H := by
    have pre := admits.pre
    cases site : r.site <;> rw [site] at pre <;> exact pre.1.inv
  obtain ⟨sp,sel,_⟩ := admits.phys.kernel.space
  have start := (inv.2.2.brk sp sel).1
  have eqSp : Memory.space r.invocation.start.machine.external = sp := by simp [Memory.space,sel]
  have initial : Pages (Memory.space r.invocation.start.machine.external) :=
    ⟨admits.phys.kernel.low,eqSp.symm ▸ start⟩
  obtain ⟨_,_,run⟩ := admits.entered
  have phys : AllocatorPhysical l r.invocation.key.entry r.invocation.start r.invocation.stack :=
    applyAtRoot admits (mallocPhysical replyRule) (freePhysical replyRule)
  have initialFacts := admits.phys.toPhysicalFacts run.current
  obtain ⟨i,tid,outer,_,states⟩ := walked admits
  have raw {p z} (at_ : AllocatorInterior l Img.instrs r.invocation.key.entry r.invocation.start r.invocation.stack p z)
      (h : Pages (Memory.space z.machine.external)) : RawPages l.tid z.machine := by
    rw [← tid]
    apply rawPages (states at_).1 (phys initialFacts at_).space h
    rw [tid]
    exact fun htask phase => header admits at_ htask phase
  suffices h : Pages (Memory.space x.machine.external) from ⟨h,raw inside h⟩
  induction inside with
  | entryState => exact initial
  | @step p x y d prev before go ih =>
    have state := (states prev).1
    cases d with
    | reply answers => exact replyPages state (tid.symm ▸ raw prev ih) go
    | run input =>
      rcases runStore state (fun t o run ret => before ⟨input,t,o,rfl,tid ▸ run,outer ▸ ret⟩) go with same | ph
      · rw [same]; exact ih
      have current : x.machine.external.current = some i.tid := by
        cases state with
        | user _ run _ _ _ _ _ _ => exact run.current
        | pending _ _ call _ _ _ _ => exact call.pending.current
      simpa only [Memory.space,(ph.memory current).1] using ih
    | _ => exact otherPages ih state (fun _ h => by cases h) (fun _ h => by cases h) go

end AllocatorLowPages

-- The admitted root already provides the entry facts from the cut.
set_option linter.unusedVariables false in
/-- Preserve low pages along the admitted invocation and in its raw brk and mmap replies. -/
theorem allocatorLowPages {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (header : AllocatorHeaderOutside l ds) : AllocatorLowPages l ds := by
  intro r q x admits inside
  obtain ⟨pages,raw⟩ := AllocatorLowPages.transport admits header inside
  exact ⟨pages.toLowPages,fun found phase _ answers val dest ran =>
    (raw found phase answers val dest ran).2.toLowPages⟩

end ProvableZdr.Llama2c.Parts.Heap
