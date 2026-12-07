import ProvableZdr.Mallocng.AllocMeta.ReserveSeg

/-!
# `alloc_meta`'s raw `brk` calls

Blocks 24, 35 and 37 make `brk` with their own `syscall`. A request at the break, below its start or
past the task size changes nothing (`brk_unchanged_every`, as R3's `brk_query_every`); a growth by
whole pages above the break either changes nothing or maps fresh read-write pages over a range that
was unmapped (R3's `brk_grow_every`).
-/

namespace ProvableZdr.Llama2c.Basic.Space

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM

/-- **A `brk` request that changes nothing** (at the break, below its start, or past the task
size): every reply is rejected or returns the break with the kernel data unchanged. -/
theorem brk_unchanged_every (k : KernelData) (task : Task) (sp : AddressSpace) (cpu : CpuInfo)
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (answers : List Answer) (raw : RawArguments)
    (cond : raw.arg1.toNat = sp.programBreak.current ∨ raw.arg1.toNat < sp.programBreak.start ∨
      Range.taskSize < raw.arg1.toNat) :
    (∃ e, Syscalls.execute k Brk.number raw answers cpu = .error (.input e)) ∨
      Syscalls.execute k Brk.number raw answers cpu =
        .ok ⟨.returns (BitVec.ofNat 64 sp.programBreak.current), k, []⟩ := by
  change (∃ e, runOutcome k answers (withDriverReleaseOnReturn
      (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩)) cpu = .error (.input e)) ∨
    runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩)) cpu =
        .ok ⟨.returns (BitVec.ofNat 64 sp.programBreak.current), k, []⟩
  have present : k.currentTask?.isSome = true := by rw [ht]; rfl
  have hb : (raw.arg1.toNat == sp.programBreak.current || decide (raw.arg1.toNat < sp.programBreak.start) ||
      decide (raw.arg1.toNat > Range.taskSize)) = true := by
    rcases cond with h | h | h <;> simp [h]
  have ran : (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩).run ⟨k, answers, [], none, cpu⟩ =
      .ok (.returns (BitVec.ofNat 64 sp.programBreak.current), ⟨k, answers, [], none, cpu⟩) := by
    simp only [Brk.execute, getCurrentTask, getAddressSpace, ht, hs, StateT.run, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure, Functor.map,
      StateT.map]
    simp only [Option.getD_some, hb, ↓reduceIte]
    rfl
  rcases runOutcome_release_every (fun v k' => v = BitVec.ofNat 64 sp.programBreak.current ∧ k' = k)
      ⟨rfl, rfl⟩ ran hk.allKvmReferenced present with h | ⟨v, k', ⟨rfl, rfl⟩, h⟩
  · exact Or.inl h
  · exact Or.inr h

end ProvableZdr.Llama2c.Basic.Space

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

theorem site24 : SysCall image "__malloc_alloc_meta" (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) 24 25 :=
  ⟨func_am, ⟨rfl, _, rfl, rfl⟩, _, Image.blockAddr_of_entry entry_am 24, Image.blockAddr_of_entry entry_am 25⟩

theorem site35 : SysCall image "__malloc_alloc_meta" (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) 35 36 :=
  ⟨func_am, ⟨rfl, _, rfl, rfl⟩, _, Image.blockAddr_of_entry entry_am 35, Image.blockAddr_of_entry entry_am 36⟩

theorem site37 : SysCall image "__malloc_alloc_meta" (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) 37 38 :=
  ⟨func_am, ⟨rfl, _, rfl, rfl⟩, _, Image.blockAddr_of_entry entry_am 37, Image.blockAddr_of_entry entry_am 38⟩

end ProvableZdr.Mallocng.AM

namespace ProvableZdr.Llama2c.Basic.Space

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open X86Proofs.VM

/-- **A `brk` growth changes only the caller's address space**, keeping the code in it (the code is
mapped, so outside the unmapped growth). -/
theorem brkGrown_spaceReturn {img : Image KernelData} {k : KernelData} {task : Task} {sp : AddressSpace}
    {tid : Tid} {addr : BitVec 64} (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp)
    (cur : k.current = some tid) (ok : RegionsOk sp) (alloc : Allocated k)
    (un : sp.Unmapped (BackingStore.pageCount sp.programBreak.current)
      (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current + 1)) :
    SpaceReturn img k (brkGrown k task sp addr) tid ∧ armedCount (brkGrown k task sp addr) = armedCount k := by
  have found : k.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, ht, Option.bind_some] using hs
  have fr := brkGrow ht found ok (BackingStore.pageCount sp.programBreak.current)
    (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current)
    { sp.programBreak with current := addr.toNat }
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, rfl⟩
  rintro task' htask' ⟨space, hspace, hcode⟩
  have same : task' = task := by
    have h : k.currentTask? = some task' := by
      simp only [KernelData.currentTask?, cur, Option.bind_some, htask']
    rw [ht] at h; exact (Option.some.inj h).symm
  subst same
  rw [found] at hspace; cases hspace
  have ct : (brkGrown k task' sp addr).currentTask? = some task' := ht
  obtain ⟨sp', hsp'⟩ : ∃ sp', (brkGrown k task' sp addr).space? task'.space = some sp' := by
    have post := Musl.InitTls.mapFresh_current ht found (BackingStore.pageCount sp.programBreak.current)
      (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current) ⟨true, true, false⟩
    have sel := post.1
    have ct₁ : (k.mapFreshPages task'.space (BackingStore.pageCount sp.programBreak.current)
        (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current)
        ⟨true, true, false⟩).currentTask? = some task' := ht
    change _ = _ at sel
    simp only [KernelData.currentSpace?, ct₁, Option.bind_some] at sel
    exact ⟨_, ProvableZdr.Llama2c.Musl.Mman.modify_space_some sel _⟩
  have cur' : (brkGrown k task' sp addr).currentSpace? = some sp' := by
    simp only [KernelData.currentSpace?, ct, Option.bind_some, hsp']
  have ms : Memory.space (brkGrown k task' sp addr) = sp' := by
    simp only [Memory.space, cur', Option.getD_some]
  have my : Memory.space k = sp := by simp only [Memory.space, hs, Option.getD_some]
  refine ⟨sp', hsp', fun x hx => ?_⟩
  obtain ⟨low, mp, hmp, hexec, hbyte⟩ := hcode x hx
  have out : Outside (BackingStore.pageCount sp.programBreak.current)
      (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current) x.1.toNat := by
    have := ProvableZdr.Llama2c.Musl.Mman.outside_of_unmapped un hmp
    unfold Outside at this ⊢; omega
  have hm := fr.mappings x.1.toNat out
  rw [ms, my] at hm
  refine ⟨low, mp, hm ▸ hmp, hexec, ?_⟩
  have hl := fr.location out
  rw [ms, my] at hl
  unfold Memory.byte
  rw [hl]
  unfold Memory.byte at hbyte
  cases hloc : Memory.location sp x.1.toNat with
  | none => rw [hloc] at hbyte; exact hbyte
  | some cell =>
    rw [hloc] at hbyte
    rw [← hbyte]
    exact fr.backing cell.1 (alloc.mapped _ _ _ (by rw [my]; exact hloc)) _
      (LinuxUserProofs.Memory.location_offset _ _ _ _ hloc)

end ProvableZdr.Llama2c.Basic.Space

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Basic.Space

/-- What a returned `brk` of `addr` leaves, from the kernel data `k` it is made at: the break and
nothing changed, or (a growth) `addr` and fresh pages over a range that was unmapped. -/
def BrkOutcome (k : KernelData) (addr value : BitVec 64) (k' : KernelData) : Prop :=
  ∃ task sp, k.currentTask? = some task ∧ k.currentSpace? = some sp ∧
    ((value = BitVec.ofNat 64 sp.programBreak.current ∧ k' = k) ∨
      (value = addr ∧ k' = brkGrown k task sp addr ∧
        sp.Unmapped (BackingStore.pageCount sp.programBreak.current)
          (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current + 1) ∧
        sp.programBreak.current < addr.toNat ∧ addr.toNat ≤ LinuxUser.Syscalls.Memory.Range.taskSize))


end ProvableZdr.Mallocng.AM

namespace ProvableZdr.Llama2c.Basic.Space

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM

/-- `brk`'s reply read on an `ENOMEM` answer, for a change across pages: an allocation failure. -/
private theorem brkChoice_read_nomem {α : Type} (r c : Bool) (hc : c = true) (k : KernelData)
    (ys : List Answer) (cpu : CpuInfo) (g : Brk.Choice r c → SysM α) :
    StateT.bind (Brk.Choice.read r c) g ⟨k, .error Errno.ENOMEM :: ys, [], none, cpu⟩ =
      g (.outOfMemory hc) ⟨k, ys, [], none, cpu⟩ := by
  subst hc; cases r <;> rfl

set_option maxHeartbeats 1600000 in
/-- **Some reply to a growing `brk` returns**: with no answer when the call returns before reading
one, with `ENOMEM` otherwise; the old break, nothing changed. -/
theorem brk_grow_some (k : KernelData) (task : Task) (sp : AddressSpace) (cpu : CpuInfo) (proc : Process)
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp)
    (hp : k.currentProcess? = some proc) (addr : BitVec 64)
    (hst : sp.programBreak.start ≤ sp.programBreak.current)
    (hgt : sp.programBreak.current < addr.toNat) (hle : addr.toNat ≤ Range.taskSize)
    (hpg : BackingStore.pageCount sp.programBreak.current < BackingStore.pageCount addr.toNat)
    (hdata : DataHeadroom sp proc.limits (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current)) :
    (Brk.execute ⟨addr⟩).run ⟨k, [], [], none, cpu⟩ =
        .ok (BitVec.ofNat 64 sp.programBreak.current, ⟨k, [], [], none, cpu⟩) ∨
      (Brk.execute ⟨addr⟩).run ⟨k, [.error Errno.ENOMEM], [], none, cpu⟩ =
        .ok (BitVec.ofNat 64 sp.programBreak.current, ⟨k, [], [], none, cpu⟩) := by
  unfold Brk.execute
  unfold_brk_data_checks
  have hp' : k.currentProcess? = some proc := hp
  have h1 : ¬ addr.toNat = sp.programBreak.current := Nat.ne_of_gt hgt
  have h2 : ¬ Range.taskSize < addr.toNat := Nat.not_lt.2 hle
  have h3 : ¬ addr.toNat < sp.programBreak.start := Nat.not_lt.2 (Nat.le_trans hst (Nat.le_of_lt hgt))
  have h4 : ¬ BackingStore.pageCount addr.toNat < BackingStore.pageCount sp.programBreak.current :=
    Nat.not_lt.2 (Nat.le_of_lt hpg)
  have h5 : ¬ BackingStore.pageCount addr.toNat = BackingStore.pageCount sp.programBreak.current :=
    Nat.ne_of_gt hpg
  have dataLimit : (proc.limits.limit RLIMIT_DATA).toOption = proc.limits[RLIMIT_DATA]? := rfl
  have crosses : (BackingStore.pageCount addr.toNat != BackingStore.pageCount sp.programBreak.current) = true :=
    bne_iff_ne.mpr h5
  simp [getCurrentTask, getAddressSpace, getProcess, ht, hs, hp', dataLimit, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure, h1, h2, h3, h4, h5, hpg]
  have rd : ∀ (ys : List Answer) (x : Answer) (g : Answer → SysM (BitVec 64)),
      StateT.bind readAnswer g ⟨k, x :: ys, [], none, cpu⟩ = g x ⟨k, ys, [], none, cpu⟩ :=
    fun _ _ _ => rfl
  have rd0 : ∀ (g : Answer → SysM (BitVec 64)),
      StateT.bind readAnswer g ⟨k, [], [], none, cpu⟩ = .error (.input .missing) := fun _ => rfl
  have hpf : ∀ (f : Bool → SysM (BitVec 64)) (s : Context), StateT.bind (StateT.pure false) f s = f false s :=
    fun _ _ => rfl
  cases hl : proc.limits[RLIMIT_DATA]?
  all_goals
    simp only [Option.bind_none, Option.bind_some]
    try simp only [hdata _ hl, decide_false, Bool.false_and, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals first
      | exact .inl rfl
      | skip
    all_goals
      try simp only [bind, Except.bind, Except.pure, Bool.false_eq_true, ↓reduceIte]
      try simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      try simp only [rd, rd0]
      first
        | exact .inl rfl
        | exact .inr rfl
        | (right; simp [Errno.ENOMEM, Errno.ENOSPC]; done)
        | (right; rw [brkChoice_read_nomem _ _ crosses]; rfl)
        | skip

end ProvableZdr.Llama2c.Basic.Space

namespace ProvableZdr.Llama2c.Basic.Space

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM

theorem brk_mapRun (x : SysM (BitVec 64)) (c : Context) :
    (Outcome.returns <$> x).run c = (x.run c).map fun p => (.returns p.1, p.2) := by
  simp only [StateT.run, Functor.map, StateT.map, bind, Except.bind]
  cases x c <;> rfl

/-- **A `brk` request that changes nothing returns** on no answer. -/
theorem brk_unchanged_some (k : KernelData) (task : Task) (sp : AddressSpace) (cpu : CpuInfo)
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp) (hk : NoKvm k) (raw : RawArguments)
    (cond : raw.arg1.toNat = sp.programBreak.current ∨ raw.arg1.toNat < sp.programBreak.start ∨
      Range.taskSize < raw.arg1.toNat) :
    Syscalls.execute k Brk.number raw [] cpu =
      .ok ⟨.returns (BitVec.ofNat 64 sp.programBreak.current), k, []⟩ := by
  change runOutcome k [] (withDriverReleaseOnReturn (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩)) cpu = _
  have present : k.currentTask?.isSome = true := by rw [ht]; rfl
  have hb : (raw.arg1.toNat == sp.programBreak.current || decide (raw.arg1.toNat < sp.programBreak.start) ||
      decide (raw.arg1.toNat > Range.taskSize)) = true := by
    rcases cond with h | h | h <;> simp [h]
  refine runOutcome_release_returns (cpu' := cpu) (growths := none) _ _ _ _ _ ?_ hk.allKvmReferenced present
  simp only [Brk.execute, getCurrentTask, getAddressSpace, ht, hs, StateT.run, bind, StateT.bind, get,
    getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure, Functor.map,
    StateT.map]
  simp only [Option.getD_some, hb, ↓reduceIte]
  rfl

/-- **Some reply to a growing `brk` returns**, through the call's handler. -/
theorem brk_grow_some_exec (k : KernelData) (task : Task) (sp : AddressSpace) (cpu : CpuInfo) (proc : Process)
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp)
    (hp : k.currentProcess? = some proc) (hk : NoKvm k) (raw : RawArguments)
    (hst : sp.programBreak.start ≤ sp.programBreak.current)
    (hgt : sp.programBreak.current < raw.arg1.toNat) (hle : raw.arg1.toNat ≤ Range.taskSize)
    (hpg : BackingStore.pageCount sp.programBreak.current < BackingStore.pageCount raw.arg1.toNat)
    (hdata : DataHeadroom sp proc.limits
      (BackingStore.pageCount raw.arg1.toNat - BackingStore.pageCount sp.programBreak.current)) :
    ∃ answers, Syscalls.execute k Brk.number raw answers cpu =
      .ok ⟨.returns (BitVec.ofNat 64 sp.programBreak.current), k, []⟩ := by
  have present : k.currentTask?.isSome = true := by rw [ht]; rfl
  rcases brk_grow_some k task sp cpu proc ht hs hp raw.arg1 hst hgt hle hpg hdata with e | e
  · refine ⟨[], ?_⟩
    change runOutcome k [] (withDriverReleaseOnReturn (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩)) cpu = _
    refine runOutcome_release_returns (cpu' := cpu) (growths := none) _ _ _ _ _ ?_ hk.allKvmReferenced present
    rw [brk_mapRun, e]; rfl
  · refine ⟨[.error Errno.ENOMEM], ?_⟩
    change runOutcome k _ (withDriverReleaseOnReturn (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩)) cpu = _
    refine runOutcome_release_returns (cpu' := cpu) (growths := none) _ _ _ _ _ ?_ hk.allKvmReferenced present
    rw [brk_mapRun, e]; rfl

end ProvableZdr.Llama2c.Basic.Space

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Basic.Space

set_option maxHeartbeats 800000 in
/-- **Every reply to one of `alloc_meta`'s `brk` calls**: some reply goes on, and every accepted reply
returns to block `cont` with the result in RAX, where `tail` goes on. -/
theorem brk_reply {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {b : Nat}
    {acc : List α} {site cont : Nat} {body : Body KernelData} {s : List (Frame KernelData)}
    (hb : (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).blocks cont = some body)
    {a : BitVec 64} (haddr : image.blockAddr "__malloc_alloc_meta" cont = some a)
    {m : KernelData} (cur : m.current = some tid) (ready : Musl.CallsReady m) {sp : AddressSpace}
    (hsp : m.currentSpace? = some sp) (ok : RegionsOk sp) (alloc : Allocated m)
    (hproc : ∃ proc, m.currentProcess? = some proc) (currentLow : sp.programBreak.current < 2 ^ 63)
    {addr : BitVec 64}
    (cases : (sp.programBreak.start ≤ sp.programBreak.current ∧ sp.programBreak.current < addr.toNat ∧
        addr.toNat ≤ Range.taskSize ∧
        BackingStore.pageCount sp.programBreak.current < BackingStore.pageCount addr.toNat ∧
        ∀ proc, m.currentProcess? = some proc → DataHeadroom sp proc.limits
          (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current)) ∨
      (addr.toNat = sp.programBreak.current ∨ addr.toNat < sp.programBreak.start ∨
        Range.taskSize < addr.toNat))
    {raw : CFG.Values Value Reg.count} {y : VM.State image} {regs : CFG.Values Value Reg.count} {k₀ : KernelData}
    (atCall : CallAt L tid raw (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) "__malloc_alloc_meta"
      site cont s (TimersExpired m) y regs k₀)
    (hnum : callNumber regs = Brk.number) (harg : (callArguments regs).arg1 = addr)
    (tail : ∀ answers value k' scope (z : VM.State image), BrkOutcome y.machine.external addr value k' →
      ReturnedRegs regs value scope → PhaseChanged k' z.machine.external tid →
      HeapReply m.current (y.machine, .reply answers) →
      CallsSegment L tid obs Q b (acc ++ obs y.machine (.reply answers))
        ⟨"__malloc_alloc_meta", cont, 0, ⟨scope, body, z.machine.external⟩, s⟩) :
    ReplyEvery K tid y ∧ ∀ answers z v, (linuxUserVM image K).step y (.reply answers) = .next z [] →
      Running z tid v → CallsSegment L tid obs Q b (acc ++ obs y.machine (.reply answers)) v := by
  obtain ⟨ycur, yspace, yback, yready, task, ytask, ycurTask⟩ :=
    ProvableZdr.Llama2c.Musl.Mman.callFacts atCall.ready atCall.phase cur ready
  have ys : y.machine.external.currentSpace? = some sp := yspace.trans hsp
  have mem₁ := TimersExpired.memory atCall.ready
  have yms : Memory.space y.machine.external = Memory.space m := by unfold Memory.space; rw [yspace]
  have yproc : y.machine.external.currentProcess? = m.currentProcess? := by
    obtain ⟨tk, ph, f₁, -, -, hh⟩ := atCall.phase
    have hk := ProvableZdr.Mallocng.timers_rest atCall.ready
    have pr : k₀.processes = m.processes := by rw [← hk]
    have tks : k₀.tasks = m.tasks := mem₁.2.2.2
    have ck₀ : k₀.current = some tid := mem₁.2.2.1.trans cur
    have fm : m.task? tid = some tk := by unfold KernelData.task? at f₁ ⊢; rw [← tks]; exact f₁
    unfold KernelData.currentProcess? KernelData.currentTask?
    rw [hh]
    simp only [show (k₀.setTask tid { tk with phase := ph }).current = k₀.current from rfl, ck₀, cur,
      Option.bind_some, task?_setTask, ite_true, fm]
    unfold KernelData.process?
    change k₀.processes.get? tk.process = _
    rw [pr]
  obtain ⟨proc, hproc⟩ := hproc
  have yproc' : y.machine.external.currentProcess? = some proc := yproc.trans hproc
  have yfs : y.machine.external.fileSystem = m.fileSystem := by
    obtain ⟨tk, ph, -, -, -, hh⟩ := atCall.phase
    rw [hh]; change k₀.fileSystem = _
    have hk := ProvableZdr.Mallocng.timers_rest atCall.ready
    rw [← hk]
  have yalloc : Allocated y.machine.external :=
    allocated_of_view alloc (fun x => by rw [yms]) (by rw [yback]) yfs
  let R := fun value k' => BrkOutcome y.machine.external addr value k'
  have hexec : ∀ answers, (∃ err, Syscalls.execute y.machine.external Brk.number
      (callArguments regs) answers profileCpu = .error (.input err)) ∨ ∃ value k', R value k' ∧
      Syscalls.execute y.machine.external Brk.number (callArguments regs) answers profileCpu =
        .ok ⟨.returns value, k', []⟩ := by
    intro answers
    rcases cases with ⟨h1, h2, h3, h4, h5⟩ | hu
    · rcases brk_grow_every y.machine.external task sp profileCpu proc ycurTask ys yproc' yready.kvm answers
        (callArguments regs) h1 (by rw [harg]; exact h2) (by rw [harg]; exact h3) (by rw [harg]; exact h4)
        (by rw [harg]; exact h5 proc hproc) with e | e | ⟨e, hU⟩
      · exact .inl e
      · exact .inr ⟨_, _, ⟨task, sp, ycurTask, ys, .inl ⟨rfl, rfl⟩⟩, e⟩
      · rw [harg] at e hU; exact .inr ⟨_, _, ⟨task, sp, ycurTask, ys, .inr ⟨rfl, rfl, hU, h2, h3⟩⟩, e⟩
    · rcases brk_unchanged_every y.machine.external task sp profileCpu ycurTask ys yready.kvm answers
        (callArguments regs) (by rw [harg]; exact hu) with e | e
      · exact .inl e
      · exact .inr ⟨_, _, ⟨task, sp, ycurTask, ys, .inl ⟨rfl, rfl⟩⟩, e⟩
  have facts : ∀ value k', R value k' → SpaceReturn image y.machine.external k' tid ∧
      armedCount k' ≤ armedCount y.machine.external := by
    rintro value k' ⟨task', sp', ht', hs', (⟨-, rfl⟩ | ⟨-, rfl, hU, -, -⟩)⟩
    · exact ⟨⟨rfl, rfl, rfl, fun _ _ h => h⟩, Nat.le_refl _⟩
    · rw [ys] at hs'; cases hs'
      have := brkGrown_spaceReturn (img := image) ht' ys ycur ok yalloc hU
      exact ⟨this.1, Nat.le_of_eq this.2⟩
  have noRestart : ∀ value k', R value k' → Errno.restartCode? value = none := by
    rintro value k' ⟨_, space, _, found, result⟩
    have eq := Option.some.inj (found.symm.trans ys)
    subst space
    apply restartCode?_eq_none_of_lt
    rcases result with ⟨rfl, _⟩ | ⟨rfl, _, _, _, low⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · have limit : Range.taskSize < 2 ^ 64 - 516 := by decide
      omega
  have hsome : ∃ answers value k', R value k' ∧ Syscalls.execute y.machine.external Brk.number
      (callArguments regs) answers profileCpu = .ok ⟨.returns value, k', []⟩ := by
    rcases cases with ⟨h1, h2, h3, h4, h5⟩ | hu
    · obtain ⟨answers, e⟩ := brk_grow_some_exec y.machine.external task sp profileCpu proc ycurTask ys yproc'
        yready.kvm (callArguments regs) h1 (by rw [harg]; exact h2) (by rw [harg]; exact h3)
        (by rw [harg]; exact h4) (by rw [harg]; exact h5 proc hproc)
      exact ⟨answers, _, _, ⟨task, sp, ycurTask, ys, .inl ⟨rfl, rfl⟩⟩, e⟩
    · exact ⟨[], _, _, ⟨task, sp, ycurTask, ys, .inl ⟨rfl, rfl⟩⟩,
        brk_unchanged_some y.machine.external task sp profileCpu ycurTask ys yready.kvm (callArguments regs)
          (by rw [harg]; exact hu)⟩
  have hhandler := yready.noHandler tid a
  refine ⟨replyEvery_space atCall.agrees atCall.pending atCall.alone R yready.quiet hnum hexec
    (fun value k' hR => (facts value k' hR).1) noRestart (fun value k' hR => (facts value k' hR).2) hsome
    func_am hb haddr hhandler, ?_⟩
  intro answers z v step running
  rcases hexec answers with ⟨err, hrej⟩ | ⟨value, k', hR, hok⟩
  · rw [atCall.pending.reply_input yready.quiet (by rw [hnum]; exact hrej)] at step
    cases step
  obtain ⟨scope, z', regsRet, returned⟩ := reply_space_ok atCall.agrees atCall.pending yready.quiet
    hnum hok (noRestart value k' hR) (facts value k' hR).1 func_am hb haddr hhandler
  rw [returned.step] at step
  cases step
  rw [← returned.running.thread_eq running]
  exact tail answers value k' scope z hR regsRet returned.store
    ⟨ycur.trans cur.symm, value, k', .inl ⟨callArguments regs, trivial, by rw [← hnum]; exact atCall.pending.madeCall, answers, rfl, hok⟩⟩

end ProvableZdr.Mallocng.AM
