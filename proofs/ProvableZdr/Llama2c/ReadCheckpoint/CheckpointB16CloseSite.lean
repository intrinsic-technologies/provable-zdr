import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadRow
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFcloseEntry
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCloseRoom
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCloseTable
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosedField
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileCut
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointPath
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFd
import ProvableZdr.Llama2c.ReadCheckpoint.OpenSite
import ProvableZdr.Llama2c.ReadCheckpoint.CloseSite
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedHeap

/-! Prove the reader's b16 close/reopen obligation `B16CloseSite l p` from
    `CutState l .checkpoint` and `FileOrigin p pages₀`, keeping the model
    pathname `(reg s .rdi, 8)` in the fopen and fclose keep lists so both its
    read permission and bytes survive `malloc(1264)` and `free`. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Img Musl.Stdio Llama2c.Calls Mallocng

/-! ## Keep-list helpers including the model pathname -/

/-- `openKeep` extended with the checkpoint pathname word above main's frame. -/
def checkpointOpenKeep (c : Call) (path : Ptr) : List Range :=
  (path, 8) :: openKeep c 488

/-- `closeKeep` extended with the checkpoint pathname word above main's frame. -/
def checkpointCloseKeep (rsp path : Ptr) : List Range :=
  (path, 8) :: closeKeep rsp 488

theorem checkpointCloseKeep_sub_open {c : Call} {path : Ptr} :
    ∀ x ∈ checkpointCloseKeep c.rsp path, x ∈ checkpointOpenKeep c path := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (closeKeepOfOpen x hx)

theorem closeKeep_sub_checkpointCloseKeep {rsp path : Ptr} :
    ∀ x ∈ closeKeep rsp 488, x ∈ checkpointCloseKeep rsp path :=
  fun _ hx => List.mem_cons_of_mem _ hx

/-- `Fclose.Context` at the reader's b16 close with the pathname word kept. -/
abbrev checkpointFileContextWith (c : Call) (inode : FileId) (E : HeapEnv) (H : HeapState)
    (tp path : Ptr) : Fclose.Context :=
  ⟨c, .checkpoint, inode, E, H, tp, checkpointCloseKeep c.rsp path, 0, 0, Fclose.fp c⟩

/-- `CloseSite` with the `fclose` context fixed to `ctx w` for the argument
    registers `w`. `CloseSite.admit` only identifies `a.caller`; this form also
    fixes the remaining fields, as `ReaderFcloseContext` needs. -/
structure CloseSiteWith (l : Launch) (out : Fdopen.Out) (ctx : Regs → Fclose.Context) : Prop where
  size : Writable code out.store (word out.values 13) 8
  push : Writable code out.store (slot out.values) 8
  admits : ∀ w, FileArgs out.values w → (ctx w).caller = closeCall out w ∧ Fclose.Timer.Ready (ctx w) ∧
    ∀ closed rs, (Fclose.Timer.spec l.tid).post (ctx w) closed rs →
      Writable code closed.store (slot closed.values) 8 ∧
      ∀ args, OpenArgs closed.values args → RawOpenEntry l (rawCall closed.values args closed.store)

theorem CloseSiteWith.closeSite {l : Launch} {out : Fdopen.Out} {ctx : Regs → Fclose.Context}
    (h : CloseSiteWith l out ctx) : CloseSite l out :=
  ⟨h.size, h.push, fun w move => ⟨ctx w, h.admits w move⟩⟩

/-- The b16 close site with the canonical reader context
    `checkpointFileContextWith (closeCall out w) l.ports.model p.a.E p.J p.a.tp path`. -/
abbrev B16CloseContext (l : Launch) (p : FileMalloc l) (path : Ptr) : Prop :=
  ∀ {pages : ReadFileVector.Pages} {α : Type}
    {obs : KernelState → Decision → List α} {base prior : List α}
    {out : Fdopen.Out},
    ToldAt p pages 488 obs base prior out →
      CloseSiteWith l out (fun w => checkpointFileContextWith (closeCall out w) l.ports.model p.a.E p.J p.a.tp path)

theorem B16CloseContext.closeSite {l : Launch} {p : FileMalloc l} {path : Ptr}
    (h : B16CloseContext l p path) : B16CloseSite l p :=
  fun seen => (h seen).closeSite

/-! ## Uniqueness of the model file's backing-page map -/

theorem pages_eq_of_toldAt {l : Launch} {p : FileMalloc l} {pages₀ pages : ReadFileVector.Pages}
    {α : Type} {obs : KernelState → Decision → List α} {base prior : List α} {out : Fdopen.Out}
    (origin : FileOrigin p pages₀) (seen : ToldAt p pages 488 obs base prior out) :
    pages = pages₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, walk, _, _, _, _, _, _, _⟩ := seen
  obtain ⟨_, _, _, _, _, _, it, _, _, _, _⟩ := walk
  have h0 := origin.image.contents
  rw [origin.tree] at h0
  have h1 := it.state.image.contents
  rw [it.state.tree] at h1
  have eq := Option.some.inj (h1.symm.trans h0)
  cases eq
  rfl

/-! ## LookupFrame & descriptor-table preservation across the timer-aware reader -/

private structure TimerLookupFrame (m k : KernelData) : Prop where
  process : k.currentProcess? = m.currentProcess?
  cwd : k.currentFsContext? = m.currentFsContext?
  identities : k.hostFacts.fileIdentitiesMapped = m.hostFacts.fileIdentitiesMapped
  settings : k.hostFacts.settings = m.hostFacts.settings

namespace TimerLookupFrame

private theorem refl (m : KernelData) : TimerLookupFrame m m := ⟨rfl, rfl, rfl, rfl⟩

private theorem trans {a b c : KernelData} (h : TimerLookupFrame a b) (j : TimerLookupFrame b c) :
    TimerLookupFrame a c :=
  ⟨j.process.trans h.process, j.cwd.trans h.cwd, j.identities.trans h.identities,
    j.settings.trans h.settings⟩

private theorem kept {m k : KernelData} {ws} (fr : KeptBytes m k ws) : TimerLookupFrame m k := by
  obtain ⟨_, rfl⟩ := fr.eq
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem expired {m k : KernelData} (t : TimersExpired m k) : TimerLookupFrame m k := by
  induction t with
  | refl => exact refl _
  | expire _ _ _ _ _ ih => exact ⟨ih.process, ih.cwd, ih.identities, ih.settings⟩

private theorem phase {m k : KernelData} {t : Tid} (p : PhaseChanged m k t) (cur : m.current = some t) :
    TimerLookupFrame m k := by
  have proc := (Calls.phaseSame p cur).2.2
  obtain ⟨task, ph, found, _, _, rfl⟩ := p
  have old : m.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
  have now : (m.setTask t {task with phase := ph}).currentTask? = some {task with phase := ph} := by
    simp [KernelData.currentTask?, cur, task?_setTask]
  exact ⟨proc, by rw [KernelData.currentFsContext?, now, KernelData.currentFsContext?, old]; rfl,
    rfl, rfl⟩

private theorem heap {c o H depth request} (h : HeapPost c o H depth request) :
    TimerLookupFrame c.call.mem o.store := by
  have k := h.frame.kernel
  obtain ⟨t, ph, old, now⟩ := k.currentTask
  have fs := k.field_eq KernelData.fsContexts (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine ⟨k.currentProcess, ?_,
    k.field_eq (fun j => j.hostFacts.fileIdentitiesMapped) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl),
    k.field_eq (fun j => j.hostFacts.settings) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)⟩
  unfold KernelData.currentFsContext? KernelData.fsContext?
  rw [now, old, fs]; rfl

private theorem openReturned {k token ckpt tok v dst} (r : OpenEntry.Returned k token ckpt tok v dst) :
    TimerLookupFrame k dst := by
  rcases r with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem timerReply {a tid e raw m} (r : Fopen.TimerReply a tid e raw m) :
    TimerLookupFrame (Fopen.input a.caller) m := by
  obtain ⟨start, time, ph⟩ := r.before
  obtain ⟨k, ret, back⟩ := r.result
  exact (((expired time).trans (phase ph (ph.current.symm.trans r.current))).trans
    (openReturned ret)).trans (phase back ((Fopen.memory ret).1.trans r.current))

private theorem readFileTimer {a o rs} (p : ReadFile.timerSpec.post a o rs) (r : ReadFile.TimerReady a) :
    TimerLookupFrame a.caller.mem o.store := by
  obtain ⟨start, nominal, before, core, late, _⟩ := p
  obtain ⟨_, _, sbefore, _, tid, raw, out, m, v, file, _, cur, inc, _, _, _, _, data, back, actual⟩ := core
  have first := ((kept (ReadRequest.frame a.caller a.buf)).trans (expired before)).trans
    (phase inc (inc.current.symm.trans cur))
  have syscall : TimerLookupFrame sbefore.external out := by
    cases data with
    | error _ => exact refl _
    | copied _ _ _ _ _ fr _ _ => exact (kept fr).trans ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, stores, _⟩ := actual.writes r.scratch (ReadFile.Across.of_dataAfter before inc cur data back)
  exact (((first.trans syscall).trans (phase back (data.current.trans cur))).trans (kept stores)).trans
    (expired late)

private theorem freadHistory {c n m log} (past : Fread.Timer.History c n m log) :
    TimerLookupFrame c.mem m := by
  induction past with
  | start initial => exact kept initial.frame
  | next _ step _ ih =>
    obtain ⟨o, orient, _, _, child⟩ := step.oriented
    have cb := readFileTimer step.result step.ready
    rw [child.memory] at cb
    exact ((ih.trans (kept orient.frame)).trans (kept (KeptBytes.store ..))).trans cb

private theorem freadRegular {c o log} (post : Fread.Timer.regularSpec.post c o log) :
    TimerLookupFrame c.mem o.store := by
  obtain ⟨nominal, _, res, _, late, _⟩ := post
  refine (?_ : TimerLookupFrame c.mem nominal.store).trans (expired late)
  cases res with
  | full hist _ => exact freadHistory hist
  | sticky hist _ stopped _ =>
    obtain ⟨_, orient, _, store⟩ := stopped
    rw [store]; exact (freadHistory hist).trans (kept orient.frame)
  | stopped hist _ step _ store _ =>
    rw [store]
    obtain ⟨o', orient, _, _, child⟩ := step.oriented
    have cb := readFileTimer step.result step.ready
    rw [child.memory] at cb
    exact (((freadHistory hist).trans (kept orient.frame)).trans (kept (KeptBytes.store ..))).trans cb

private theorem seekTimer {a o rs} (p : Seek.Timer.Post a o rs) :
    TimerLookupFrame a.caller.mem o.store := by
  obtain ⟨_, _, _, sbefore, tid, args, start, before, inc, cur, _, _, _, _, _, _, _, resumed, back, late⟩ := p
  let d := (Seek.Timer.afterExpiry a.desc before).afterPhase inc cur
  have res : TimerLookupFrame sbefore.external (Seek.resulting d args.arg3) := by
    unfold Seek.resulting; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  exact ((((expired before).trans (phase inc cur)).trans res).trans
    (phase back ((Seek.resultingMemory d args.arg3).1.trans (inc.current.trans cur)))).trans
    (expired late)

private theorem fseekTimer {a o rs} (p : Fseek.Public.Timer.Post a o rs) :
    TimerLookupFrame a.caller.mem o.store := by
  obtain ⟨_, _, core, tail, _, _, _, inner, _, mid, child, post, late⟩ := p
  have outer : TimerLookupFrame a.caller.mem core.mem :=
    tail.memory ▸ kept (Fflush.pushFrame a.caller)
  have cb := seekTimer post
  change TimerLookupFrame inner.mem mid.store at cb
  rw [child.memory] at cb
  exact (((outer.trans (kept (Fseek.linkedFrame core))).trans cb).trans
    (kept ((KeptBytes.store mid.store (Fseek.fp core) (memLoad mid.store (Fseek.fp core) 32 &&& 4294967279)).trans
      (KeptBytes.store _ (Fseek.fp core + 8) (0 : BitVec 128))))).trans (expired late)

private theorem ftellTimer {a o rs} (p : Ftell.Public.Timer.Post a o rs) :
    TimerLookupFrame a.caller.mem o.store := by
  obtain ⟨_, _, core, tail, _, _, _, inner, _, mid, child, post, late⟩ := p
  have outer : TimerLookupFrame a.caller.mem core.mem :=
    tail.memory ▸ kept (Fflush.pushFrame a.caller)
  have cb := seekTimer post
  change TimerLookupFrame inner.mem mid.store at cb
  rw [child.memory] at cb
  exact (((outer.trans (kept (Ftell.linkedFrame core))).trans cb)).trans (expired late)

private theorem closeKernelFrame (m : KernelData) (t : Task) (fd : Nat) (id : OpenFileId)
    (nk : NoKvm m) : TimerLookupFrame m (closeKernel m t fd id) := by
  let before := m.modifyFileTable t.fileTable (·.erase fd)
  have safe : NoKvm before := ⟨nk.files, nk.vms⟩
  change TimerLookupFrame m (if before.openFileHeld id then before else releasedFileResources before id)
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [releasedFileResources, releaseDriver_noKvm safe id]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩

private theorem noKvmKept {m k : KernelData} {ws} (fr : KeptBytes m k ws) (nk : NoKvm m) :
    NoKvm k := by
  obtain ⟨_, rfl⟩ := fr.eq
  exact ⟨nk.files, nk.vms⟩

private theorem fcloseTimer {a tid o rs} (post : Fclose.Timer.Outcome a tid o rs) (nk : NoKvm a.caller.mem) :
    TimerLookupFrame a.caller.mem o.store := by
  obtain ⟨_, _, _, mid, _, _, _, inner, result, _, _, closed, hook, h, late, _, _, _, _⟩ := post
  obtain ⟨_, freeFrame⟩ := Fclose.releaseFrame hook
  obtain ⟨f, cb, flush, close, _, p⟩ := closed.calls
  obtain ⟨start, nominal, before, nominalPost, after_, eq⟩ := p
  obtain ⟨_, _, sbefore, _, id, _, k, next, _, cur, inc, _, _, _, effect, back, _, _, _, _, _, midStore, _, _⟩ := nominalPost
  have entry : TimerLookupFrame a.caller.mem cb.mem := by
    rw [close.mem]
    apply trans _ (kept (KeptBytes.store _ _ _))
    apply trans _ (kept ((Fflush.pushFrame f).trans (Fflush.clearFrame _ _)))
    rw [flush.mem]; exact kept ((Fflush.pushFrame a.caller).trans (KeptBytes.store _ _ _))
  have cbSafe : NoKvm cb.mem := by
    rw [close.mem]
    apply noKvmKept (KeptBytes.store _ _ _)
    apply noKvmKept ((Fflush.pushFrame f).trans (Fflush.clearFrame _ _))
    rw [flush.mem]; exact noKvmKept ((Fflush.pushFrame a.caller).trans (KeptBytes.store _ _ _)) nk
  have saved := entry.trans (kept (Close.spillFrame cb))
  have safe := inc.noKvm (expiredNoKvm before (noKvmKept (Close.spillFrame cb) cbSafe))
  have released : TimerLookupFrame sbefore.external k := by
    cases effect with
    | closed => exact closeKernelFrame _ _ _ _ safe
  have afterCur : k.current = some id := by
    cases effect with
    | closed => exact (closeKernel_releaseKept safe _ _ _).current.trans cur
  have toMid : TimerLookupFrame a.caller.mem mid.store := by
    rw [eq]
    have toNominal : TimerLookupFrame a.caller.mem nominal.store := by
      rw [midStore]
      exact (((((saved.trans (expired before)).trans (phase inc (inc.current.symm.trans cur))).trans
        released).trans (phase back afterCur)).trans
        (kept (KeptBytes.store next (cb.rsp - 16) (0x40ef27 : Ptr))))
    exact toNominal.trans (expired after_)
  exact ((toMid.trans (kept freeFrame)).trans (heap h)).trans (expired late)

end TimerLookupFrame

/-! ## Descriptor-table preservation from fopen return through ftell return -/

private theorem tableKept {m m' : KernelData} {ws} (h : KeptBytes m m' ws) :
    m'.currentFileTable? = m.currentFileTable? := by
  obtain ⟨_, rfl⟩ := h.eq; rfl

private theorem tableReadFileTimer {a o rs} (p : ReadFile.timerSpec.post a o rs)
    (r : ReadFile.TimerReady a) :
    o.store.currentFileTable? = a.caller.mem.currentFileTable? := by
  obtain ⟨start, nominal, before, core, late, _⟩ := p
  obtain ⟨_, _, sbefore, _, tid, raw, out, m, v, file, _, cur, inc, _, _, _, _, data, back, actual⟩ := core
  have h0 : (ReadRequest.prepared a.caller a.buf).currentFileTable? = a.caller.mem.currentFileTable? :=
    tableKept (ReadRequest.frame a.caller a.buf)
  have h1 : start.currentFileTable? = a.caller.mem.currentFileTable? :=
    (expiredSelection before).1.trans h0
  have h2 : sbefore.external.currentFileTable? = start.currentFileTable? :=
    Close.phase_table inc (inc.current.symm.trans cur)
  have h3 : out.currentFileTable? = sbefore.external.currentFileTable? := by
    cases data with
    | error _ => rfl
    | copied _ _ _ _ _ fr _ _ =>
      obtain ⟨_, eq⟩ := fr.eq
      change (KernelData.setOpenFileOffset _ _ _ _).currentFileTable? = _
      rw [eq]; rfl
  have h4 : m.currentFileTable? = out.currentFileTable? :=
    Close.phase_table back (data.current.trans cur)
  obtain ⟨_, stores, _⟩ := actual.writes r.scratch (ReadFile.Across.of_dataAfter before inc cur data back)
  exact (expiredSelection late).1.trans
    ((tableKept stores).trans (h4.trans (h3.trans (h2.trans h1))))

private theorem tableFreadHistory {c n m log} (past : Fread.Timer.History c n m log) :
    m.currentFileTable? = c.mem.currentFileTable? := by
  induction past with
  | start initial => exact tableKept initial.frame
  | next _ step _ ih =>
    obtain ⟨o, orient, _, _, child⟩ := step.oriented
    have cb := tableReadFileTimer step.result step.ready
    rw [child.memory] at cb
    exact cb.trans ((tableKept (KeptBytes.store ..)).trans ((tableKept orient.frame).trans ih))

private theorem tableFreadRegular {c o log} (post : Fread.Timer.regularSpec.post c o log) :
    o.store.currentFileTable? = c.mem.currentFileTable? := by
  obtain ⟨nominal, _, res, _, late, _⟩ := post
  apply (expiredSelection late).1.trans
  cases res with
  | full hist _ => exact tableFreadHistory hist
  | sticky hist _ stopped _ =>
    obtain ⟨_, orient, _, store⟩ := stopped
    rw [store]; exact (tableKept orient.frame).trans (tableFreadHistory hist)
  | stopped hist _ step _ store _ =>
    rw [store]
    obtain ⟨o', orient, _, _, child⟩ := step.oriented
    have cb := tableReadFileTimer step.result step.ready
    rw [child.memory] at cb
    exact cb.trans ((tableKept (KeptBytes.store ..)).trans ((tableKept orient.frame).trans (tableFreadHistory hist)))

private theorem tableSeekTimer {a o rs} (p : Seek.Timer.Post a o rs) :
    o.store.currentFileTable? = a.caller.mem.currentFileTable? := by
  obtain ⟨_, _, _, sbefore, tid, args, start, before, inc, cur, _, _, _, _, _, _, _, resumed, back, late⟩ := p
  let d := (Seek.Timer.afterExpiry a.desc before).afterPhase inc cur
  have hres : (Seek.resulting d args.arg3).currentFileTable? = sbefore.external.currentFileTable? := by
    unfold Seek.resulting; split <;> rfl
  exact (expiredSelection late).1.trans
    ((Close.phase_table back ((Seek.resultingMemory d args.arg3).1.trans (inc.current.trans cur))).trans
      (hres.trans ((Close.phase_table inc cur).trans (expiredSelection before).1)))

private theorem tableFseekTimer {a o rs} (p : Fseek.Public.Timer.Post a o rs) :
    o.store.currentFileTable? = a.caller.mem.currentFileTable? := by
  obtain ⟨_, _, core, tail, _, _, _, inner, _, mid, child, post, late⟩ := p
  have h0 : core.mem.currentFileTable? = a.caller.mem.currentFileTable? :=
    tail.memory ▸ tableKept (Fflush.pushFrame a.caller)
  have cb := tableSeekTimer post
  change mid.store.currentFileTable? = inner.mem.currentFileTable? at cb
  rw [child.memory] at cb
  exact (expiredSelection late).1.trans
    ((tableKept ((KeptBytes.store mid.store (Fseek.fp core) _).trans
      (KeptBytes.store _ (Fseek.fp core + 8) (0 : BitVec 128)))).trans
      (cb.trans ((tableKept (Fseek.linkedFrame core)).trans h0)))

private theorem tableFtellTimer {a o rs} (p : Ftell.Public.Timer.Post a o rs) :
    o.store.currentFileTable? = a.caller.mem.currentFileTable? := by
  obtain ⟨_, _, core, tail, _, _, _, inner, _, mid, child, post, late⟩ := p
  have h0 : core.mem.currentFileTable? = a.caller.mem.currentFileTable? :=
    tail.memory ▸ tableKept (Fflush.pushFrame a.caller)
  have cb := tableSeekTimer post
  change mid.store.currentFileTable? = inner.mem.currentFileTable? at cb
  rw [child.memory] at cb
  exact (expiredSelection late).1.trans
    (cb.trans ((tableKept (Ftell.linkedFrame core)).trans h0))

private theorem tableHeaderReads {α : Type} {obs : KernelState → Decision → List α}
    {first acc above initial id pages body pos c log}
    (walk : HeaderReads obs first acc above initial id pages body pos c log) :
    c.mem.currentFileTable? = first.mem.currentFileTable? ∧
    TimerLookupFrame first.mem c.mem := by
  induction walk with
  | start => exact ⟨rfl, .refl _⟩
  | read _ _ post _ _ push ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, mem⟩ := push
    have pushTab : _ = _ := mem ▸ tableKept (KeptBytes.store ..)
    have pushLk : TimerLookupFrame _ _ := mem ▸ TimerLookupFrame.kept (KeptBytes.store ..)
    exact ⟨pushTab.trans ((tableFreadRegular post).trans ih.1),
      ih.2.trans ((TimerLookupFrame.freadRegular post).trans pushLk)⟩

private theorem toldAtTableAndLookup {l : Launch} {p : FileMalloc l} {pages : ReadFileVector.Pages}
    {α : Type} {obs : KernelState → Decision → List α} {base prior : List α} {out : Fdopen.Out}
    (seen : ToldAt p pages 488 obs base prior out)
    {tab : FileTable} (tabStart : p.a.caller.mem.currentFileTable? = some tab) :
    (∃ entry : DescriptorEntry, out.store.currentFileTable? = some (tab.insert 3 entry)) ∧
    TimerLookupFrame p.a.caller.mem out.store := by
  obtain ⟨n, o, r, first, tell, _, _, opened, nz, firstCall, walk, _, _, _, _, _, told, _⟩ := seen
  obtain ⟨_, d, group, _, _, reads, _, _, fread, route, _⟩ := walk
  obtain ⟨w, args, seek, mid, _, _, _, _, callee, _, sought, _, tcallee⟩ := route
  have spills := StackWords.save_kept p.a.caller (OpenEntry.requestSpills p.a.caller) p.a.caller.mem
  have tabInput : (Fopen.input p.a.caller).currentFileTable? = some tab :=
    (tableKept spills).trans tabStart
  obtain ⟨start, time, phase⟩ := p.opened.before
  have tabPre : p.e.1.external.currentFileTable? = some tab :=
    (Close.phase_table phase (phase.current.symm.trans p.opened.current)).trans
      ((expiredSelection time).1.trans tabInput)
  obtain ⟨k, resp, back⟩ := p.opened.result
  rw [p.header] at resp
  have hResp : ∃ task, p.e.1.external.currentTask? = some task ∧
      k = p.e.1.external.installOpenFile task.fileTable 3 (OpenLookup.releaseFile p.a.checkpoint) false := by
    rcases resp with ⟨err, h3, _⟩ | ⟨_, _, _, task, ct, hk⟩
    · change (3 : Ptr) = err.val.result at h3
      have bad : Musl.ErrorResult (3 : Ptr) := h3 ▸ Musl.errorResult_result err
      exact absurd bad (by decide)
    · exact ⟨task, ct, hk⟩
  obtain ⟨task, ct, hk⟩ := hResp
  have tabK : k.currentFileTable? = some (tab.insert 3 ⟨p.e.1.external.freshOpenFile, false⟩) := by
    rw [hk]
    exact OpenLookup.installedTable ct tabPre 3 p.a.checkpoint
  have curK : k.current = some l.tid := by
    rw [hk]; exact p.opened.current
  have tabOpened : p.openedStore.currentFileTable? = some (tab.insert 3 ⟨p.e.1.external.freshOpenFile, false⟩) :=
    (Close.phase_table back curK).trans tabK
  have tabCallMem : (OpenEntry.callMem p.inner true).currentFileTable? =
      some (tab.insert 3 ⟨p.e.1.external.freshOpenFile, false⟩) :=
    (tableKept (Fdopen.prefixFrame p.inner)).trans ((tableKept p.child.frame).trans tabOpened)
  have tabMid : p.mid.store.currentFileTable? = some (tab.insert 3 ⟨p.e.1.external.freshOpenFile, false⟩) :=
    p.heap.frame.currentFileTable.trans tabCallMem
  obtain ⟨_, initFrame, _⟩ := (opened.finished nz).frame
  have tabO : o.store.currentFileTable? = some (tab.insert 3 ⟨p.e.1.external.freshOpenFile, false⟩) :=
    (expiredSelection (opened.times nz)).1.trans ((tableKept initFrame).trans tabMid)
  have lkToO : TimerLookupFrame p.a.caller.mem o.store := by
    have lkSpill := TimerLookupFrame.kept spills
    have lkOpen := TimerLookupFrame.timerReply p.opened
    have lkChild := (TimerLookupFrame.kept p.child.frame).trans (TimerLookupFrame.kept (Fdopen.prefixFrame p.inner))
    have lkHeap := TimerLookupFrame.heap p.heap
    have lkInit := TimerLookupFrame.kept initFrame
    have lkTime := TimerLookupFrame.expired (opened.times nz)
    exact ((((lkSpill.trans lkOpen).trans lkChild).trans lkHeap).trans lkInit).trans lkTime
  obtain ⟨_, _, _, mFirst⟩ := firstCall
  have tabFirst : first.mem.currentFileTable? = o.store.currentFileTable? :=
    mFirst ▸ tableKept (KeptBytes.store ..)
  have lkFirst : TimerLookupFrame o.store first.mem :=
    mFirst ▸ TimerLookupFrame.kept (KeptBytes.store ..)
  obtain ⟨tabReads, lkReads⟩ := tableHeaderReads reads
  have tabGroup : group.store.currentFileTable? = d.mem.currentFileTable? :=
    tableFreadRegular fread
  have lkGroup : TimerLookupFrame d.mem group.store :=
    TimerLookupFrame.freadRegular fread
  have tabSeekIn : seek.caller.mem.currentFileTable? = group.store.currentFileTable? :=
    callee ▸ tableKept (seekFrame w args group.store)
  have lkSeekIn : TimerLookupFrame group.store seek.caller.mem :=
    callee ▸ TimerLookupFrame.kept (seekFrame w args group.store)
  have tabMidSeek : mid.store.currentFileTable? = seek.caller.mem.currentFileTable? :=
    tableFseekTimer sought.1
  have lkMidSeek : TimerLookupFrame seek.caller.mem mid.store :=
    TimerLookupFrame.fseekTimer sought.1
  have tabTellIn : tell.caller.mem.currentFileTable? = mid.store.currentFileTable? :=
    tcallee ▸ tableKept (KeptBytes.store ..)
  have lkTellIn : TimerLookupFrame mid.store tell.caller.mem :=
    tcallee ▸ TimerLookupFrame.kept (KeptBytes.store ..)
  have tabOut : out.store.currentFileTable? = tell.caller.mem.currentFileTable? :=
    tableFtellTimer told.1
  have lkOut : TimerLookupFrame tell.caller.mem out.store :=
    TimerLookupFrame.ftellTimer told.1
  refine ⟨⟨⟨p.e.1.external.freshOpenFile, false⟩,
    tabOut.trans (tabTellIn.trans (tabMidSeek.trans (tabSeekIn.trans
      (tabGroup.trans (tabReads.trans (tabFirst.trans tabO))))))⟩,
    ((((((lkToO.trans lkFirst).trans lkReads).trans lkGroup).trans lkSeekIn).trans lkMidSeek).trans lkTellIn).trans lkOut⟩

/-! ## Pathname reconstruction from load + Readable + HeapSys -/

private theorem readValue {sp : AddressSpace} {b : BackingStore} {x byte}
    (h : sp.readByte? b .read x = some byte) : Memory.byte sp b x = byte := by
  unfold AddressSpace.readByte? at h
  unfold Memory.byte Memory.location
  cases hit : sp.resolve x with
  | none => simp [hit] at h
  | some cell =>
    obtain ⟨mp, pg, off⟩ := cell
    simp only [hit, Option.map_some] at h ⊢
    change (if mp.permissions.allows .read then some (b.read pg off) else none) = some byte at h
    split at h
    · exact Option.some.inj h
    · contradiction

private theorem readAtByte {k : KernelData} {p n} (r : Readable k p n) {i : Nat} (hi : i < n) :
    (Memory.space k).readByte? k.backing .read (p.toNat + i) =
      some (Memory.byte (Memory.space k) k.backing (p.toNat + i)) := by
  obtain ⟨mp, mapping, allowed⟩ := r.2 i hi
  obtain ⟨pg, bk⟩ := Memory.backed_of_page_permissions allowed
  have perm : mp.permissions.allows .read = true := by
    cases mp with
    | mk b perm kind grows state =>
      obtain ⟨rd, wr, ex⟩ := perm
      cases kind <;> cases state <;> cases rd <;> cases wr <;>
        simp_all [AddressSpace.Mapping.pagePermissions, AddressSpace.Permissions.allows, Machine.Platform.access]
  simp [AddressSpace.readByte?, Memory.byte, Memory.location, AddressSpace.resolve, mapping, bk, perm]

private theorem pathWordOfLoad {m k : KernelData} {p : Ptr}
    (old : OpenLookup.PathWord (Memory.space m) m.backing p false)
    (load : memLoad k p 64 = memLoad m p 64) (read : Readable k p 8) (sys : HeapSys k) :
    OpenLookup.PathWord (Memory.space k) k.backing p false := by
  have held (i : Nat) (hi : i < 8) : (Memory.space k).readByte? k.backing .read (p.toNat + i) =
      some (Memory.byte (Memory.space m) m.backing (p.toNat + i)) := by
    have eq := memByte_of_memLoad_eq load i (by omega)
    have addr := toNat_add_ofNat read.1 hi
    have limit : (p + BitVec.ofNat 64 i).toNat < Memory.userLimit := by
      rw [addr]; have := read.1; omega
    rw [memByte_kernel _ _ limit, memByte_kernel _ _ limit, addr] at eq
    exact (readAtByte read hi).trans (congrArg some eq)
  exact ⟨old.low,
    by simpa using (held 0 (by decide)).trans (congrArg some (by simpa using readValue old.slash)),
    (held 1 (by decide)).trans (congrArg some (readValue old.name)),
    (held 2 (by decide)).trans (congrArg some (readValue old.nul)),
    accessiblePrefix_of_accessible k p 8 .Memory_Read (.inl rfl) read.2 read.1 sys.allocated.mapped⟩

/-! ## Code-mapping preservation across heap calls and reader states -/

private theorem codeMappedAfterHeap {c o H' depth request}
    (post : HeapPost c o H' depth request) (entryWF : HeapWF c.E c.H)
    (codeEq : c.E.code = Img.code) (instr : ∀ x ∈ c.E.code, FileHeap.Foreign c.E x.1 1)
    (before : ∀ x ∈ Img.code, (Memory.space c.call.mem).mappingAt? x.1.toNat ≠ none) :
    ∀ x ∈ Img.code, (Memory.space o.store).mappingAt? x.1.toNat ≠ none := by
  intro x hx
  have fx : FileHeap.Foreign c.E x.1 1 := instr x (codeEq ▸ hx)
  obtain ⟨y, hy, lo, hi⟩ := fx
  have off : OffHeap c.H H' x.1.toNat := by
    intro r hr inside
    have disj : NumDisjoint r.range y :=
      (List.mem_append.mp hr).elim (fun h => entryWF.regionsForeign r h y hy)
        (fun h => post.inv.1.regionsForeign r h y hy)
    rcases disj with h1 | h2
    · exact absurd inside.2 (Nat.not_lt.mpr (Nat.le_trans h1 lo))
    · have : r.base.toNat ≥ x.1.toNat + 1 := Nat.le_trans hi h2
      omega
  rw [post.mappingAt_of_offHeap off]
  exact before x hx

/-! ## Generalized keep-list HeapHere, CloseEntry, and release across `checkpointCloseKeep` -/

private theorem regionGap {E H} {x : Range} (wf : HeapWF E H) (foreign : FileHeap.Foreign E x.1 x.2) :
    ∀ r ∈ H.regions, NumDisjoint r.range x := by
  obtain ⟨y, hy, lo, hi⟩ := foreign
  exact fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩ (wf.regionsForeign r hr _ hy)

private theorem heapWindowOff {E H tp rsp above m} (wf : HeapWF E H)
    (l : StdioLayout E tp rsp 2208 above) (w : Window m rsp 2208 above) :
    OffHeapRange H (windowRange rsp 2208 above) := by
  have b := l.stackBase
  have end_ : ∀ f ∈ rodataFields ++ globalFields, f.addr.toNat + f.width ≤ 0x419000 := by decide +kernel
  refine ⟨w.read.1, regionGap wf l.stackForeign, ?_, ?_⟩
  · left; change ctxAddr.toNat + ctxSize ≤ (rsp - BitVec.ofNat 64 2208).toNat
    rw [w.base]; exact Nat.le_trans (by decide) b
  · intro f hf; left
    change f.addr.toNat + f.width ≤ (rsp - BitVec.ofNat 64 2208).toNat
    rw [w.base]; exact Nat.le_trans (end_ f hf) b

private theorem heapAtFileMallocWith {a : Fopen.Context} {above H' inner args} {m o : Fdopen.Out}
    {keep' : List Range}
    (l : StdioLayout a.E a.tp a.caller.rsp 2208 above)
    (old : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp 1120 above)
    (w : Window m.store a.caller.rsp 2208 above)
    (A : Fdopen.Allocation (a.wrap inner) args m H')
    (finished : Fdopen.Finished (a.wrap inner) m H' o)
    (sub : ∀ x ∈ keep', x ∈ a.keep) :
    HeapHere a.E H' a.tp keep' m.store a.caller.rsp 2208 above := by
  let wf := A.heap.inv.1
  have foreignTP : FileHeap.Foreign a.E a.tp 8 := ⟨_, l.dataSeg, by rw [l.tpEq]; decide, by rw [l.tpEq]; decide⟩
  have foreignErr : FileHeap.Foreign a.E (errnoAddr a.tp) 4 := ⟨_, l.dataSeg, by rw [l.tpEq]; decide, by rw [l.tpEq]; decide⟩
  have tp := old.tpOff
  have err := old.errnoOff
  have init := initOfAlloc A.heap.inv finished.owned
  refine ⟨w, A.heap.inv, A.heap.sys, A.heap.errno, ?_, heapWindowOff wf l w,
    ⟨tp.low, regionGap wf foreignTP, tp.ctx, tp.statics⟩,
    ⟨err.low, regionGap wf foreignErr, err.ctx, err.statics⟩,
    fun z => (init z).elim,
    fun x hx => ⟨(A.heap.keepAfterAtLeastOne x (sub x hx)).1, (old.keepOff x (sub x hx)).2⟩,
    fun x hx => (A.heap.keepAfterAtLeastOne x (sub x hx)).2⟩
  rw [l.tpEq]; exact ⟨by decide, .inl (Nat.le_trans (by decide : (0x418078 : Ptr).toNat + 8 ≤ 0x419000) l.stackBase)⟩

private theorem heapAfterFileInitWith {a : Fopen.Context} {above H' m o inner args} {keep' : List Range}
    (l : StdioLayout a.E a.tp a.caller.rsp 2208 above)
    (top : 8 ≤ above) (empty : a.old = 0) (sp : inner.rsp = a.caller.rsp - 48)
    (A : Fdopen.Allocation (a.wrap inner) args m H')
    (finished : Fdopen.Finished (a.wrap inner) m H' o)
    (h : HeapHere a.E H' a.tp keep' m.store a.caller.rsp 2208 above) :
    HeapHere a.E H' a.tp keep' o.store a.caller.rsp 2208 above := by
  let ptr := word o.values 0
  have owner : (ptr, allocationBytes) ∈ H'.allocs := finished.owned
  have entire := (FileHeap.allocationAccess h.inv owner).1.1
  have tpGap : NumDisjoint (a.tp, 8) (ptr, allocationBytes) := (alloc_foreign h.inv owner
    (show FileHeap.Foreign a.E a.tp 8 from ⟨_, l.dataSeg, by rw [l.tpEq]; decide, by rw [l.tpEq]; decide⟩)).symm
  have safeField (off n : Nat) (lo : off < 1264) (hi : off + n ≤ 1264) :
      HeapSafe H' a.tp (ptr + BitVec.ofNat 64 off, n) := by
    have addr := toNat_add_ofNat entire (i := off) lo
    have sub : Within (ptr + BitVec.ofNat 64 off, n) (ptr, allocationBytes) := by
      change ptr.toNat ≤ (ptr + BitVec.ofNat 64 off).toNat ∧ (ptr + BitVec.ofNat 64 off).toNat + n ≤ ptr.toNat + 1264
      rw [addr]; omega
    exact allocSafe h.inv owner sub (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub tpGap)
      (Nat.le_trans sub.2 entire)
  have msp := A.heap.returns.2.1
  have atCall : ((a.wrap inner).heap args).call.rsp = Fdopen.childSlot inner := A.live.stack
  have initSP : word m.values 4 = a.caller.rsp - 88 := by
    rw [msp, atCall]
    change inner.rsp - 48 + 8 = a.caller.rsp - 88; rw [sp]; bv_omega
  have stack (k : Nat) (hk : k ≤ 2208) : HeapSafe H' a.tp (a.caller.rsp - BitVec.ofNat 64 k, 8) :=
    h.windowSafe ⟨k, hk, by dsimp; omega, rfl⟩
  have childSlot : Fdopen.childSlot inner = a.caller.rsp - 96 := by
    change inner.rsp - 48 = _; rw [sp]; bv_omega
  obtain ⟨ws, frame, allowed⟩ := finished.frame
  apply h.keptSafe (initOfAlloc h.inv owner) frame
  intro x hx
  rcases allowed x hx with (rfl | ⟨j, rfl⟩) | inserted
  · simpa using safeField 0 232 (by decide) (by decide)
  · have eq : StackWords.slot ⟨m.values, m.store⟩ j = a.caller.rsp - BitVec.ofNat 64 (88 + 8 * j.val) := by
      unfold StackWords.slot Call.rsp; rw [initSP, BitVec.sub_sub, BitVec.ofNat_add]; rfl
    rw [eq]; exact stack _ (by have := j.isLt; omega)
  · change x ∈ Fdopen.insertRanges inner ptr a.old at inserted
    simp only [Fdopen.insertRanges, empty, ite_true, List.append_nil, List.mem_cons, List.not_mem_nil, or_false, childSlot] at inserted
    rcases inserted with rfl | rfl | rfl | rfl | rfl | rfl
    · exact stack 96 (by decide)
    · rw [show a.caller.rsp - 96 - 8 = a.caller.rsp - 104 by bv_omega]; exact stack 104 (by decide)
    · rw [show a.caller.rsp - 96 - 16 = a.caller.rsp - 112 by bv_omega]; exact stack 112 (by decide)
    · rw [show a.caller.rsp - 96 - 32 = a.caller.rsp - 128 by bv_omega]; exact stack 128 (by decide)
    · exact l.headSafe h.inv
    · exact safeField 112 8 (by decide) (by decide)

private theorem retimeHereWith {E H tp keep k m rsp below above} (h : HeapHere E H tp keep k rsp below above)
    (elapsed : TimersExpired k m) : HeapHere E H tp keep m rsp below above := by
  induction elapsed with
  | refl => exact h
  | expire tm found kind armed _ ih =>
    exact ih (h.same ⟨rfl, rfl, rfl⟩ (h.sys.expiredKernel tm found kind armed).ready rfl)

private theorem headerHeapWith {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    {keep' : List Range}
    (entry : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (sub : ∀ x ∈ keep', x ∈ p.a.keep)
    {n o r first} (opened : p.openResult n o r) (nonzero : word o.values 0 ≠ 0) (atFirst : First o first)
    {α : Type} {obs : KernelState → Decision → List α} {base pos c log}
    (walk : HeaderReads obs first base 488 l.initial l.ports.model pages l.body pos c log) :
    HeapHere p.a.E p.J p.a.tp keep' c.mem c.rsp 2208 488 ∧
      word c.args 53 = p.a.tp ∧ (Fread.fp c, allocationBytes) ∈ p.J.allocs := by
  have finished := opened.finished nonzero
  have alloc := p.allocation
  have geo := origin.layout
  have wi := windowAfter alloc.heap p.ready.start geo.codeEq geo.instructions origin.window.window geo.stackForeign
  have near := heapAtFileMallocWith geo entry wi alloc finished sub
  have installed := heapAfterFileInitWith geo (by decide : 8 ≤ 488) origin.empty p.child.sp alloc finished near
  have heap := retimeHereWith installed (opened.times nonzero)
  have sp : slot o.values = p.a.caller.rsp := by unfold slot; rw [opened.post.1.2.1]; bv_omega
  have fs := (congrArg Prod.fst opened.post.1.2.2.2.2.2.2.2.2).trans origin.fs
  obtain ⟨w, test, move, m⟩ := atFirst
  have top : slot w = p.a.caller.rsp := (congrArg (fun v : Value => v.get 64 - 8) (test.get 4 (by decide) (by decide))).trans sp
  have owned : (Fread.fp first, allocationBytes) ∈ p.J.allocs := by
    change (word first.args 1, allocationBytes) ∈ p.J.allocs
    rw [move.2.2.2.1, show word w 0 = word o.values 0 from congrArg (Value.get 64) (test.get 0 (by decide) (by decide)), opened.same]
    exact finished.owned
  have fr : KeptBytes o.store first.mem [(slot w, 8)] := m ▸ KeptBytes.store ..
  apply walk.heap _ _ owned
  · rw [show first.rsp = p.a.caller.rsp from move.2.2.2.2.2.1.trans top]
    apply heap.keptSafe (initOfAlloc heap.inv owned) fr
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    rw [top]; exact heap.windowSafe ⟨0, by decide, (by decide : 8 ≤ 0 + 488), by simp⟩
  · exact (congrArg (Value.get 64) ((move.2.2.2.2.2.2.get 53 (by decide) (by decide)).trans (test.get 53 (by decide) (by decide)))).trans fs

private theorem headerListWith {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    (entry : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (sub : ∀ x ∈ closeKeep p.a.caller.rsp 488, x ∈ p.a.keep)
    {n o r first} (opened : p.openResult n o r) (nz : word o.values 0 ≠ 0) (first_ : First o first)
    {α : Type} {obs : KernelState → Decision → List α} {base pos c log}
    (walk : HeaderReads obs first base 488 l.initial l.ports.model pages l.body pos c log) :
    ListWords c.mem ∧ Linked c.mem 0 (memLoad c.mem ListAdd.head 64) [⟨Fread.fp c, .checkpoint⟩] := by
  induction walk with
  | start => exact ⟨origin.magicLocks opened nz first_, origin.magicLinks opened nz first_⟩
  | @read c prior pos out rs d nextPos pc past it post _ _ push ih =>
    obtain ⟨heap, fs, _⟩ := headerHeapWith origin entry sub opened nz first_ past
    have ep : Musl.errnoSlotOf c.args c.mem = 0x4180ac := by
      change memLoad c.mem (word c.args 53) 64 + 52 = _
      rw [fs, heap.errno.2.1, origin.layout.tpEq]; rfl
    obtain ⟨_, _, fp⟩ := push.space it post
    obtain ⟨w, _, _, _, _, _, _, regs, _, _, mem⟩ := push
    rw [fp, mem]
    exact ⟨ih.1.afterItem (pc := pc) it post regs ep, it.linksAtPush ep post regs pc ih.1.head.1 ih.2⟩

private theorem groupSafeWith {E H tp keep m sp top} (h : HeapHere E H tp keep m sp 2208 top)
    (tpAt : tp = 0x418078) (data : (0x416fa0, 0x1220) ∈ E.foreign) : HeapSafe H tp (0x417324, 4) := by
  have off : OffHeapRange H ((0x417324 : Ptr), 4) := by
    refine ⟨by decide, ?_, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide +kernel⟩
    intro r hr
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
      (by unfold Within; decide : Within ((0x417324 : Ptr), 4) (0x416fa0, 0x1220)) (h.inv.1.regionsForeign r hr _ data)
  exact ⟨off.low, fun _ hf => fieldApart h.inv.1.layout off hf, by rw [tpAt]; unfold NumDisjoint; decide⟩

private structure ToldHeapWith {l} (p : FileMalloc l) (keep' : List Range) (out : Fdopen.Out) : Prop where
  sp : slot out.values = p.a.caller.rsp
  here : HeapHere p.a.E p.J p.a.tp keep' out.store (slot out.values) 2208 488
  owned : (word out.values 3, allocationBytes) ∈ p.J.allocs
  fs : word out.values 53 = p.a.tp
  df : out.values[22].get 1 = 0
  size : word out.values 0 = Mmap.lengthWord

set_option maxRecDepth 16000 in
private theorem toldHeapWith {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    {keep' : List Range}
    (entry : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (sub : ∀ x ∈ keep', x ∈ p.a.keep)
    {α : Type} {obs : KernelState → Decision → List α} {base log out}
    (seen : ToldAt p pages 488 obs base log out) : ToldHeapWith p keep' out := by
  obtain ⟨n, o, r, first, tell, _, rt, opened, nz, firstCall, walk, rtell, _, offset, _, empty, told, _⟩ := seen
  obtain ⟨prior, d, group, rg, rs, reads, it, _, fread, route, _⟩ := walk
  obtain ⟨w, args, seek, mid, tArgs, test, _, move, callee, seekReady, sought, callTell, tcallee⟩ := route
  obtain ⟨h, fs, owned⟩ := headerHeapWith origin entry sub opened nz firstCall reads
  have abi := (TimerItem.returnedABI fread).1
  have regs := HeaderRegs.tests test (changed := []) (fun _ _ => rfl) (by decide)
  have top := (it.returnSlot fread regs).1
  have hs := it.heapAtReturn fread h fs owned
  have init := initOfAlloc h.inv owned
  have callSp : seek.caller.rsp = d.rsp := callee ▸ move.2.2.2.1.trans top
  have fp : Fseek.fp seek.caller = Fread.fp d := callee ▸ move.1.trans (regs.file.trans (abi.2.2.1.trans it.rbx))
  have heap : HeapHere p.a.E p.J p.a.tp keep' seek.caller.mem seek.caller.rsp 2208 488 := by
    rw [callSp, callee]
    apply hs.keptSafe init (seekFrame w args group.store)
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact groupSafeWith hs origin.layout.tpEq origin.layout.dataSeg
    · obtain rfl := List.mem_singleton.mp hr
      rw [top]; exact hs.windowSafe ⟨0, by decide, (by decide : 8 ≤ 0 + 488), by simp⟩
  have fpOwn := fp ▸ owned
  have soughtHeap := TimerReader.fseekHeap seekReady sought.1 heap fpOwn (origin.layout.tpFile heap.inv fpOwn)
  have midSlot : slot mid.values = seek.caller.rsp := by unfold slot; rw [sought.1.1.2.1]; bv_omega
  have tellSp : tell.caller.rsp = seek.caller.rsp := tcallee ▸ callTell.2.1.trans midSlot
  have rbx : word seek.caller.args 3 = Fseek.fp seek.caller := callee ▸
    (congrArg (Value.get 64) (move.2.2.2.2.get 3 (by decide) (by decide))).trans move.1.symm
  have tellFp : Ftell.fp tell.caller = Fseek.fp seek.caller := tcallee ▸ callTell.1.trans (sought.1.1.2.2.1.trans rbx)
  have heap' : HeapHere p.a.E p.J p.a.tp keep' tell.caller.mem tell.caller.rsp 2208 488 := by
    rw [tellSp, tcallee]
    apply soughtHeap.keptSafe init (KeptBytes.store mid.store (slot mid.values) (0x402077 : Ptr))
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    rw [midSlot]; exact soughtHeap.windowSafe ⟨0, by decide, (by decide : 8 ≤ 0 + 488), by simp⟩
  have finalHeap := TimerReader.ftellHeap rtell told.1 heap' (tellFp ▸ fpOwn)
  have outSp : slot out.values = tell.caller.rsp := by unfold slot; rw [told.1.1.2.1]; bv_omega
  have tellBx : word tell.caller.args 3 = Ftell.fp tell.caller := tcallee ▸
    (congrArg (Value.get 64) (callTell.2.2.get 3 (by decide) (by decide))).trans callTell.1.symm
  have firstSp : first.rsp = p.a.caller.rsp := by
    obtain ⟨w, tst, mv, _⟩ := firstCall
    have t := mv.2.2.2.2.2.1
    change first.rsp = word w 4 - 8 at t
    rw [t, show word w 4 = word o.values 4 from congrArg (Value.get 64) (tst.get 4 (by decide) (by decide)), opened.post.1.2.1]
    bv_omega
  have seekFs : word seek.caller.args 53 = p.a.tp := callee ▸
    (congrArg (Value.get 64) (move.2.2.2.2.get 53 (by decide) (by decide))).trans
      (regs.fs.trans ((congrArg Prod.fst abi.2.2.2.2.2.2.2.2).trans fs))
  have tellFs : word tell.caller.args 53 = p.a.tp := tcallee ▸
    (congrArg (Value.get 64) (callTell.2.2.get 53 (by decide) (by decide))).trans
      ((congrArg Prod.fst sought.1.1.2.2.2.2.2.2.2.2).trans seekFs)
  have seekDf : seek.caller.args[22].get 1 = 0 := by
    rw [callee]
    exact (congrArg (Value.get 1) ((move.2.2.2.2.get 22 (by decide) (by decide)).trans regs.df)).trans
      (TimerItem.returnedABI fread).2
  have tellDf : tell.caller.args[22].get 1 = 0 := tcallee ▸
    (congrArg (Value.get 1) ((callTell.2.2.get 22 (by decide) (by decide)).trans sought.2)).trans seekDf
  refine ⟨outSp.trans (tellSp.trans (callSp.trans (reads.space.2.1.trans firstSp))), outSp ▸ finalHeap,
    (told.1.1.2.2.1.trans (tellBx.trans (tellFp.trans fp))) ▸ owned,
    (congrArg Prod.fst told.1.1.2.2.2.2.2.2.2.2).trans tellFs, (congrArg (Value.get 1) told.2).trans tellDf, ?_⟩
  change word out.values 0 = BitVec.ofNat 64 Spec.Llama2c.ckptLen
  rw [told.1.2.1, Ftell.logical, ite_eq_left empty, offset]
  have header : Spec.Llama2c.header.length = Spec.Llama2c.hdrLen := by decide +kernel
  have body : l.body.length = Spec.Llama2c.bodyLen := l.ok.bodyOk
  simp [Spec.Llama2c.ckptBytes, Spec.Llama2c.ckptLen, body, header]

set_option maxRecDepth 16000 in
private theorem toldListWith {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    (entry : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (sub : ∀ x ∈ closeKeep p.a.caller.rsp 488, x ∈ p.a.keep)
    {α : Type} {obs : KernelState → Decision → List α} {base log out}
    (seen : ToldAt p pages 488 obs base log out) :
    SingleFileList out.store (word out.values 3) ∧ ListGeometry out.store (word out.values 3) (slot out.values) := by
  obtain ⟨n, o, r, first, tell, _, rt, opened, nz, atFirst, walk, rtell, _, _, _, _, told, _⟩ := seen
  obtain ⟨_, d, group, _, _, reads, it, _, fread, route, _⟩ := walk
  obtain ⟨w, args, seek, mid, tArgs, test, _, move, callee, ready, sought, callTell, tcallee⟩ := route
  obtain ⟨heap, fs, _⟩ := headerHeapWith origin entry sub opened nz atFirst reads
  have ep : Musl.errnoSlotOf d.args d.mem = 0x4180ac := by
    change memLoad d.mem (word d.args 53) 64 + 52 = _
    rw [fs, heap.errno.2.1, origin.layout.tpEq]; rfl
  have header : SingleFileList d.mem (Fread.fp d) :=
    headerListWith origin entry sub opened nz atFirst reads
  have links := SingleFileList.fread (h := header) it fread ep
  have room := (ListGeometry.item it).view (it.returnedState fread).view
  have regs := HeaderRegs.tests test (changed := []) (fun _ _ => rfl) (by decide)
  have top := (it.returnSlot fread regs).1
  have sp : seek.caller.rsp = d.rsp := callee ▸ move.2.2.2.1.trans top
  have file : Fseek.fp seek.caller = Fread.fp d := callee ▸
    move.1.trans (regs.file.trans ((TimerItem.returnedABI fread).1.2.2.1.trans it.rbx))
  let pushed := seekFrame w args group.store
  have slotIn : Within (d.rsp, 8) (windowRange d.rsp 2208 488) :=
    HeapHere.within room.window ⟨0, by decide, (by decide : 8 ≤ 0 + 488), by simp⟩
  have seekList : SingleFileList seek.caller.mem (Fseek.fp seek.caller) := by
    rw [file, callee]
    apply links.stores room pushed
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr rfl
    · obtain rfl := List.mem_singleton.mp hx; exact .inl (top ▸ slotIn)
  have seekRoom : ListGeometry seek.caller.mem (Fseek.fp seek.caller) seek.caller.rsp := by
    rw [file, sp, callee]; exact room.view pushed.space
  have afterSeek := seekList.seek ready sought.1 seekRoom
  have atSeek := seekRoom.view (TimerReader.seekOffset ready sought.1).view
  have midSlot : slot mid.values = seek.caller.rsp := by unfold slot; rw [sought.1.1.2.1]; bv_omega
  have tellSp : tell.caller.rsp = seek.caller.rsp := tcallee ▸ callTell.2.1.trans midSlot
  have rbx : word seek.caller.args 3 = Fseek.fp seek.caller := callee ▸
    (congrArg (Value.get 64) (move.2.2.2.2.get 3 (by decide) (by decide))).trans move.1.symm
  have ptr : Ftell.fp tell.caller = Fseek.fp seek.caller := tcallee ▸ callTell.1.trans (sought.1.1.2.2.1.trans rbx)
  let push := KeptBytes.store mid.store (slot mid.values) (0x402077 : Ptr)
  have atTell : ListGeometry tell.caller.mem (Ftell.fp tell.caller) tell.caller.rsp := by
    rw [ptr, tellSp, tcallee]; exact atSeek.view push.space
  have tellList : SingleFileList tell.caller.mem (Ftell.fp tell.caller) := by
    rw [ptr, tcallee]; apply afterSeek.stores atSeek push
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    left; rw [midSlot, sp]; exact slotIn
  have bx : word out.values 3 = Ftell.fp tell.caller := told.1.1.2.2.1.trans (tcallee ▸
    (congrArg (Value.get 64) (callTell.2.2.get 3 (by decide) (by decide))).trans callTell.1.symm)
  have slotEq : slot out.values = tell.caller.rsp := by unfold slot; rw [told.1.1.2.1]; bv_omega
  rw [bx, slotEq]
  exact ⟨tellList.tell rtell told.1 atTell, atTell.view (TimerReader.tellOffset told.1).view⟩

/-! ## Pathname word preservation from `p.a.caller.mem` through `ToldAt` -/

private theorem allocApartOfKeep {E H tp keep m rsp below above} {ptr fp : Ptr}
    (h : HeapHere E H tp keep m rsp below above) (kept : (ptr, 8) ∈ keep)
    (owned : (fp, allocationBytes) ∈ H.allocs) :
    NumDisjoint (ptr, 8) (fp, allocationBytes) := by
  obtain ⟨r, hr, _, lo, hi⟩ := h.inv.1.allocsGroup (fp, allocationBytes) owned
  have disj : NumDisjoint (ptr, 8) r.range := keepRange_apart ((h.keepOff _ kept).1 r hr)
  exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩ disj

private theorem freadPathLoad {c initial id pages body pos o rs E H tp keep} {path : Ptr}
    (it : TimerItem c 488 initial id pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs)
    (h : HeapHere E H tp keep c.mem c.rsp 2208 488)
    (kept : (path, 8) ∈ keep) (owned : (Fread.fp c, allocationBytes) ∈ H.allocs)
    (fs : word c.args 53 = tp) (tpEq : tp = 0x418078)
    (pathAbove : c.rsp.toNat + 488 ≤ path.toNat) :
    memLoad o.store path 64 = memLoad c.mem path 64 := by
  have rd : Readable c.mem path 8 := h.keepMapped (path, 8) kept
  have win := it.room.window
  have low := win.low
  have ep : Musl.errnoSlotOf c.args c.mem = 0x4180ac := by
    change memLoad c.mem (word c.args 53) 64 + 52 = _
    rw [fs, h.errno.2.1, tpEq]; rfl
  apply (it.frameAtReturn post).load (Basic.Frame.Mapped.of_readable rd)
  intro r hr
  simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · apply win.injective.apart rd.1 (win.readAt (k := 256) (n := 256) (by decide) (Nat.le_add_right ..)).1
    right; change (c.rsp - BitVec.ofNat 64 256).toNat + 256 ≤ path.toNat
    rw [win.at_ (by decide)]; omega
  · exact win.injective.apart rd.1 it.room.allocated.1 (allocApartOfKeep h kept owned)
  · apply win.injective.apart rd.1 it.room.destWrite.1
    right; exact Nat.le_trans it.room.destHigh pathAbove
  · apply win.injective.apart rd.1 it.state.tls.errnoWrite.1
    have hdisj : NumDisjoint (path, 8) (0x4180ac, 4) := by
      have hd := (h.keepOff (path, 8) kept).2.2
      rw [tpEq] at hd; exact hd
    unfold Musl.errnoSlotOf at ep
    change NumDisjoint (path, 8) (Musl.errnoSlot c.mem (Value.get 64 c.args[53]), 4)
    rw [ep]; exact hdisj

set_option maxRecDepth 16000 in
private theorem pathLoadTold {l : Launch} {p : FileMalloc l} {pages : ReadFileVector.Pages}
    {path : Ptr} (origin : FileOrigin p pages)
    (entry : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (sub : ∀ x ∈ checkpointCloseKeep p.a.caller.rsp path, x ∈ p.a.keep)
    (pathAbove : p.a.caller.rsp.toNat + 488 ≤ path.toNat)
    (pathLow : path.toNat + 8 ≤ AddressSpace.userAddressLimit)
    {α : Type} {obs : KernelState → Decision → List α} {base log out}
    (seen : ToldAt p pages 488 obs base log out) :
    memLoad out.store path 64 = memLoad p.a.caller.mem path 64 := by
  have pathLim : path.toNat + 8 ≤ Memory.userLimit :=
    Nat.le_trans pathLow (by decide : AddressSpace.userAddressLimit ≤ Memory.userLimit)
  obtain ⟨n, o, r, first, tell, _, _, opened, nz, hFirst, walk, rtell, _, _, _, _, told, _⟩ := seen
  obtain ⟨_, d, group, _, _, reads, it, _, fread, route, _⟩ := walk
  obtain ⟨w, args, seek, mid, tArgs, test, _, move, callee, seekReady, sought, callTell, tcallee⟩ := route
  let sp := p.a.caller.rsp
  let keepClose := checkpointCloseKeep sp path
  have spEq : sp = p.a.caller.rsp := rfl
  have win0 := origin.window.window
  have low0 : 2208 ≤ sp.toNat := win0.low
  have high0 : sp.toNat + 488 ≤ Memory.userLimit := win0.high
  have pathAboveSp : sp.toNat + 488 ≤ path.toNat := pathAbove
  have baseFloor : 0x419000 ≤ sp.toNat - 2208 := origin.layout.stackBase
  have keptPath : (path, 8) ∈ keepClose := List.mem_cons_self
  have keptPathOpen : (path, 8) ∈ p.a.keep := sub _ keptPath
  -- 1. p.a.caller.mem -> Fopen.input -> p.openedStore -> p.entry
  have spills := StackWords.save_kept p.a.caller (OpenEntry.requestSpills p.a.caller) p.a.caller.mem
  have loadInput : memLoad (Fopen.input p.a.caller) path 64 = memLoad p.a.caller.mem path 64 := by
    apply spills.load_disj entry.window.injective pathLim
    intro x hx
    obtain ⟨⟨i, v⟩, member, rfl⟩ := List.mem_map.mp hx
    have pos : 0 < i.val := by
      have allPos : ((OpenEntry.requestSpills p.a.caller).map Prod.fst).all (fun j => decide (0 < j.val)) = true := rfl
      exact of_decide_eq_true (List.all_eq_true.mp allPos i (List.mem_map.mpr ⟨(i, v), member, rfl⟩))
    have ilt := i.isLt
    have addr : (StackWords.slot p.a.caller i).toNat = sp.toNat - 8 * i.val := by
      change (sp - BitVec.ofNat 64 (8 * i.val)).toNat = _
      exact entry.window.at_ (by omega)
    refine ⟨?_, .inr ?_⟩
    · change (StackWords.slot p.a.caller i).toNat + 8 ≤ Memory.userLimit
      rw [addr]; omega
    · change (StackWords.slot p.a.caller i).toNat + 8 ≤ path.toNat
      rw [addr]; omega
  obtain ⟨start, time, phase⟩ := p.opened.before
  obtain ⟨k, resp, back⟩ := p.opened.result
  have curPre := phase.current.symm.trans p.opened.current
  have curK := (Fopen.memory resp).1.trans p.opened.current
  have loadOpened : memLoad p.openedStore path 64 = memLoad (Fopen.input p.a.caller) path 64 := by
    have l1 := Musl.memLoad_of_memory time.memory.1 time.memory.2.1 path 64
    have l2 := (Calls.phaseSame phase curPre).1.load path 64
    have l3 := (Calls.returnedSame resp).1.load path 64
    have l4 := (Calls.phaseSame back curK).1.load path 64
    exact l4.trans (l3.trans (l2.trans l1))
  have viewOpened : Memory.space p.openedStore = Memory.space p.a.caller.mem :=
    (Calls.phaseSame back curK).1.mspace.trans
      ((Calls.returnedSame resp).1.mspace.trans
        ((Calls.phaseSame phase curPre).1.mspace.trans
          ((congrArg (·.getD {}) time.memory.1).trans spills.space)))
  have loadChild : memLoad p.inner.mem path 64 = memLoad p.openedStore path 64 := by
    apply p.child.frame.load_disj (entry.window.injective.of_space viewOpened) pathLim
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have eq : word p.registers 4 - 8 = sp - BitVec.ofNat 64 48 := by
        change word p.registers 4 - 8 = p.a.caller.rsp - 48
        rw [p.saved.sp]; change p.a.caller.rsp - 40 - 8 = p.a.caller.rsp - 48; bv_omega
      have addr : (sp - BitVec.ofNat 64 48).toNat = sp.toNat - 48 := entry.window.at_ (by decide)
      refine ⟨?_, .inr ?_⟩
      · change (word p.registers 4 - 8).toNat + 8 ≤ Memory.userLimit
        rw [eq, addr]; omega
      · change (word p.registers 4 - 8).toNat + 8 ≤ path.toNat
        rw [eq, addr]; omega
    · obtain rfl := List.mem_singleton.mp hx
      have addr : (StackWords.slot p.a.caller (6 : Fopen.Slot)).toNat = sp.toNat - 48 := by
        change (sp - BitVec.ofNat 64 48).toNat = sp.toNat - 48
        exact entry.window.at_ (k := 48) (by decide)
      refine ⟨?_, .inr ?_⟩
      · change (StackWords.slot p.a.caller (6 : Fopen.Slot)).toNat + 8 ≤ Memory.userLimit
        rw [addr]; omega
      · change (StackWords.slot p.a.caller (6 : Fopen.Slot)).toNat + 8 ≤ path.toNat
        rw [addr]; omega
  have loadEntry : memLoad p.entry path 64 = memLoad p.inner.mem path 64 := by
    apply (Fdopen.prefixFrame p.inner).load_disj (entry.window.injective.of_space (p.child.frame.space.trans viewOpened)) pathLim
    intro x hx
    obtain ⟨⟨i, v⟩, _, rfl⟩ := List.mem_map.mp hx
    have ilt := i.isLt
    have eq : StackWords.slot p.inner i = sp - BitVec.ofNat 64 (48 + 8 * i.val) := by
      rw [Window.slot_eq p.inner p.child.sp i]
      change (sp - BitVec.ofNat 64 48) - BitVec.ofNat 64 (8 * i.val) = _
      rw [BitVec.sub_sub, BitVec.ofNat_add]
    have addr : (sp - BitVec.ofNat 64 (48 + 8 * i.val)).toNat = sp.toNat - (48 + 8 * i.val) :=
      entry.window.at_ (by omega)
    refine ⟨?_, .inr ?_⟩
    · change (StackWords.slot p.inner i).toNat + 8 ≤ Memory.userLimit
      rw [eq, addr]; omega
    · change (StackWords.slot p.inner i).toNat + 8 ≤ path.toNat
      rw [eq, addr]; omega
  -- 2. p.entry -> p.mid.store (via HeapPost.keep)
  have loadMid : memLoad p.mid.store path 64 = memLoad p.entry path 64 := by
    have hkept := FileHeap.fieldKept p.heap.keep keptPathOpen (off := 0) (bits := 64) (by decide)
    simpa [Musl.Stdio.field] using hkept
  -- 3. p.mid.store -> n.store -> o.store
  have finished := opened.finished nz
  have alloc := p.allocation
  have geo := origin.layout
  have wi := windowAfter alloc.heap p.ready.start geo.codeEq geo.instructions win0 geo.stackForeign
  have near := heapAtFileMallocWith geo entry wi alloc finished sub
  obtain ⟨writes, frameInit, whereInit⟩ := fdopenFinishRanges p.child.sp origin.empty alloc finished
  have loadN : memLoad n.store path 64 = memLoad p.mid.store path 64 := by
    apply frameInit.load_disj wi.injective pathLim
    intro x hx
    rcases whereInit x hx with part | rfl | ⟨j, lo, hi, rfl⟩
    · have allocLim := (FileHeap.allocationAccess near.inv finished.owned).1.1
      exact ⟨Nat.le_trans part.2 allocLim,
        NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ part (allocApartOfKeep near keptPath finished.owned)⟩
    · refine ⟨by decide, .inr ?_⟩
      change ListAdd.head.toNat + 8 ≤ path.toNat
      exact Nat.le_trans (by decide : ListAdd.head.toNat + 8 ≤ 0x419000) (Nat.le_trans baseFloor (by omega))
    · have addr : (sp - BitVec.ofNat 64 j).toNat = sp.toNat - j := wi.at_ (by omega)
      refine ⟨?_, .inr ?_⟩
      · change (sp - BitVec.ofNat 64 j).toNat + 8 ≤ Memory.userLimit
        rw [addr]; omega
      · change (sp - BitVec.ofNat 64 j).toNat + 8 ≤ path.toNat
        rw [addr]; omega
  have loadO : memLoad o.store path 64 = memLoad n.store path 64 :=
    Musl.memLoad_of_memory (opened.times nz).memory.1 (opened.times nz).memory.2.1 path 64
  have loadToO : memLoad o.store path 64 = memLoad p.a.caller.mem path 64 :=
    loadO.trans (loadN.trans (loadMid.trans (loadEntry.trans (loadChild.trans (loadOpened.trans loadInput)))))
  -- 4. o.store -> first.mem
  have oSp : slot o.values = sp := by
    unfold slot; rw [opened.post.1.2.1]; change p.a.caller.rsp + 8 - 8 = p.a.caller.rsp; bv_omega
  have ⟨w0, test0, move0, m0⟩ := hFirst
  have slot0 : slot w0 = sp :=
    (congrArg (fun v : Value => v.get 64 - 8) (test0.get 4 (by decide) (by decide))).trans oSp
  have viewO : Memory.space o.store = Memory.space p.mid.store :=
    (congrArg (·.getD {}) (opened.times nz).memory.1).trans frameInit.space
  have loadFirst : memLoad first.mem path 64 = memLoad o.store path 64 := by
    have fr : KeptBytes o.store first.mem [(slot w0, 8)] := m0 ▸ KeptBytes.store ..
    apply fr.load_disj (wi.injective.of_space viewO) pathLim
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    refine ⟨?_, .inr ?_⟩
    · change (slot w0).toNat + 8 ≤ Memory.userLimit; rw [slot0]; omega
    · change (slot w0).toNat + 8 ≤ path.toNat; rw [slot0]; omega
  have firstSp : first.rsp = sp := move0.2.2.2.2.2.1.trans slot0
  -- 5. first.mem -> d.mem along HeaderReads
  have loadReads : ∀ {pos' c' log'}, HeaderReads obs first (base ++ callsObserved obs r) 488 l.initial l.ports.model pages l.body pos' c' log' →
      memLoad c'.mem path 64 = memLoad first.mem path 64 := by
    intro pos' c' log' hwalk
    induction hwalk with
    | start => rfl
    | @read c' prior' pos' o' rs' d' nextPos' pc' past' it' post' _ _ push' ih =>
      obtain ⟨h', fs', own'⟩ := headerHeapWith origin entry sub opened nz hFirst past'
      have cSp : c'.rsp = sp := past'.space.2.1.trans firstSp
      have lRead : memLoad o'.store path 64 = memLoad c'.mem path 64 :=
        freadPathLoad it' post' h' keptPath own' fs' geo.tpEq (cSp ▸ pathAboveSp)
      obtain ⟨w', _, _, _, _, _, _, regs', _, _, mem'⟩ := push'
      have slotW' : slot w' = sp := (it'.returnSlot post' regs').1.trans cSp
      have fr' : KeptBytes o'.store d'.mem [(slot w', 8)] := mem' ▸ KeptBytes.store ..
      have lPush : memLoad d'.mem path 64 = memLoad o'.store path 64 := by
        apply fr'.load_disj (h'.window.injective.of_space (it'.returnedState post').view) pathLim
        intro x hx; obtain rfl := List.mem_singleton.mp hx
        refine ⟨?_, .inr ?_⟩
        · change (slot w').toNat + 8 ≤ Memory.userLimit; rw [slotW']; omega
        · change (slot w').toNat + 8 ≤ path.toNat; rw [slotW']; omega
      exact lPush.trans (lRead.trans ih)
  -- 6. d.mem -> group.store -> seek -> mid -> tell -> out.store
  obtain ⟨hd, fsd, ownd⟩ := headerHeapWith origin entry sub opened nz hFirst reads
  have dSp : d.rsp = sp := reads.space.2.1.trans firstSp
  have loadGroup : memLoad group.store path 64 = memLoad d.mem path 64 :=
    freadPathLoad it fread hd keptPath ownd fsd geo.tpEq (dSp ▸ pathAboveSp)
  have regsG := HeaderRegs.tests test (changed := []) (fun _ _ => rfl) (by decide)
  have topG := (it.returnSlot fread regsG).1
  have groupView := (it.returnedState fread).view
  have loadSeekIn : memLoad seek.caller.mem path 64 = memLoad group.store path 64 := by
    rw [callee]
    apply (seekFrame w args group.store).load_disj (hd.window.injective.of_space groupView) pathLim
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨by decide, .inr ?_⟩
      change (0x417324 : Ptr).toNat + 4 ≤ path.toNat
      exact Nat.le_trans (by decide : (0x417324 : Ptr).toNat + 4 ≤ 0x419000) (Nat.le_trans baseFloor (by omega))
    · obtain rfl := List.mem_singleton.mp hx
      refine ⟨?_, .inr ?_⟩
      · change (slot w).toNat + 8 ≤ Memory.userLimit; rw [topG, dSp]; omega
      · change (slot w).toNat + 8 ≤ path.toNat; rw [topG, dSp]; omega
  have callSp : seek.caller.rsp = sp := (congrArg Call.rsp callee).trans (move.2.2.2.1.trans (topG.trans dSp))
  have fpSeek : Fseek.fp seek.caller = Fread.fp d :=
    callee ▸ move.1.trans (regsG.file.trans ((TimerItem.returnedABI fread).1.2.2.1.trans it.rbx))
  have hs := it.heapAtReturn fread hd fsd ownd
  have initJ := initOfAlloc hd.inv ownd
  have heapSeek : HeapHere p.a.E p.J p.a.tp keepClose seek.caller.mem seek.caller.rsp 2208 488 := by
    rw [show seek.caller.rsp = d.rsp from (congrArg Call.rsp callee).trans (move.2.2.2.1.trans topG), callee]
    apply hs.keptSafe initJ (seekFrame w args group.store)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact groupSafeWith hs geo.tpEq geo.dataSeg
    · obtain rfl := List.mem_singleton.mp hx
      rw [topG]; exact hs.windowSafe ⟨0, by decide, (by decide : 8 ≤ 0 + 488), by simp⟩
  have loadMidSeek : memLoad mid.store path 64 = memLoad seek.caller.mem path 64 := by
    have rd := heapSeek.keepMapped (path, 8) keptPath
    apply (TimerReader.fseekSurvives seekReady sought.1).load (Basic.Frame.Mapped.of_readable rd)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · apply heapSeek.window.injective.apart rd.1 (heapSeek.window.readAt (k := 32) (n := 32) (by decide) (by decide)).1
      right; change (seek.caller.rsp - BitVec.ofNat 64 32).toNat + 32 ≤ path.toNat
      rw [heapSeek.window.at_ (by decide), callSp]; omega
    · obtain rfl := List.mem_singleton.mp hx
      have ownS : (Fseek.fp seek.caller, allocationBytes) ∈ p.J.allocs := fpSeek ▸ ownd
      have subF : Within (Fseek.fp seek.caller, Musl.Stdio.fileBytes) (Fseek.fp seek.caller, allocationBytes) :=
        ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩
      exact heapSeek.window.injective.apart rd.1 seekReady.rep.readable.1
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subF (allocApartOfKeep heapSeek keptPath ownS))
  have midSlot : slot mid.values = sp := by
    have : slot mid.values = seek.caller.rsp := by unfold slot; rw [sought.1.1.2.1]; bv_omega
    exact this.trans callSp
  have soughtHeap := TimerReader.fseekHeap seekReady sought.1 heapSeek (fpSeek ▸ ownd)
    (geo.tpFile heapSeek.inv (fpSeek ▸ ownd))
  have loadTellIn : memLoad tell.caller.mem path 64 = memLoad mid.store path 64 := by
    rw [tcallee]
    apply (KeptBytes.store mid.store (slot mid.values) (0x402077 : Ptr)).load_disj soughtHeap.window.injective pathLim
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    refine ⟨?_, .inr ?_⟩
    · change (slot mid.values).toNat + 8 ≤ Memory.userLimit; rw [midSlot]; omega
    · change (slot mid.values).toNat + 8 ≤ path.toNat; rw [midSlot]; omega
  have tellSp : tell.caller.rsp = sp := (congrArg Call.rsp tcallee).trans (callTell.2.1.trans midSlot)
  have heapTell : HeapHere p.a.E p.J p.a.tp keepClose tell.caller.mem tell.caller.rsp 2208 488 := by
    rw [show tell.caller.rsp = seek.caller.rsp from by rw [tellSp, callSp], tcallee]
    apply soughtHeap.keptSafe initJ (KeptBytes.store mid.store (slot mid.values) (0x402077 : Ptr))
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    rw [show slot mid.values = seek.caller.rsp from midSlot.trans callSp.symm]
    exact soughtHeap.windowSafe ⟨0, by decide, (by decide : 8 ≤ 0 + 488), by simp⟩
  have loadOut : memLoad out.store path 64 = memLoad tell.caller.mem path 64 := by
    have rd := heapTell.keepMapped (path, 8) keptPath
    apply (TimerReader.ftellSurvives rtell told.1).load (Basic.Frame.Mapped.of_readable rd)
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    apply heapTell.window.injective.apart rd.1 (heapTell.window.readAt (k := 24) (n := 24) (by decide) (by decide)).1
    right; change (tell.caller.rsp - BitVec.ofNat 64 24).toNat + 24 ≤ path.toNat
    rw [heapTell.window.at_ (by decide), tellSp]; omega
  exact loadOut.trans (loadTellIn.trans (loadMidSeek.trans (loadSeekIn.trans
    (loadGroup.trans ((loadReads reads).trans (loadFirst.trans loadToO))))))

/-! ## CloseEntry with `checkpointCloseKeep` and release lemmas -/

private structure CloseEntryWith {l} (p : FileMalloc l) (c : Call) (path : Ptr) : Prop where
  layout : StdioLayout p.a.E p.a.tp c.rsp 2208 488
  heap : HeapHere p.a.E p.J p.a.tp (checkpointCloseKeep c.rsp path) c.mem c.rsp 2208 488
  owned : (Fclose.fp c, allocationBytes) ∈ p.J.allocs
  file : FileRep c.mem (Fclose.fp c) .checkpoint
  descriptor : DescriptorIs c.mem 3 (.file l.ports.model)
  list : SingleFileList c.mem (Fclose.fp c)
  ret : c.Returnable
  consumed : Fflush.consumed c.mem (Fclose.fp c)
  aligned : c.rsp.toNat % 16 = 8
  fs : word c.args 53 = p.a.tp
  df : c.args[22].get 1 = 0
  pathAbove : c.rsp.toNat + 488 ≤ path.toNat
  pathLow : path.toNat + 8 ≤ AddressSpace.userAddressLimit

private theorem checkpointCloseKeepScratch {c : Call} {path : Ptr} (w : Window c.mem c.rsp 2208 488)
    (high : 0x419000 ≤ c.rsp.toNat - 2208) (pathAbove : c.rsp.toNat + 488 ≤ path.toNat)
    {x : Range} (hx : x ∈ checkpointCloseKeep c.rsp path) :
    NumDisjoint x (c.rsp - BitVec.ofNat 64 2208, freeScratch) := by
  have base := w.at_ (k := 2208) (Nat.le_refl _)
  have low := w.low
  unfold NumDisjoint freeScratch
  dsimp only
  rw [base]
  rcases List.mem_cons.mp hx with rfl | hx
  · right; dsimp only; omega
  · unfold closeKeep at hx
    rcases List.mem_append.mp hx with earlier | stack
    · rcases List.mem_append.mp earlier with fixed | other
      · have lim : ∀ r ∈ FileHeap.staticRanges, r.1.toNat + r.2 ≤ 0x419000 := by decide +kernel
        exact .inl (Nat.le_trans (lim _ fixed) high)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
        rcases other with rfl | rfl
        · exact .inl (Nat.le_trans (by decide) high)
        · exact .inr (by dsimp; omega)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp stack
      have small := List.mem_range.mp hi
      dsimp only
      rw [w.at_ (k := 8 * i) (by omega)]
      omega

private theorem CloseEntryWith.ready {l p c path} (e : CloseEntryWith (l := l) p c path) :
    Fclose.Timer.Ready (checkpointFileContextWith c l.ports.model p.a.E p.J p.a.tp path) := by
  have list := e.list.2
  change memLoad c.mem ListAdd.head 64 = Fclose.fp c ∧ field c.mem (Fclose.fp c) 104 64 = 0 ∧
    field c.mem (Fclose.fp c) 112 64 = 0 at list
  have limits : ∀ x ∈ listGlobals, dataBase ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ dataBase + dataLen := by decide +kernel
  have hf : FcloseHeapFacts (checkpointFileContextWith c l.ports.model p.a.E p.J p.a.tp path) 2208 488 := by
    refine ⟨e.heap, by decide, e.layout.codeEq, e.fs, e.aligned, e.layout.errnoOut, e.df, e.owned,
      e.layout.tpFile e.heap.inv e.owned, e.layout.headSafe e.heap.inv,
      fun _ hx => checkpointCloseKeepScratch e.heap.window e.layout.stackBase e.pathAbove hx, ?_, ?_, ?_⟩
    · intro i hi
      change FileHeap.Foreign p.a.E (StackWords.slot c i) 8
      rw [Window.slot_eq c rfl i]
      exact e.heap.window.foreignAt e.layout.stackForeign (by omega) (by omega)
    · intro i hi
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), rfl⟩))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (by decide)))
  apply TimerReader.fcloseReady (below := 2208) (above := 488) _ _ hf e.descriptor rfl rfl rfl
  · exact ⟨e.heap.window, by decide, by decide, e.file, e.layout.fileOut e.heap.inv e.owned e.file e.heap.window,
      e.ret, e.consumed, .inl rfl⟩
  · exact ⟨list.2.1, list.2.2, e.list.1.head.1, e.list.1.head.2, list.1, e.list.1.need.1, e.list.1.need.2,
      e.list.1.lock.1, e.list.1.lock.2, fun x hx => e.layout.dataOut (limits x hx).2,
      fun x hx => StdioLayout.fileApart e.heap.inv e.owned (dataForeign e.layout.data (limits x hx).1 (limits x hx).2)⟩

private theorem callbackMemoryWith {l p c path} (entry : CloseEntryWith (l := l) p c path)
    {f cb : Call} (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    {mid rs} (post : Close.timerSpec.post ((checkpointFileContextWith c l.ports.model p.a.E p.J p.a.tp path).cb cb) mid rs) :
    Memory.space mid.store = Memory.space cb.mem ∧ mid.store.fileSystem = cb.mem.fileSystem ∧
      ∀ (addr : Ptr) bits, addr.toNat + bits / 8 ≤ Memory.userLimit → Apart cb.mem addr (bits / 8) (cb.rsp - 16) 8 →
        memLoad mid.store addr bits = memLoad cb.mem addr bits := by
  let front := Fclose.flushFrame flush close
  let first := Close.spillFrame cb
  have r := (entry.heap.sys.of_kept (front.trans first)).ready
  obtain ⟨m, same, _, _, store⟩ := TimerReader.closeSame post r
  have last : KeptBytes m mid.store [(cb.rsp - 16, 8)] := store ▸ KeptBytes.store m _ _
  have view := same.mspace.trans first.space
  have files {k k' : KernelData} {xs} (f : KeptBytes k k' xs) : k'.fileSystem = k.fileSystem := by
    obtain ⟨_, eq⟩ := f.eq; rw [eq]
  refine ⟨last.space.trans view, (files last).trans (same.files.trans (files first)), ?_⟩
  intro addr bits low apart
  exact (last.load low (fun x hx => List.mem_singleton.mp hx ▸ Apart.of_space' view apart)).trans
    ((same.load _ _).trans (first.load low (fun x hx => List.mem_singleton.mp hx ▸ apart)))

private structure ReleaseAtWith {l} (p : FileMalloc l) (c : Call) (path : Ptr)
    (inner : Call) (result : Fdopen.Out) (H : HeapState) (out : Fdopen.Out) : Prop where
  free : HeapPost ((checkpointFileContextWith c l.ports.model p.a.E p.J p.a.tp path).heap inner) result H freeScratch none
  time : TimersExpired result.store out.store
  view : Memory.space inner.mem = Memory.space c.mem
  files : inner.mem.fileSystem = c.mem.fileSystem
  fields : ∀ ptr len off bits, (ptr, len) ∈ checkpointCloseKeep c.rsp path → off + bits / 8 ≤ len →
    (ptr + BitVec.ofNat 64 off).toNat + bits / 8 ≤ Memory.userLimit →
    Fclose.Retained (checkpointFileContextWith c l.ports.model p.a.E p.J p.a.tp path) (ptr + BitVec.ofNat 64 off) (bits / 8) →
    field out.store ptr off bits = field c.mem ptr off bits

set_option maxRecDepth 16000 in
private theorem CloseEntryWith.released {l p c path} (entry : CloseEntryWith (l := l) p c path) {out rs}
    (returned : (Fclose.Timer.spec l.tid).post (checkpointFileContextWith c l.ports.model p.a.E p.J p.a.tp path) out rs) :
    ∃ inner result H, ReleaseAtWith p c path inner result H out := by
  obtain ⟨_, _, _, mid, records, _, w, inner, result, H, _, closed, hook, heap, time, _, _, _, _⟩ := returned
  obtain ⟨f, cb, flush, close, _, post⟩ := closed.calls
  let front := Fclose.flushFrame flush close
  let release_ := Fclose.releaseRangesFrame hook
  obtain ⟨view, files, load⟩ := callbackMemoryWith entry flush close post
  have fileEq {a b : KernelData} {ws} (frame : KeptBytes a b ws) : b.fileSystem = a.fileSystem := by
    obtain ⟨_, eq⟩ := frame.eq; rw [eq]
  refine ⟨inner, result, H, heap, time, release_.space.trans (view.trans front.space),
    (fileEq release_).trans (files.trans (fileEq front)), ?_⟩
  intro ptr len off bits kept fits low safe
  have late := Musl.memLoad_of_memory time.memory.1 time.memory.2.1 (ptr + BitVec.ofNat 64 off) bits
  apply late.trans ((FileHeap.fieldKept heap.keep kept fits).trans ?_)
  apply (release_.load low (fun r hr => Apart.of_space' (view.trans front.space) (safe.release r hr))).trans
  apply (load _ _ low (Apart.of_space' front.space (safe.close f cb flush close))).trans
  exact front.load low (safe.flush f flush)

private theorem CloseEntryWith.retained {l p c path} (e : CloseEntryWith (l := l) p c path)
    {ptr : Ptr} {n : Nat}
    (out : Outside c.rsp 2208 8 ptr n)
    (file : NumDisjoint (ptr, n) (Fclose.fp c, Musl.Stdio.fileBytes))
    (head : NumDisjoint (ptr, n) (ListAdd.head, 8)) :
    Fclose.Retained (checkpointFileContextWith c l.ports.model p.a.E p.J p.a.tp path) ptr n := by
  have win := e.heap.window
  have narrow := win.shrink (by decide : 2208 ≤ 2208) (by decide : 8 ≤ 488)
  have limits : ∀ x ∈ listGlobals, dataBase ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ dataBase + dataLen := by decide +kernel
  have outside {a m} (h : Outside c.rsp 2208 488 a m) : Outside c.rsp 2208 8 a m :=
    ⟨h.1, h.2.imp_right (by change _ → _; omega)⟩
  have f : FcloseFrame c .checkpoint 2208 8 := ⟨narrow, by decide, by decide, e.file,
    outside (e.layout.fileOut e.heap.inv e.owned e.file win), e.ret, e.consumed, .inl rfl⟩
  obtain ⟨words, hd, prev, next⟩ := e.list
  have list : FcloseList c 2208 8 := ⟨prev, next, words.head.1, words.head.2, hd, words.need.1, words.need.2,
    words.lock.1, words.lock.2, fun x hx => outside (e.layout.dataOut (limits x hx).2),
    fun x hx => StdioLayout.fileApart e.heap.inv e.owned (dataForeign e.layout.data (limits x hx).1 (limits x hx).2)⟩
  exact retainedOf f list rfl rfl rfl out file head

private theorem CloseEntryWith.outerField {l p c path} (e : CloseEntryWith (l := l) p c path)
    {inner result H out} (run : ReleaseAtWith p c path inner result H out)
    {off bits} (lo : 8 ≤ off) (pos : off < 488) (hi : off + bits / 8 ≤ 488) :
    field out.store c.rsp off bits = field c.mem c.rsp off bits := by
  have win := e.heap.window
  have addr := toNat_add_ofNat win.high (i := off) pos
  have low := win.low
  have high := win.high
  have sub : Within (c.rsp + BitVec.ofNat 64 off, bits / 8) (windowRange c.rsp 2208 488) := by
    unfold Within; dsimp only; rw [addr, win.base]; omega
  apply run.fields _ 488 _ _ (by unfold checkpointCloseKeep closeKeep; simp) hi
    (by rw [addr]; omega)
  apply e.retained
  · exact ⟨by rw [addr]; omega, .inr (by change c.rsp.toNat + 8 ≤ _; rw [addr]; omega)⟩
  · exact NumDisjoint.within sub ⟨Nat.le_refl _, Nat.le_refl _⟩
      (StdioLayout.fileApart e.heap.inv e.owned e.layout.stackForeign)
  · right; change ListAdd.head.toNat + 8 ≤ _; rw [addr]
    exact Nat.le_trans (by decide : ListAdd.head.toNat + 8 ≤ 0x419000) (Nat.le_trans e.layout.stackBase (by omega))

private theorem CloseEntryWith.pathField {l p c path} (e : CloseEntryWith (l := l) p c path)
    {inner result H out} (run : ReleaseAtWith p c path inner result H out) :
    memLoad out.store path 64 = memLoad c.mem path 64 := by
  have lim : path.toNat + 8 ≤ Memory.userLimit :=
    Nat.le_trans e.pathLow (by decide : AddressSpace.userAddressLimit ≤ Memory.userLimit)
  have hret : Fclose.Retained (checkpointFileContextWith c l.ports.model p.a.E p.J p.a.tp path) path 8 := by
    apply e.retained
    · exact ⟨lim, .inr (by have := e.pathAbove; omega)⟩
    · have subF : Within (Fclose.fp c, Musl.Stdio.fileBytes) (Fclose.fp c, allocationBytes) :=
        ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subF
        (allocApartOfKeep e.heap List.mem_cons_self e.owned)
    · right; have := e.layout.stackBase; have := e.pathAbove; have := e.heap.window.low
      dsimp only
      exact Nat.le_trans (by decide : ListAdd.head.toNat + 8 ≤ 0x419000) (by omega)
  have hf := run.fields path 8 0 64 List.mem_cons_self (by decide) (by simpa using lim) (by simpa using hret)
  simpa [Musl.Stdio.field] using hf

set_option maxRecDepth 20000 in
private theorem atFcloseWith {l} {p : FileMalloc l} {pages} {path : Ptr} (origin : FileOrigin p pages)
    (start : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (sub : ∀ x ∈ checkpointCloseKeep p.a.caller.rsp path, x ∈ p.a.keep)
    (dest : Destinations p.a.caller.args p.a.caller.rsp)
    (pathAbove : p.a.caller.rsp.toNat + 488 ≤ path.toNat)
    (pathLow : path.toNat + 8 ≤ AddressSpace.userAddressLimit)
    {α : Type} {obs : KernelState → Decision → List α} {base log out}
    (seen : ToldAt p pages 488 obs base log out) {w} (args : FileArgs out.values w) :
    CloseEntryWith p (closeCall out w) path := by
  let c := closeCall out w
  have heap := toldHeapWith origin start sub seen
  obtain ⟨list, room⟩ := toldListWith origin start (fun x hx => sub x (List.mem_cons_of_mem _ hx)) seen
  obtain ⟨file, read, fd⟩ := seen.stream
  obtain ⟨placed, wr, top, upper⟩ := origin.toldStores dest seen
  have sp : c.rsp = slot out.values := args.2.1
  have fp : Fclose.fp c = word out.values 3 := args.1
  let win := room.window
  let frame := closeFrame out.values out.store
  have within_ (x : Range) (hx : x ∈ closeWrites out.values) : Within x (windowRange (slot out.values) 2208 488) := by
    rcases List.mem_cons.mp hx with rfl | hx
    · have eq : ((slot out.values) + 480).toNat = (slot out.values).toNat + 480 := toNat_add_ofNat upper.1 (i := 480) (by decide)
      unfold Within; dsimp only; rw [placed.size, win.base, eq]; have := win.low; omega
    · obtain rfl := List.mem_singleton.mp hx
      exact HeapHere.within win ⟨0, by decide, (by decide : 8 ≤ 0 + 488), by simp⟩
  have apart (x : Range) (hx : x ∈ closeWrites out.values) : Apart out.store x.1 x.2 (word out.values 3) Musl.Stdio.fileBytes := by
    have sub' := within_ x hx
    apply win.injective.apart (Nat.le_trans sub'.2 heap.here.stackOff.low) file.readable.1
    exact NumDisjoint.within sub' ⟨Nat.le_refl _, Nat.le_refl _⟩ room.stack.symm
  have fields (off bits : Nat) (nz : 0 < bits / 8) (bound : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field c.mem (word out.values 3) off bits = field out.store (word out.values 3) off bits := by
    apply frame.load (room.access.readAt off _ bound nz).1
    exact fun x hx => (room.access.apartFrame (apart x hx) off _ bound nz).symm
  have rep := file.ofFieldsWithFlags frame.space
    ((congrArg (fun v : BitVec 32 => v &&& ~~~(48 : BitVec 32)) (fields 0 32 (by decide) (by decide))).trans file.flags)
    (fun off bits bound => fields off bits bound.2.1 bound.2.2)
  have cur : DescriptorIs c.mem 3 (.file l.ports.model) := by
    obtain ⟨_, eq⟩ := frame.eq; change DescriptorIs (closeStore out.values out.store) _ _; rw [eq]
    obtain ⟨a, b, d, s, n, obj, tgt⟩ := fd; exact ⟨a, b, d, s, n, obj, tgt⟩
  have after_ := heap.here.keptSafe (initOfAlloc heap.here.inv heap.owned) frame (by
    intro x hx; have sub' := within_ x hx
    have tp : NumDisjoint (p.a.tp, 8) (windowRange (slot out.values) 2208 488) := by
      unfold NumDisjoint; dsimp only; rw [win.base]
      have := win.low; rcases heap.here.tpOut.2 with hi | lo <;> omega
    refine ⟨Nat.le_trans sub'.2 heap.here.stackOff.low, fun f hf => ?_, NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub' tp⟩
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub' (fieldApart heap.here.inv.1.layout heap.here.stackOff hf))
  have ret : c.ret = 0x402083 := by
    change memLoad (memStore _ (slot out.values) (0x402083 : Ptr)) c.rsp 64 = _
    rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((writable_memStore_iff _).mpr top)
  have spEq : c.rsp = p.a.caller.rsp := sp.trans heap.sp
  refine ⟨spEq ▸ origin.layout, ?_, fp ▸ heap.owned, fp ▸ rep, cur, ?_, ⟨?_, ret ▸ by decide⟩, ?_,
    spEq ▸ origin.aligned, ?_, ?_, spEq ▸ pathAbove, pathLow⟩
  · rw [sp]
    exact (congrArg (fun x => HeapHere p.a.E p.J p.a.tp (checkpointCloseKeep x path) (closeStore out.values out.store) (slot out.values) 2208 488) heap.sp.symm).mp after_
  · rw [fp]; exact list.stores room frame (fun x hx => .inl (within_ x hx))
  · rw [sp]; exact frame.readable (by simpa using win.readAt (k := 0) (n := 8) (by decide) (by decide))
  · rw [fp]; exact (fields 8 64 (by decide) (by decide)).trans (read.trans (fields 16 64 (by decide) (by decide)).symm)
  · exact (congrArg (Value.get 64) (args.2.2.get 53 (by decide) (by decide))).trans heap.fs
  · exact (congrArg (Value.get 1) (args.2.2.get 22 (by decide) (by decide))).trans heap.df

/-! ## Helper: `HeapSys` across `TimersExpired` -/

private theorem heapSysExpired {m k : KernelData} (sys : HeapSys m) (t : TimersExpired m k) :
    HeapSys k := by
  induction t with
  | refl => exact sys
  | expire tm hf ht hs _ ih => exact ih (sys.expiredKernel tm hf ht hs)

/-! ## Main Theorem: `checkpointB16CloseSite` -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 24000 in
/-- Prove the b16 close/reopen site obligation with its canonical `fclose`
    context (`B16CloseContext l p (reg s .rdi)`) directly from the checkpoint
    slot, stdio invariant, kernel facts, and reentry at any machine state `s`
    (used both at `atPrefix l ds` and at `withNofile5 s`). -/
theorem checkpointB16CloseContext_of_parts {l : Launch} {ds : List Decision} {H : HeapState} {s : KernelState}
    (ckptSlot : CheckpointSlot l ds H s)
    (kernel : Concrete.KernelFacts l s)
    (files : Concrete.StdioInv l s H)
    (reentry : Concrete.Reentry s)
    (current : s.external.current = some l.tid)
    (reader : Call) (rsp : reader.rsp = reg s .rsp) (mem : reader.mem = s.external)
    (pathReg : word reader.args 7 = reg s .rdi)
    {p : FileMalloc l} {pages₀ : ReadFileVector.Pages}
    (origin : FileOrigin p pages₀)
    (caller : p.a.caller = atFopen reader)
    (start : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (sub : ∀ x ∈ checkpointCloseKeep p.a.caller.rsp (reg s .rdi), x ∈ p.a.keep)
    (dest : Destinations p.a.caller.args p.a.caller.rsp) :
    B16CloseContext l p (reg s .rdi) := by
  intro pages α obs base prior out seen
  obtain rfl := pages_eq_of_toldAt origin seen
  -- Geometry of pathPtr = reg s .rdi relative to p.a.caller.rsp = reg s .rsp - 96
  let pathPtr : Ptr := reg s .rdi
  have pathLow : pathPtr.toNat + 8 ≤ AddressSpace.userAddressLimit := ckptSlot.modelPath.2.2.2.2.2.1
  have pathAbove : p.a.caller.rsp.toNat + 488 ≤ pathPtr.toNat := by
    have w := ckptSlot.locals.heap.window
    let top := (reg s .rsp + 24) + 968
    have spEq : p.a.caller.rsp = top - BitVec.ofNat 64 1088 := by
      rw [caller]; change reader.rsp - 96 = _; rw [rsp]; dsimp [top]; bv_omega
    have spNat : p.a.caller.rsp.toNat = top.toNat - 1088 :=
      spEq ▸ w.at_ (k := 1088) (by decide)
    have hlow : 32712 ≤ top.toNat := w.low
    have hge : top.toNat ≤ pathPtr.toNat := ckptSlot.modelPath.2.2.2.2.1
    omega
  -- Pathname register matches p.a.caller.args[5] (RBP)
  have rbpEq : word p.a.caller.args 5 = pathPtr := by
    rw [caller]; exact pathReg
  -- Original path word, fd availability, file table, and codeMapped at s.external
  have pathWord0 : OpenLookup.PathWord (Memory.space s.external) s.external.backing pathPtr false :=
    checkpointPathWord ckptSlot kernel.toKernelStore
  have avail0 : OpenLookup.Available s.external 3 :=
    checkpointFdAvailable ckptSlot kernel files.endpoints current
  obtain ⟨tab0, tab0Eq, _⟩ := ckptSlot.freeFd
  have entryFr := entryFrame reader
  have entryTab : p.a.caller.mem.currentFileTable? = some tab0 := by
    rw [caller]; exact (tableKept entryFr).trans (mem ▸ tab0Eq)
  have entryLk : TimerLookupFrame s.external p.a.caller.mem := by
    rw [caller]; exact mem ▸ TimerLookupFrame.kept entryFr
  have entryPathLoad : memLoad p.a.caller.mem pathPtr 64 = memLoad s.external pathPtr 64 := by
    rw [caller]
    have w := ckptSlot.locals.heap.window
    let top := (reg s .rsp + 24) + 968
    have hlowTop : 32712 ≤ top.toNat := w.low
    have hhighTop : top.toNat + 56 ≤ Memory.userLimit := w.high
    have pathLim : pathPtr.toNat + 8 ≤ Memory.userLimit :=
      Nat.le_trans pathLow (by decide : AddressSpace.userAddressLimit ≤ Memory.userLimit)
    have hge : top.toNat ≤ pathPtr.toNat := ckptSlot.modelPath.2.2.2.2.1
    rw [← mem]
    apply entryFr.load_disj (mem ▸ w.injective) pathLim
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have bounds : entryOffsets.all (fun j => decide (8 ≤ j ∧ j ≤ 96)) = true := rfl
    have ⟨lo, hi'⟩ := of_decide_eq_true (List.all_eq_true.mp bounds i hi)
    have eqAddr : reader.rsp - BitVec.ofNat 64 i = top - BitVec.ofNat 64 (992 + i) := by
      rw [rsp, BitVec.ofNat_add]; dsimp [top]; bv_omega
    have addrNat : (reader.rsp - BitVec.ofNat 64 i).toNat = top.toNat - (992 + i) :=
      eqAddr ▸ w.at_ (k := 992 + i) (by omega)
    refine ⟨?_, .inr ?_⟩
    · change (reader.rsp - BitVec.ofNat 64 i).toNat + 8 ≤ Memory.userLimit
      rw [addrNat]; omega
    · change (reader.rsp - BitVec.ofNat 64 i).toNat + 8 ≤ pathPtr.toNat
      rw [addrNat]; omega
  have codeMapped0 : ∀ x ∈ Img.code, (Memory.space s.external).mappingAt? x.1.toNat ≠ none := by
    obtain ⟨task, _, staged, _⟩ := kernel.staged
    have ct : s.external.currentTask? = some task := by
      simp [KernelData.currentTask?, current, staged.found]
    have cis := reentry.code Img.image rfl task ct
    obtain ⟨space, sel, _⟩ := kernel.space
    have spEq : s.external.space? task.space = some space := by
      simpa [KernelData.currentSpace?, ct] using sel
    have msEq : Memory.space s.external = space := by simp [Memory.space, sel]
    obtain ⟨sp', hsp', hcode⟩ := cis
    obtain rfl := Option.some.inj (hsp'.symm.trans spEq)
    intro x hx
    obtain ⟨_, mp, hmp, _, _⟩ := hcode x hx
    rw [msEq, hmp]; simp
  -- Extract toldStores, toldHeapWith, toldAtTableAndLookup
  obtain ⟨destOut, wrSize, wrPush, wrUpper⟩ := origin.toldStores dest seen
  have tHeap := toldHeapWith origin start sub seen
  obtain ⟨⟨ent, tabOut⟩, lkOut⟩ := toldAtTableAndLookup seen entryTab
  have pathLoadOut : memLoad out.store pathPtr 64 = memLoad p.a.caller.mem pathPtr 64 :=
    pathLoadTold origin start sub pathAbove pathLow seen
  obtain ⟨n0, o0, r0, opened0, nz0, regsOut, viewOut⟩ := seen.frame
  -- Assemble CloseSite l out
  refine ⟨wrSize, wrPush, ?_⟩
  intro w move
  let c := closeCall out w
  have ce : CloseEntryWith p c pathPtr :=
    atFcloseWith origin start sub dest pathAbove pathLow seen move
  refine ⟨rfl, ce.ready, ?_⟩
  intro closed rc post
  obtain ⟨inner, result, H', rel⟩ := ce.released post
  have cSp : c.rsp = p.a.caller.rsp := move.2.1.trans tHeap.sp
  have closedSp : slot closed.values = c.rsp := by
    unfold slot; rw [post.1.2.1]; change (c.rsp + 8) - 8 = c.rsp; bv_omega
  -- MapWindow at closed.store
  have winInner : Window inner.mem c.rsp 2208 488 := ce.heap.window.of_space rel.view
  have foreignBelow : FileHeap.Foreign p.a.E (c.rsp - BitVec.ofNat 64 2208) 2208 := by
    obtain ⟨x, hx, lo, hi⟩ := ce.layout.stackForeign
    exact ⟨x, hx, lo, by omega⟩
  have foreignUpper : FileHeap.Foreign p.a.E c.rsp 488 := by
    obtain ⟨x, hx, lo, hi⟩ := ce.layout.stackForeign
    rw [winInner.base] at lo hi
    have := winInner.low
    exact ⟨x, hx, by omega, by omega⟩
  have winRes : Window result.store c.rsp 2208 488 :=
    ⟨winInner.low, winInner.high,
     FileHeap.foreignReadable ce.heap.inv rel.free ce.layout.stackForeign winInner.read,
     ce.layout.codeEq ▸ FileHeap.foreignWritable ce.heap.inv rel.free foreignBelow
       (ce.layout.codeEq ▸ winInner.write) ce.layout.instructions,
     rel.free.inj⟩
  have cUpper : Writable code c.mem c.rsp 488 := by
    change Writable code (closeStore out.values out.store) (word w 4) 488
    rw [move.2.1]; exact (closeFrame out.values out.store).writable wrUpper
  have upperRes : Writable code result.store c.rsp 488 :=
    ce.layout.codeEq ▸ FileHeap.foreignWritable ce.heap.inv rel.free foreignUpper
      (ce.layout.codeEq ▸ Musl.Stdio.Exit.writableOfSpace rel.view cUpper) ce.layout.instructions
  have resErrno : ErrnoOk p.a.E result.store 0x418078 := ce.layout.tpEq ▸ rel.free.errno
  have resSelf : memLoad result.store 0x418078 64 = 0x418078 := resErrno.2.1
  have resErrAddr : Musl.errnoSlot result.store 0x418078 = errnoAddr 0x418078 := by
    unfold Musl.errnoSlot; rw [resSelf]; rfl
  have resTls : Tls result.store 0x418078 c.rsp 2208 488 := by
    have base := ce.layout.stackBase
    refine ⟨resErrno.1, ⟨by decide, .inl (Nat.le_trans (by decide : (0x418078 : Ptr).toNat + 8 ≤ 0x419000) base)⟩,
      resErrAddr ▸ (ce.layout.codeEq ▸ resErrno.2.2.2),
      resErrAddr ▸ ⟨by decide, .inl (Nat.le_trans (by decide : (errnoAddr (0x418078 : Ptr)).toNat + 4 ≤ 0x419000) base)⟩⟩
  have resMapWin : MapWindow result.store c.rsp := ⟨winRes, upperRes, resTls, resSelf⟩
  have hViewClosed : Memory.space closed.store = Memory.space result.store :=
    congrArg (·.getD {}) rel.time.memory.1
  have closedMapWin : MapWindow closed.store (slot closed.values) := by
    rw [closedSp]
    exact resMapWin.ofMemory hViewClosed
      (Musl.memLoad_of_memory rel.time.memory.1 rel.time.memory.2.1 _ _)
  have closedPush : Writable code closed.store (slot closed.values) 8 := by
    simpa using closedMapWin.write (i := 0) (n := 8) (by decide) (by decide)
  -- Track fresh, codeMapped, tree, LookupFrame, table, pathLoad to closed.store
  have freshMid : UnmappedFile (Memory.space p.mid.store) l.ports.model :=
    p.heap.fileFresh origin.fresh
  obtain ⟨_, initFr0, _⟩ := (opened0.finished nz0).frame
  have viewO0Mid : Memory.space o0.store = Memory.space p.mid.store :=
    (congrArg (·.getD {}) (opened0.times nz0).memory.1).trans initFr0.space
  have viewInnerMid : Memory.space inner.mem = Memory.space p.mid.store :=
    rel.view.trans ((closeFrame out.values out.store).space.trans (viewOut.trans viewO0Mid))
  have freshRes : UnmappedFile (Memory.space result.store) l.ports.model :=
    rel.free.fileFresh (viewInnerMid ▸ freshMid)
  have freshClosed : UnmappedFile (Memory.space closed.store) l.ports.model := by
    rw [hViewClosed]; exact freshRes
  have viewEntryS : Memory.space p.entry = Memory.space s.external := by
    obtain ⟨start0, time0, phase0⟩ := p.opened.before
    obtain ⟨k0, resp0, back0⟩ := p.opened.result
    have curPre0 := phase0.current.symm.trans p.opened.current
    have curK0 := (Fopen.memory resp0).1.trans p.opened.current
    have spills0 := StackWords.save_kept p.a.caller (OpenEntry.requestSpills p.a.caller) p.a.caller.mem
    have vOpen : Memory.space p.openedStore = Memory.space p.a.caller.mem :=
      (Calls.phaseSame back0 curK0).1.mspace.trans
        ((Calls.returnedSame resp0).1.mspace.trans
          ((Calls.phaseSame phase0 curPre0).1.mspace.trans
            ((congrArg (·.getD {}) time0.memory.1).trans spills0.space)))
    have vCaller : Memory.space p.a.caller.mem = Memory.space s.external := by
      rw [caller]; exact entryFr.space.trans (congrArg Memory.space mem)
    exact (Fdopen.prefixFrame p.inner).space.trans (p.child.frame.space.trans (vOpen.trans vCaller))
  have codeMappedMid : ∀ x ∈ Img.code, (Memory.space p.mid.store).mappingAt? x.1.toNat ≠ none :=
    codeMappedAfterHeap p.heap start.inv.1 origin.layout.codeEq origin.layout.instructions
      (fun x hx => viewEntryS.symm ▸ codeMapped0 x hx)
  have codeMappedRes : ∀ x ∈ Img.code, (Memory.space result.store).mappingAt? x.1.toNat ≠ none :=
    codeMappedAfterHeap rel.free ce.heap.inv.1 ce.layout.codeEq ce.layout.instructions
      (fun x hx => viewInnerMid.symm ▸ codeMappedMid x hx)
  have codeMappedClosed : ∀ x ∈ Img.code, (Memory.space closed.store).mappingAt? x.1.toNat ≠ none := by
    intro x hx; rw [hViewClosed]; exact codeMappedRes x hx
  -- FileSystem tree at closed.store
  have treeOut : out.store.fileSystem = l.initial.external.fileSystem := by
    obtain ⟨_, _, _, _, tell', _, _, _, _, _, walk', _, _, _, _, _, told', _⟩ := seen
    obtain ⟨_, _, out3, _, _, _, it', _, fread', route', _⟩ := walk'
    obtain ⟨w', args', seek', mid', _, _, _, _, callee', seekReady', sought', _, tcallee'⟩ := route'
    have fTell := (TimerReader.tellOffset told'.1).files
    have fTellIn : tell'.caller.mem.fileSystem = mid'.store.fileSystem := by
      rw [tcallee']; obtain ⟨_, eq⟩ := (KeptBytes.store mid'.store (slot mid'.values) (0x402077 : Ptr)).eq
      change (memStore mid'.store (slot mid'.values) (0x402077 : Ptr)).fileSystem = _
      rw [eq]
    have fSeek := (TimerReader.seekOffset seekReady' sought'.1).files
    have fSeekIn : seek'.caller.mem.fileSystem = out3.store.fileSystem := by
      rw [callee']; obtain ⟨_, eq⟩ := (seekFrame w' args' out3.store).eq
      change (seekCall w' args' out3.store).mem.fileSystem = out3.store.fileSystem
      rw [eq]
    have fGroup := (it'.returnedState fread').tree
    exact fTell.trans (fTellIn.trans (fSeek.trans (fSeekIn.trans fGroup)))
  have treeC : c.mem.fileSystem = l.initial.external.fileSystem := by
    obtain ⟨_, eq⟩ := (closeFrame out.values out.store).eq
    change (closeStore out.values out.store).fileSystem = _
    rw [eq]; exact treeOut
  have treeClosed : closed.store.fileSystem = l.initial.external.fileSystem :=
    (expiredFileFrame rel.time).1.trans (rel.free.frame.files.1.trans (rel.files.trans treeC))
  -- LookupFrame from s.external to closed.store
  have lkClosed : TimerLookupFrame s.external closed.store :=
    ((entryLk.trans lkOut).trans (TimerLookupFrame.kept (closeFrame out.values out.store))).trans
      (TimerLookupFrame.fcloseTimer post ce.heap.sys.ready.kvm)
  -- File table at closed.store
  have tabC : c.mem.currentFileTable? = some (tab0.insert 3 ent) :=
    (tableKept (closeFrame out.values out.store)).trans tabOut
  have tabClosed : closed.store.currentFileTable? = some ((tab0.insert 3 ent).erase 3) := by
    have ht := timerTable post
    change closed.store.currentFileTable? = c.mem.currentFileTable?.map (·.erase (BitVec.ofNat 32 FileKind.checkpoint.fd).toNat) at ht
    rw [ht, tabC]; rfl
  -- Path load and readability at closed.store
  have pathLoadC : memLoad c.mem pathPtr 64 = memLoad out.store pathPtr 64 := by
    have pathLim : pathPtr.toNat + 8 ≤ Memory.userLimit :=
      Nat.le_trans pathLow (by decide : AddressSpace.userAddressLimit ≤ Memory.userLimit)
    have winOut := tHeap.here.window
    have hWinHigh : (slot out.values).toNat + 488 ≤ Memory.userLimit := winOut.high
    apply (closeFrame out.values out.store).load_disj winOut.injective pathLim
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have addr480 : (slot out.values + (480 : Ptr)).toNat = (slot out.values).toNat + 480 :=
        toNat_add_ofNat wrUpper.1 (i := 480) (by decide)
      refine ⟨?_, .inr ?_⟩
      · change (word out.values 13).toNat + 8 ≤ Memory.userLimit
        rw [destOut.size, addr480]; omega
      · change (word out.values 13).toNat + 8 ≤ pathPtr.toNat
        rw [destOut.size, addr480, tHeap.sp]; omega
    · obtain rfl := List.mem_singleton.mp hx
      refine ⟨?_, .inr ?_⟩
      · change (slot out.values).toNat + 8 ≤ Memory.userLimit; omega
      · change (slot out.values).toNat + 8 ≤ pathPtr.toNat; rw [tHeap.sp]; omega
  have pathLoadClosed : memLoad closed.store pathPtr 64 = memLoad s.external pathPtr 64 :=
    (ce.pathField rel).trans (pathLoadC.trans (pathLoadOut.trans entryPathLoad))
  have pathReadClosed : Readable closed.store pathPtr 8 :=
    Musl.Stdio.Exit.readableOfSpace hViewClosed
      (rel.free.keepAfter (pathPtr, 8) List.mem_cons_self).2
  -- Length word at offset 480 in closed.store
  have lenC : field c.mem c.rsp 480 64 = Mmap.lengthWord := by
    have addr480 : (c.rsp + (480 : Ptr)).toNat = c.rsp.toNat + 480 :=
      toNat_add_ofNat ce.heap.window.high (i := 480) (by decide)
    have h480 : word out.values 13 = c.rsp + 480 := destOut.size.trans (congrArg (· + 480) move.2.1.symm)
    have hslot : slot out.values = c.rsp := move.2.1.symm
    have hload : memLoad (memStore out.store (c.rsp + 480) (word out.values 0)) (c.rsp + 480) 64 = word out.values 0 :=
      memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (h480 ▸ wrSize)
    have pushFr := KeptBytes.store (memStore out.store (word out.values 13) (word out.values 0)) (slot out.values) (0x402083 : Ptr)
    have apart480 : Apart (memStore out.store (word out.values 13) (word out.values 0)) (c.rsp + 480) 8 (slot out.values) 8 := by
      have inj := tHeap.here.window.injective.of_space (KeptBytes.store out.store (word out.values 13) (word out.values 0)).space
      apply inj.apart (by rw [addr480]; have := ce.heap.window.high; omega) (by rw [hslot]; have := ce.heap.window.high; omega)
      right; dsimp only; rw [hslot, addr480]; omega
    change memLoad (memStore (memStore out.store (word out.values 13) (word out.values 0)) (slot out.values) (0x402083 : Ptr)) (c.rsp + 480) 64 = _
    rw [pushFr.load (by rw [addr480]; have := ce.heap.window.high; omega) (fun r hr => List.mem_singleton.mp hr ▸ apart480),
      h480, hload, tHeap.size]
  have lenClosed : memLoad closed.store (c.rsp + 480) 64 = Mmap.lengthWord :=
    (ce.outerField rel (off := 480) (bits := 64) (by decide) (by decide) (by decide)).trans lenC
  -- Callee-saved registers at closed.values
  have rbpOut : word out.values 5 = pathPtr :=
    regsOut.rbp.trans (opened0.post.1.2.2.2.1.trans rbpEq)
  have closedRbp : word closed.values 5 = pathPtr :=
    post.1.2.2.2.1.trans ((congrArg (Value.get 64) (move.2.2.get 5 (by decide) (by decide))).trans rbpOut)
  have closedR13 : word closed.values 13 = c.rsp + 480 :=
    post.1.2.2.2.2.2.1.trans ((congrArg (Value.get 64) (move.2.2.get 13 (by decide) (by decide))).trans
      (destOut.size.trans (congrArg (· + 480) move.2.1.symm)))
  have closedR14 : word closed.values 14 = c.rsp + 472 :=
    post.1.2.2.2.2.2.2.1.trans ((congrArg (Value.get 64) (move.2.2.get 14 (by decide) (by decide))).trans
      (destOut.data.trans (congrArg (· + 472) move.2.1.symm)))
  have closedR15 : word closed.values 15 = c.rsp + 464 :=
    post.1.2.2.2.2.2.2.2.1.trans ((congrArg (Value.get 64) (move.2.2.get 15 (by decide) (by decide))).trans
      (destOut.fd.trans (congrArg (· + 464) move.2.1.symm)))
  have closedFs : word closed.values 53 = 0x418078 :=
    (congrArg Prod.fst post.1.2.2.2.2.2.2.2.2).trans (ce.fs.trans ce.layout.tpEq)
  refine ⟨closedPush, ?_⟩
  intro args oargs
  let rawC := rawCall closed.values args closed.store
  have rawPush := KeptBytes.store closed.store (slot closed.values) (0x40208f : Ptr)
  have rawRsp : rawC.rsp = c.rsp := oargs.2.2.2.1.trans closedSp
  have rawPath : word rawC.args 7 = pathPtr := oargs.1.trans closedRbp
  have rawMapWin : MapWindow rawC.mem rawC.rsp := by
    rw [rawRsp]; change MapWindow (memStore closed.store (slot closed.values) _) _
    rw [← closedSp]; simpa using closedMapWin.store (0x40208f : Ptr) (i := 0) (by decide) (by decide)
  have rawSys : HeapSys rawC.mem :=
    (heapSysExpired rel.free.sys rel.time).of_kept rawPush
  have rawLk : TimerLookupFrame s.external rawC.mem :=
    lkClosed.trans (TimerLookupFrame.kept rawPush)
  have rawTree : rawC.mem.fileSystem = l.initial.external.fileSystem := by
    obtain ⟨_, eq⟩ := rawPush.eq
    change (memStore closed.store (slot closed.values) (0x40208f : Ptr)).fileSystem = _
    rw [eq]; exact treeClosed
  have rawTab : rawC.mem.currentFileTable? = some ((tab0.insert 3 ent).erase 3) :=
    (tableKept rawPush).trans tabClosed
  have rawAvail : OpenLookup.Available rawC.mem 3 :=
    availableAfterInstallErase avail0 (by rw [rawTab, tab0Eq]; rfl)
  have rawPathRead : Readable rawC.mem pathPtr 8 :=
    Musl.Stdio.Exit.readableOfSpace rawPush.space pathReadClosed
  have rawPathLoad : memLoad rawC.mem pathPtr 64 = memLoad s.external pathPtr 64 := by
    have pathLim : pathPtr.toNat + 8 ≤ Memory.userLimit :=
      Nat.le_trans pathLow (by decide : AddressSpace.userAddressLimit ≤ Memory.userLimit)
    apply Eq.trans (rawPush.load_disj closedMapWin.window.injective pathLim ?_) pathLoadClosed
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    refine ⟨?_, .inr ?_⟩
    · change (slot closed.values).toNat + 8 ≤ Memory.userLimit
      rw [closedSp]; have := ce.heap.window.high; omega
    · change (slot closed.values).toNat + 8 ≤ pathPtr.toNat
      rw [closedSp]; have := ce.pathAbove; omega
  have rawLen : memLoad rawC.mem (rawC.rsp + 480) 64 = Mmap.lengthWord := by
    rw [rawRsp]
    have r480 := closedMapWin.read (i := 480) (n := 8) (by decide) (by decide)
    rw [closedSp] at r480
    apply Eq.trans (rawPush.load r480.1 ?_) lenClosed
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    simpa [closedSp] using closedMapWin.apart (i := 480) (j := 0) (n := 8) (m := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rawWide : RegsWide [3] rawC.args := by
    have eq3 : args[3] = closed.values[3] := oargs.2.2.2.2.get 3 (by decide) (by decide)
    have w3 : args[3].width = 64 := by rw [eq3]; exact post.2.2.1.2
    simp only [RegsWide, rawC, List.map_cons, List.map_nil,
      Vector.getElem?_eq_getElem (by decide : 3 < Reg.count), Option.map_some, w3]
  have rawPathApart : Apart rawC.mem (word rawC.args 7) 8 (Musl.wrapperFrame rawC.args Musl.openDepth).1 Musl.openDepth := by
    rw [rawPath]
    have rd128 := rawMapWin.window.readAt (k := Musl.openDepth) (n := Musl.openDepth) (by decide) (Nat.le_add_right ..)
    apply rawMapWin.window.injective.apart rawPathRead.1 rd128.1
    right
    change (rawC.rsp - BitVec.ofNat 64 Musl.openDepth).toNat + Musl.openDepth ≤ pathPtr.toNat
    rw [rawMapWin.window.at_ (k := Musl.openDepth) (by decide), rawRsp]
    have hDepth : Musl.openDepth ≤ 2208 := by decide
    have := ce.heap.window.low; have := ce.pathAbove; omega
  have rawLookup : Nonempty (OpenEntry.KernelRoom rawC.mem (word rawC.args 7) false) := by
    obtain ⟨sp', hsp', _⟩ := rawSys.space
    have htask : ∃ task, rawC.mem.currentTask? = some task := by
      cases ht : rawC.mem.currentTask? with
      | none => simp [KernelData.currentSpace?, ht] at hsp'
      | some t => exact ⟨t, rfl⟩
    obtain ⟨task, htask⟩ := htask
    obtain ⟨proc, lim, hproc, hlim⟩ := kernel.nofileLimit
    obtain ⟨ctxFs, hctx⟩ := kernel.fsContext
    have msEq : Memory.space rawC.mem = sp' := by simp [Memory.space, hsp']
    have pw : OpenLookup.PathWord sp' rawC.mem.backing (word rawC.args 7) false := by
      rw [← msEq, rawPath]
      exact pathWordOfLoad pathWord0 rawPathLoad rawPathRead rawSys
    exact ⟨⟨task, proc, lim, sp', (tab0.insert 3 ent).erase 3, ctxFs,
      htask, rawLk.process.trans hproc, hlim, hsp', rawTab, rawLk.cwd.trans hctx,
      rawLk.identities.trans kernel.idsMapped, rawSys.ready.kvm, pw, rawAvail⟩⟩
  refine ⟨⟨rawMapWin, rawSys, rawLk.settings.trans ckptSlot.settings, rawPush.space ▸ freshClosed,
    fun x hx => rawPush.space ▸ codeMappedClosed x hx, ?_, ?_, ?_, ?_, rawLen⟩,
    rawLookup, rawTree, rawWide, rawPathApart⟩
  · exact (congrArg (Value.get 64) (oargs.2.2.2.2.get 53 (by decide) (by decide))).trans closedFs
  · rw [rawRsp]; exact (congrArg (Value.get 64) (oargs.2.2.2.2.get 13 (by decide) (by decide))).trans closedR13
  · rw [rawRsp]; exact (congrArg (Value.get 64) (oargs.2.2.2.2.get 14 (by decide) (by decide))).trans closedR14
  · rw [rawRsp]; exact (congrArg (Value.get 64) (oargs.2.2.2.2.get 15 (by decide) (by decide))).trans closedR15

/-- `checkpointB16CloseContext_of_parts` without the context. -/
theorem checkpointB16CloseSite_of_parts {l : Launch} {ds : List Decision} {H : HeapState} {s : KernelState}
    (ckptSlot : CheckpointSlot l ds H s)
    (kernel : Concrete.KernelFacts l s)
    (files : Concrete.StdioInv l s H)
    (reentry : Concrete.Reentry s)
    (current : s.external.current = some l.tid)
    (reader : Call) (rsp : reader.rsp = reg s .rsp) (mem : reader.mem = s.external)
    (pathReg : word reader.args 7 = reg s .rdi)
    {p : FileMalloc l} {pages₀ : ReadFileVector.Pages}
    (origin : FileOrigin p pages₀)
    (caller : p.a.caller = atFopen reader)
    (start : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (sub : ∀ x ∈ checkpointCloseKeep p.a.caller.rsp (reg s .rdi), x ∈ p.a.keep)
    (dest : Destinations p.a.caller.args p.a.caller.rsp) :
    B16CloseSite l p :=
  B16CloseContext.closeSite (checkpointB16CloseContext_of_parts ckptSlot kernel files reentry current
    reader rsp mem pathReg origin caller start sub dest)

/-- Prove the b16 close/reopen site obligation `B16CloseSite l p` for any
    `FileMalloc l` anchored at `CutState l .checkpoint` with `checkpointOpenKeep`. -/
theorem checkpointB16CloseSite {l : Launch} {ds : List Decision} {H : HeapState} {s : KernelState}
    (cut : CutState l .checkpoint ds H) (atS : atPrefix l ds = s)
    (current : s.external.current = some l.tid)
    (reader : Call) (rsp : reader.rsp = reg s .rsp) (mem : reader.mem = s.external)
    (pathReg : word reader.args 7 = reg s .rdi)
    {p : FileMalloc l} {pages₀ : ReadFileVector.Pages}
    (origin : FileOrigin p pages₀)
    (caller : p.a.caller = atFopen reader)
    (start : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (sub : ∀ x ∈ checkpointCloseKeep p.a.caller.rsp (reg s .rdi), x ∈ p.a.keep)
    (dest : Destinations p.a.caller.args p.a.caller.rsp) :
    B16CloseSite l p :=
  checkpointB16CloseSite_of_parts (atS ▸ cut.extra) (atS ▸ cut.kernel) (atS ▸ cut.files)
    (atS ▸ cut.reentry) current reader rsp mem pathReg origin caller start sub dest

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
