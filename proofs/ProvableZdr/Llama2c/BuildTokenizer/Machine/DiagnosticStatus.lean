import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticExit
import ProvableZdr.Llama2c.Musl.Stdio.InvMemory

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Spec Composition Composition.CallLegs Llama2c.Main.Exit

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

private theorem placed : image.entry "build_tokenizer" = some ⟨Fn.build_tokenizer.fn,place_build_tokenizer⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.build_tokenizer.fn,place_build_tokenizer⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="build_tokenizer")) rfl

private theorem exitBlock (d : Build.Failure) :
    CheckedBlock "build_tokenizer" d.label (d.body place_build_tokenizer) := by
  cases d with
  | short =>
    change CheckedBlock _ 23 (Fn.build_tokenizer.b23 place_build_tokenizer)
    exact linkedBlock (b:=23) placed (by local_instructions Fn.build_tokenizer.b23)
      (by guarded_ops Fn.build_tokenizer.b23) (by shutdown_decoder)
  | openFile =>
    change CheckedBlock _ 25 (Fn.build_tokenizer.b25 place_build_tokenizer)
    exact linkedBlock (b:=25) placed (by local_instructions Fn.build_tokenizer.b25)
      (by guarded_ops Fn.build_tokenizer.b25) (by shutdown_decoder)

/-- Transport the exit FILE walk across the return-address push and timer expiry.
The only heap links read by the walk are the links of represented FILEs. -/
private theorem tableOfFields {files : List OpenFileSlot} {m k : KernelData}
    (h : ExitFileTable files m) (view : Memory.space k=Memory.space m)
    (globals : ∀ a bits, a.toNat+bits/8≤0x419000 → memLoad k a bits=memLoad m a bits)
    (fields : ∀ p, Musl.Stdio.Exit.Represented files p → ∀ off bits, off+bits/8≤Musl.Stdio.fileBytes →
      field k p off bits=field m p off bits) : ExitFileTable files k := by
  have rd {a n} (r : Readable m a n) : Readable k a n := ⟨r.1,Accessible.of_space' view r.2⟩
  have wr {a n} (w : Writable code m a n) : Writable code k a n :=
    ⟨w.1,Accessible.of_space' view w.2.1,fun x hx => Apart.of_space' view (w.2.2 x hx)⟩
  have links (xs : List OpenFileSlot) (sub : ∀ f∈xs, f∈files) (prev head : Ptr) :
      Linked m prev head xs → Linked k prev head xs := by
    induction xs generalizing prev head with
    | nil => exact id
    | cons f tail ih =>
      rintro ⟨eq,back,next⟩
      have rep : Musl.Stdio.Exit.Represented files f.ptr := .inr (.inr (.inr ⟨f,sub f (.head _),rfl⟩))
      refine ⟨eq,(fields _ rep 104 64 (by decide)).trans back,?_⟩
      rw [fields _ rep 112 64 (by decide)]
      exact ih (fun g hg => sub g (.tail _ hg)) _ _ next
  refine ⟨h.list,rd h.head,wr h.headWritable,?_,?_,⟨rd h.flag.1,(globals _ 8 (by decide)).trans h.flag.2⟩,
    h.stderr.ofFields view (fields _ (.inr (.inr (.inl rfl)))),?_,?_⟩
  · rw [globals ListAdd.head 64 (by decide)]
    exact links _ (fun _ h => h) _ _ h.links
  · intro r hr
    refine ⟨rd (h.refs r hr).1,(globals _ 64 ?_).trans (h.refs r hr).2⟩
    simp only [Musl.Stdio.Exit.refs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> decide
  · intro p hp
    obtain ⟨kind,rep⟩ := h.objects p hp
    exact ⟨kind,rep.ofFields view (fields p hp)⟩
  · intro p hp
    obtain ⟨access,drained,consumed⟩ := h.windows p hp
    refine ⟨WriteRequest.fileAccessOfSpace access view,?_,?_⟩
    · exact (fields p hp 40 64 (by decide)).trans (drained.trans (fields p hp 56 64 (by decide)).symm)
    · exact (fields p hp 8 64 (by decide)).trans (consumed.trans (fields p hp 16 64 (by decide)).symm)


private theorem quietAfterExpiry {s : KernelState} {tid} (quiet : ReachableTimersQuiet s tid)
    (file st dl tm) : ReachableTimersQuiet {s with external := expiredKernel s.external file st dl tm} tid := by
  intro fd f ts deadline found target armed
  apply quiet fd f ts deadline _ target armed
  unfold LinuxUserPrelude.descriptorFile? at found ⊢
  have tasks : (expiredKernel s.external file st dl tm).task? tid = s.external.task? tid := rfl
  have fds (id) : (expiredKernel s.external file st dl tm).fileTable? id=s.external.fileTable? id := rfl
  simp only [tasks,fds] at found
  cases t : s.external.task? tid <;> simp [t] at found ⊢
  rename_i task
  cases tbl : s.external.fileTable? task.fileTable <;> simp [tbl] at found ⊢
  rename_i table
  cases d : table.descriptors[fd]? <;> simp [d] at found ⊢
  rename_i entry
  have test : isArmed f = true := by simp [isArmed,target,armed]
  have hit : (armedTimers (expiredKernel s.external file st dl tm))[entry.openFileId]? = some f := by
    simp [armedTimers,found,test]
  have erased := (armedTimers_expired s.external file st dl tm).getElem?_eq (k:=entry.openFileId)
  rw [hit] at erased
  by_cases same : file = entry.openFileId
  · rw [same] at erased
    simp at erased
  · rw [Std.TreeMap.getElem?_erase] at erased
    simp [same] at erased
    unfold armedTimers at erased
    rw [Std.TreeMap.getElem?_filter'] at erased
    cases old : s.external.openFiles.openFiles[entry.openFileId]? <;>
      simp [old] at erased
    rename_i obj
    cases on_ : isArmed obj <;> simp [on_,Option.filter] at erased ⊢
    exact erased.symm

private theorem quietAfterStore {s t : KernelState} {tid} (quiet : ReachableTimersQuiet s tid)
    (store : NativeStore s.external t.external) : ReachableTimersQuiet t tid := by
  have tables {a b : KernelData} (h : NativeStore a b) :
      b.tasks=a.tasks ∧ b.fileTables=a.fileTables ∧ b.openFiles=a.openFiles := by
    induction h with
    | same => exact ⟨rfl,rfl,rfl⟩
    | write ptr val wr =>
      obtain ⟨_,eq⟩ := (KeptBytes.store _ ptr val).eq
      rw [eq]; exact ⟨rfl,rfl,rfl⟩
    | trans _ _ first last => exact ⟨last.1.trans first.1,last.2.1.trans first.2.1,last.2.2.trans first.2.2⟩
  obtain ⟨tasks,fds,files⟩ := tables store
  intro fd f ts dl found
  apply quiet fd f ts dl
  simpa only [LinuxUserPrelude.descriptorFile?,KernelData.task?,KernelData.fileTable?,tasks,fds,files] using found

/-- Facts supplied at the return of fprintf or fwrite. The RSP and FS are the
builder's restored registers. The heap FILE, when present, stays outside the
exit scratch and the two writable destructor globals. -/
structure DiagnosticReturn (l : Launch) (d : Build.Failure) (fp : Ptr)
    (v : Regs) (m : KernelData) (above : Nat) : Prop where
  window : Calls.Window m (word v 4) 2216 above
  floor : 0x419000 ≤ (word v 4).toNat-2216
  fs : word v 53=0x418078
  self : Readable m 0x418078 8 ∧ memLoad m 0x418078 64=0x418078
  files : ExitFileTable (diagnosticFiles d fp) m
  heapApart : d=.short → ∀ z∈([(0x417328,4),(Crt.Dtor.completed,1),
    (word v 4-2216,2216)] : List Range), NumDisjoint z (fp,Musl.Stdio.fileBytes)
  shutdown : ExitReads m
  tid : memLoad m 0x4180a8 32=BitVec.ofNat 32 l.tid.val


/-- The two-instruction status-one call and its entire kernel continuation.
A timer can expire on either side of the push. The caller supplies the FILE,
TLS and shutdown words once, at the return from printing the diagnostic. -/
theorem diagnosticStatusOne {l : Launch} {d fp v m above} (outer : Build.Frames)
    (post : DiagnosticReturn l d fp v m above) {x : State image}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (Build.block d.label d.body v m outer))
    (travel : TravelReady l x.machine) (timers : ReachableTimersQuiet x.machine l.tid)
    (space : ∃ sp, m.currentSpace?=some sp) :
    ExitPath l x.machine (165+armedCount x.machine.external) := by
  let out := Build.pushed v m d.guard
  have wr := post.window.writeAt (k:=8) (n:=8) (by decide) (by decide)
  obtain ⟨a,t,entered,steps,status,rsp,kept⟩ := diagnosticExitCall d v m outer wr
  let frames := Build.frames (d.label+1) d.guard outer
  let atExit := fun k => LinuxUserProofs.Musl.ExitProof.exitAt 0 (Fn.exit.b0 place_exit) a k frames
  have entry (k) : Thread.enterFn image "exit" a k frames=some (atExit k) := by
    rw [Thread.enterFn_of_func Llama2c.Exit.func_exit]; rfl
  have span := (exitBlock d).span Build.lookup steps (by cases d <;> decide)
  have exactEntry : t=atExit out := Option.some.inj (entered.symm.trans (entry out))
  let endAt := fun u : Thread KernelData => u=atExit u.cursor.store ∧
    u.cursor.store.currentSpace?=out.currentSpace? ∧ u.cursor.store.backing=out.backing
  obtain ⟨n,le,walk⟩ := span.withTail (k:=0) (endAt:=endAt)
    (.stop (by rw [exactEntry]; exact ⟨rfl,rfl,rfl⟩))
  have changeStore : KeptBytes m out [(Build.slot v,8)] := KeptBytes.store m _ d.guard
  have slotNat : (Build.slot v).toNat=(word v 4).toNat-8 := post.window.at_ (k:=8) (by decide)
  have baseNat : (word v 4-2216).toNat=(word v 4).toNat-2216 := post.window.base
  have floor := post.floor
  have low := post.window.low
  have argFS : word a 53=0x418078 :=
    (congrArg (Value.get 64) (kept ⟨53,by decide⟩ (by decide))).trans post.fs
  apply walk.toCutKeeping (Q:=fun s => ReachableTimersQuiet s l.tid) _ (fun h w => quietAfterStore h w)
    (fun dl tm h _ _ => quietAfterExpiry h _ _ dl tm) (suffix:=163) _ ag run travel timers _ (by omega)
  · rintro u f st dl tm ⟨at_,sp,back⟩
    exact ⟨congrArg (fun u : Thread KernelData => u.withStore (expiredKernel u.cursor.store f st dl tm)) at_,sp,back⟩
  · rintro y u agrees running ready quiet ⟨at_,sp,back⟩
    let k := u.cursor.store
    have unchanged (addr bits) : memLoad k addr bits=memLoad out addr bits := Musl.memLoad_of_memory sp back _ _
    have view : Memory.space k=Memory.space m := (congrArg (·.getD {}) sp).trans changeStore.space
    have rd {a n} (r : Readable m a n) : Readable k a n := ⟨r.1,Accessible.of_space' view r.2⟩
    have preserve {a bits} (bound : a.toNat+bits/8≤Memory.userLimit) (gap : NumDisjoint (a,bits/8) (Build.slot v,8)) :
        memLoad k a bits=memLoad m a bits := by
      refine (unchanged _ _).trans (changeStore.load_disj post.window.injective bound ?_)
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨wr.1,gap⟩
    have globals (a : Ptr) (bits : Nat) (h : a.toNat+bits/8≤0x419000) : memLoad k a bits=memLoad m a bits :=
      preserve (Nat.le_trans h (by decide)) (.inl (by change a.toNat+bits/8≤(Build.slot v).toNat; omega))
    have hole {f : OpenFileSlot} (member : f∈diagnosticFiles d fp) :
        ∀ z∈([(0x417328,4),(Crt.Dtor.completed,1),(word v 4-2216,2216)] : List Range),
          NumDisjoint z (f.ptr,Musl.Stdio.fileBytes) := by
      cases d with
      | openFile => exact nomatch member
      | short => exact List.mem_singleton.mp member ▸ post.heapApart rfl
    have away {p : Ptr} (h : Musl.Stdio.Exit.Represented (diagnosticFiles d fp) p) :
        NumDisjoint (p,Musl.Stdio.fileBytes) (Build.slot v,8) := by
      rcases h with rfl|rfl|rfl|⟨f,member,rfl⟩
      all_goals first
        | (left; change _ ≤ (Build.slot v).toNat; rw [slotNat]; apply Nat.le_trans (m:=0x419000) (by decide); omega)
        | (have sep := hole member (word v 4-2216,2216) (by simp)
           change (word v 4-2216).toNat+2216≤f.ptr.toNat ∨ f.ptr.toNat+Musl.Stdio.fileBytes≤(word v 4-2216).toNat at sep
           change f.ptr.toNat+Musl.Stdio.fileBytes≤(Build.slot v).toNat ∨ (Build.slot v).toNat+8≤f.ptr.toNat
           omega)
    have fields (p : Ptr) (represented : Musl.Stdio.Exit.Represented (diagnosticFiles d fp) p)
        (off bits : Nat) (fit : off+bits/8≤Musl.Stdio.fileBytes) :
        field k p off bits=field m p off bits := by
      have bound := (post.files.windows p represented).1.read.1
      change p.toNat+Musl.Stdio.fileBytes≤Memory.userLimit at bound
      have pointer : (p+BitVec.ofNat 64 off).toNat=p.toNat+off := by
        rw [BitVec.toNat_add,BitVec.toNat_ofNat]
        have user : Memory.userLimit<2^64 := by decide
        rw [Nat.mod_eq_of_lt (show off<2^64 by omega),Nat.mod_eq_of_lt (by omega)]
      have gap := away represented
      change p.toNat+Musl.Stdio.fileBytes≤(Build.slot v).toNat ∨ (Build.slot v).toNat+8≤p.toNat at gap
      exact preserve (by rw [pointer]; omega) (by
        change _+bits/8≤(Build.slot v).toNat ∨ (Build.slot v).toNat+8≤_
        rw [pointer]; omega)
    let caller : Call := ⟨a,k⟩
    have spNat : caller.rsp.toNat=(word v 4).toNat-8 := (congrArg BitVec.toNat rsp).trans slotNat
    have win : Calls.Window k caller.rsp 2208 (above+8) := by
      change Calls.Window k (word a 4) _ _
      rw [rsp]; exact (post.window.lower (d:=8) (by decide)).of_space view
    have cells : ExitReads k := ⟨⟨rd post.shutdown.fini.1,(globals _ 64 (by decide)).trans post.shutdown.fini.2⟩,
      ⟨rd post.shutdown.weak.1,(globals _ 64 (by decide)).trans post.shutdown.weak.2⟩,
      ⟨rd post.shutdown.lock.1,(globals _ 32 (by decide)).trans post.shutdown.lock.2⟩,
      rd post.shutdown.tid,rd post.shutdown.flag⟩
    apply statusFromCall 1 (caller:=caller) (files:=diagnosticFiles d fp)
      (entry k) status (.inr rfl) (tableOfFields post.files view globals fields) win (by omega) argFS
      ⟨rd post.self.1,(globals _ 64 (by decide)).trans post.self.2⟩ _ cells ((globals _ 32 (by decide)).trans post.tid)
      (by obtain ⟨addr,atAddr⟩ := space
          obtain ⟨b,eq⟩ := changeStore.eq
          exact ⟨addr,sp.trans ((congrArg KernelData.currentSpace? eq).trans atAddr)⟩)
      quiet agrees (at_ ▸ running) ready
    intro f member z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact hole member _ (by simp)
    · exact hole member _ (by simp)
    · have sep := hole member (word v 4-2216,2216) (by simp)
      have depth : (caller.rsp-1024).toNat=caller.rsp.toNat-1024 := win.at_ (k:=1024) (by decide)
      change (caller.rsp-1024).toNat+1024≤f.ptr.toNat ∨ f.ptr.toNat+Musl.Stdio.fileBytes≤(caller.rsp-1024).toNat
      change (word v 4-2216).toNat+2216≤f.ptr.toNat ∨ f.ptr.toNat+Musl.Stdio.fileBytes≤(word v 4-2216).toNat at sep
      omega

end ProvableZdr.Llama2c.BuildTokenizer.Machine
