import ProvableZdr.Llama2c.BuildTokenizer.BuildCloseRecords
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenSpan
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadCall
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableContext
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainBytes

/-! The builder state at the public `fopen` entry reached by `openWalk`:
    - transport of `Concrete.StdioInv` and `BeforeFopen` across timer expiries;
    - transport of `TokFrame` across the 35 stores of `BytePieces.openRanges v`
      (the scores pointer, `sorted = 0`, the 32 byte-table vectors, and the
      CALL's return word at `entry RSP − 80`);
    - assembly of `OpenEntryFacts` from `TablesBack` and `OpenPos.atEntry`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.Calls
open Build.BytePieces

set_option maxRecDepth 16000

private noncomputable def fopenBytes :=
  chunkedRead Img.load1Section.bytes (fopenEntry.toNat - 0x401000) 4

private theorem fopenInside : ∀ x ∈ codeRange fopenEntry fopenBytes, x ∈ Img.code :=
  codeRange_sub_section (s := Img.load1Section) (.head _) (fopenEntry.toNat - 0x401000) 4
    rfl (by decide +kernel) (by decide +kernel) rfl

/-- `fopen`'s first instruction resumes from the physical state. -/
theorem fopenReentry {x : State Img.image} {tid u}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) (pc : x.machine.RIP = fopenEntry) :
    Reentry x.machine := by
  obtain ⟨task, found, user⟩ := run.user
  obtain ⟨_, cpl, ready, _⟩ := (ag.tasks tid _ run.position).user found user
  obtain ⟨⟨sid, resident, all_⟩, processor, syscall⟩ := ag.machine ⟨tid, _, run.position⟩
  obtain ⟨t, found', space⟩ := all_ tid _ run.position
  cases Option.some.inj (found'.symm.trans found)
  have code := codeIn_of_space run.current found space resident
  have clear : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    apply Bool.eq_false_iff.mpr
    intro repeats
    apply (ready.rep repeats).not_of_codeIn code (ib := fopenBytes)
    · decide +kernel
    · rw [pc]; exact fopenInside
    · decide +kernel
    · decide +kernel
  refine ⟨cpl, ready.threadReady clear, processor, syscall, ?_⟩
  intro img linked task' cur
  have taskAt : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?, run.current, found]
  cases Option.some.inj (taskAt.symm.trans cur)
  rw [space]
  unfold CodeInSpace at resident ⊢
  rwa [linked]

private theorem liveBlock2 :
    ∀ i ∈ ([0, 4, 5, 22, 53] : List Nat), (i, i) ∈ entryMap (Fn.build_tokenizer.live 2) := by
  decide +kernel

private theorem liveFopen :
    ∀ i ∈ ([4, 5, 22, 53] : List Nat), (i, i) ∈ entryMap (Fn.fopen.live 0) := by
  decide +kernel

/-- A live register of block 2 is the machine's. -/
theorem openVal {x : State image} {tid v} (active : AtThread tid x (openThread v x.machine.external))
    (i : Nat) (hi : i < Reg.count) (member : i ∈ ([0, 4, 5, 22, 53] : List Nat)) :
    (argsOf (Machine.ThreadContext.capture x.machine))[i] = v[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i (liveBlock2 i member)).2.symm

/-- A live register at `fopen`'s entry is the machine's. -/
theorem fopenVal {y : State image} {tid w m} (active : AtThread tid y (fopenTarget w m))
    (i : Nat) (hi : i < Reg.count) (member : i ∈ ([4, 5, 22, 53] : List Nat)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = w[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i (liveFopen i member)).2.symm

/-! ### Timer transport for `Concrete.StdioInv` and `BeforeFopen` -/

theorem concreteStdioExpire {l H s} (st : Concrete.StdioInv l s H)
    (e : Expiration) (armed : e.armed s.external) : Concrete.StdioInv l (e.atState s) H :=
  e.streams st armed st.noFiles

theorem concreteStdioTimers {l H} {s : KernelState} {k : KernelData}
    (st : Concrete.StdioInv l s H) (times : TimersExpired s.external k) :
    Concrete.StdioInv l {s with external := k} H := by
  generalize hs : s.external = a at times
  induction times generalizing s with
  | refl => subst hs; exact st
  | @expire a a' file opened state deadline time found target armed rest ih =>
    subst hs
    let e : Expiration := ⟨file, state, deadline, time⟩
    exact ih (s := e.atState s) (concreteStdioExpire st e ⟨opened, found, target, armed⟩) rfl

theorem concreteStdioSameStore {l H} {s s' : KernelState} (st : Concrete.StdioInv l s H)
    (ext : s'.external = s.external) : Concrete.StdioInv l s' H := by
  have pipes := st.endpoints.sameStore ext
  cases s; cases s'; cases ext
  exact { st with endpoints := pipes }

theorem kernelRoomTimers {a b : KernelData} {ptr : Ptr} {token : Bool}
    (r : OpenEntry.KernelRoom a ptr token) (times : TimersExpired a b) :
    Nonempty (OpenEntry.KernelRoom b ptr token) := by
  induction times with
  | refl => exact ⟨r⟩
  | expire tm found target armed rest ih =>
    exact ih { r with noKvm := noKvm_expiredKernel r.noKvm _ _ _ _ }

theorem BeforeFopen.timers {l entry J} {s : KernelState} {k : KernelData}
    (h : BeforeFopen l entry J s) (times : TimersExpired s.external k) :
    BeforeFopen l entry J {s with external := k} := by
  have rest := timers_rest times
  have pipes : k.pipes = s.external.pipes := by
    have h := congrArg KernelData.pipes rest
    exact h
  have load (a : BitVec 64) (n : Nat) : memLoad k a n = memLoad s.external a n :=
    Musl.memLoad_of_memory times.memory.1 times.memory.2.1 a n
  obtain ⟨room⟩ := h.openRoom
  refine ⟨concreteStdioTimers h.streams times, ?_, ?_, kernelRoomTimers room times, ?_, ?_⟩
  · exact h.pristine.ofFields
      (by simp only [Llama2c.pipeBytes, KernelData.pipe?, pipes])
      (by simp only [Llama2c.pipeBytes, KernelData.pipe?, pipes])
      (by simp only [Musl.Stdio.field, load]; exact h.pristine.empty)
      (fun f _ off _ => by simp only [Musl.Stdio.field, load])
  · have path := h.path
    unfold ParsedPath at path ⊢
    rw [←rest] at path
    exact path
  · have unm := h.unmapped
    rw [←rest] at unm
    exact unm
  · have z := h.zero
    rw [←rest] at z
    exact z

/-! ### Numeric geometry of `openRanges v` relative to main's stack root -/

private theorem openRangeNums {m : KernelData} {S : BitVec 64} {v : Regs}
    (w : Window m (S + 8 + 968) 32712 56)
    (v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72) (v5 : Llama2c.word v 5 = S + 8 + 368)
    {x : Range} (hx : x ∈ openRanges v) :
    x.1.toNat + x.2 ≤ Memory.userLimit ∧
    (((S + 8 + 968).toNat - 600 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ (S + 8 + 968).toNat - 56) ∨
      (x.1.toNat = (S + 8 + 968).toNat - 1056 ∧ x.2 = 8)) := by
  have low := w.low
  have high := w.high
  have slotEq : Build.slot v = (S + 8 + 968) - BitVec.ofNat 64 1056 := by
    change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega
  have objEq : Llama2c.word v 5 = (S + 8 + 968) - BitVec.ofNat 64 600 := by
    rw [v5]; bv_omega
  rcases Build.mainOpenRanges hx with ⟨off, n, fit, rfl⟩ | rfl
  · have addr : Llama2c.word v 5 + BitVec.ofNat 64 off = (S + 8 + 968) - BitVec.ofNat 64 (600 - off) := by
      have eq : (600 - off) + off = 600 := by omega
      have val := congrArg (BitVec.ofNat 64) eq
      rw [BitVec.ofNat_add] at val
      rw [objEq]; bv_omega
    have pos := w.at_ (k := 600 - off) (by omega)
    rw [←addr] at pos
    exact ⟨by dsimp only; rw [pos]; omega, .inl ⟨by dsimp only; rw [pos]; omega, by dsimp only; rw [pos]; omega⟩⟩
  · have pos := w.at_ (k := 1056) (by decide)
    rw [←slotEq] at pos
    exact ⟨by dsimp only; rw [pos]; omega, .inr ⟨pos, rfl⟩⟩

private theorem staticKeptOpen {m m' : KernelData} {S : BitVec 64} {v : Regs} {b : BitVec 64} {n : Nat}
    (w : Window m (S + 8 + 968) 32712 56) (floor : 0x419000 ≤ (S + 8 + 968).toNat - 32712)
    (v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72) (v5 : Llama2c.word v 5 = S + 8 + 368)
    (fr : KeptBytes m m' (openRanges v)) (hb : b.toNat + n / 8 ≤ 0x419000) :
    memLoad m' b n = memLoad m b n := by
  have limit : (0x419000 : Nat) ≤ Memory.userLimit := by decide
  have hb' : b.toNat + n / 8 ≤ Memory.userLimit := by omega
  apply fr.load hb'
  intro x hx
  obtain ⟨xhi, ⟨xlo, _⟩ | ⟨xlo, _⟩⟩ := openRangeNums w v4 v5 hx
  · exact w.injective.apart hb' xhi (.inl (by dsimp only; omega))
  · exact w.injective.apart hb' xhi (.inl (by dsimp only; omega))

private theorem frameWordKeptOpen {s s' : KernelState} {S : BitVec 64} {v : Regs} {d val : Nat}
    (w : Window s.external (S + 8 + 968) 32712 56)
    (v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72) (v5 : Llama2c.word v 5 = S + 8 + 368)
    (fr : KeptBytes s.external s'.external (openRanges v))
    (small : d ≤ 48) (fits : val < 2 ^ 64) (sp : (S + 8 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit)
    (word : Composition.Word s (S - BitVec.ofNat 64 d) 8 val) : Composition.Word s' (S - BitVec.ofNat 64 d) 8 val := by
  have addr : S - BitVec.ofNat 64 d = (S + 8 + 968) - BitVec.ofNat 64 (976 + d) := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [addr] at word ⊢
  have read := w.readAt (k := 976 + d) (n := 8) (by omega) (by omega)
  have pos := w.at_ (k := 976 + d) (by omega)
  have low := w.low
  apply keepPhysicalWord fits read (fr.readable read) (by rw [pos]; omega) _ word
  apply fr.load read.1
  intro x hx
  obtain ⟨xhi, ⟨xlo, _⟩ | ⟨xlo, xsz⟩⟩ := openRangeNums w v4 v5 hx
  · exact w.injective.apart read.1 xhi (.inl (by dsimp only; rw [pos]; omega))
  · exact w.injective.apart read.1 xhi (.inr (by dsimp only; rw [pos]; omega))

/-- All 35 stores of blocks 2–6 (`openRanges v`) keep every byte of `frameKeep s₀`. -/
theorem frameKeepOpen {l H} {s₀ : KernelState} {m m' : KernelData} {v : Regs}
    (slot : TokenizerSlot l H s₀) (w : Window m (reg s₀ .rsp + 8 + 968) 32712 56)
    (v4 : Llama2c.word v 4 = reg s₀ .rsp - BitVec.ofNat 64 72)
    (v5 : Llama2c.word v 5 = reg s₀ .rsp + 8 + 368)
    (fr : KeptBytes m m' (openRanges v)) :
    BytesKept m m' (frameKeep s₀) := by
  have hU : Memory.userLimit = 2 ^ 47 := rfl
  let S := reg s₀ .rsp
  have e1 : S + 8 = (S + 8 + 968) - BitVec.ofNat 64 968 := by bv_omega
  have e2 : S + 8 + 912 = (S + 8 + 968) - BitVec.ofNat 64 56 := by bv_omega
  have e3 : S + 8 - 1729 = (S + 8 + 968) - BitVec.ofNat 64 2697 := by bv_omega
  have e4 : S + 8 - 1217 = (S + 8 + 968) - BitVec.ofNat 64 2185 := by bv_omega
  have n1 := w.at_ (k := 968) (by decide)
  have n2 := w.at_ (k := 56) (by decide)
  have n3 := w.at_ (k := 2697) (by decide)
  have n4 := w.at_ (k := 2185) (by decide)
  rw [←e1] at n1; rw [←e2] at n2; rw [←e3] at n3; rw [←e4] at n4
  have low := w.low
  have top : (reg s₀ .rsp + 8 + 968).toNat + 56 ≤ 2 ^ 47 - 4096 := slot.top
  have floor : 0x419000 ≤ (reg s₀ .rsp + 8 + 968).toNat - 32712 := slot.layout.stackBase
  have high : (reg s₀ .rsp + 8 + 968).toNat ≤ (memLoad s₀.external (reg s₀ .rsp + 8 + 8) 64).toNat := slot.argvHigh
  dsimp only [S] at n1 n2 n3 n4
  have read := slot.mode.argument.2.1.1
  rw [show ProvableZdr.Llama2c.Main.Mode.Test.chat.bytes.length + 1 = 5 by decide +kernel, hU] at read
  intro r hr i hi
  have apartR : r.1.toNat + r.2 ≤ Memory.userLimit ∧
      ∀ x ∈ openRanges v, NumDisjoint r x := by
    have num (x : Range) (hx : x ∈ openRanges v) := openRangeNums w v4 v5 hx
    simp only [frameKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by dsimp only; rw [hU, n1]; omega, fun x hx => ?_⟩
      obtain ⟨_, ⟨xlo, _⟩ | ⟨xlo, xsz⟩⟩ := num x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n1] <;> omega
    · refine ⟨by dsimp only; rw [hU, n2]; omega, fun x hx => ?_⟩
      obtain ⟨_, ⟨_, xhi⟩ | ⟨xlo, xsz⟩⟩ := num x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n2] <;> omega
    · refine ⟨by dsimp only; rw [hU]; exact read, fun x hx => ?_⟩
      obtain ⟨_, ⟨_, xhi⟩ | ⟨xlo, xsz⟩⟩ := num x hx <;> unfold NumDisjoint <;> dsimp only <;> omega
    · have lit : (ProvableZdr.Llama2c.Main.Mode.Test.generate.literal).toNat = 0x4130ed := rfl
      refine ⟨by dsimp only; rw [hU, lit]; omega, fun x hx => ?_⟩
      obtain ⟨_, ⟨xlo, _⟩ | ⟨xlo, _⟩⟩ := num x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [lit] <;> omega
    · have lit : (ProvableZdr.Llama2c.Main.Mode.Test.chat.literal).toNat = 0x413104 := rfl
      refine ⟨by dsimp only; rw [hU, lit]; omega, fun x hx => ?_⟩
      obtain ⟨_, ⟨xlo, _⟩ | ⟨xlo, _⟩⟩ := num x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [lit] <;> omega
    · refine ⟨by dsimp only; rw [hU, n3]; omega, fun x hx => ?_⟩
      obtain ⟨_, ⟨xlo, _⟩ | ⟨xlo, _⟩⟩ := num x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n3] <;> omega
    · refine ⟨by dsimp only; rw [hU, n4]; omega, fun x hx => ?_⟩
      obtain ⟨_, ⟨xlo, _⟩ | ⟨xlo, _⟩⟩ := num x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n4] <;> omega
  obtain ⟨rhi, rdisj⟩ := apartR
  have pos : (r.1 + BitVec.ofNat 64 i).toNat = r.1.toNat + i := toNat_add_ofNat rhi hi
  apply fr.bytes _ (by rw [pos]; omega)
  intro x hx
  have xhi := (openRangeNums w v4 v5 hx).1
  apply w.injective.apart (by rw [pos]; omega) xhi
  rcases rdisj x hx with left | right
  · exact .inl (by dsimp only at left ⊢; rw [pos]; omega)
  · exact .inr (by dsimp only at right ⊢; rw [pos]; omega)

/-- **The builder's frame across blocks 2–6 and the `fopen` push.** -/
theorem TokFrame.openWrites {l entry H₀ ds J} {s s' : KernelState} {v : Regs}
    (old : TokFrame l entry H₀ ds J s (depth := 72))
    (regs : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078)
    (stored : s'.external = openedMem v s.external)
    (v4 : Llama2c.word v 4 = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 72)
    (v5 : Llama2c.word v 5 = reg (atPrefix l entry) .rsp + 8 + 368)
    (rsp : reg s' .rsp = reg s .rsp - 8) (rbp : reg s' .rbp = reg s .rbp)
    (fs : Llama2c.word (argsOf (Machine.ThreadContext.capture s')) 53 =
      Llama2c.word (argsOf (Machine.ThreadContext.capture s)) 53)
    (df : (argsOf (Machine.ThreadContext.capture s'))[22].get 1 =
      (argsOf (Machine.ThreadContext.capture s))[22].get 1)
    (reentry : Reentry s') (init : J.ctx.initDone ≠ 0)
    (bank : BytesKept s.external s'.external (frameKeep (atPrefix l entry)))
    (top : (reg (atPrefix l entry) .rsp + 8 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit) :
    TokFrame l entry H₀ ds J s' 80 := by
  let S := reg (atPrefix l entry) .rsp
  have fr : KeptBytes s.external s'.external (openRanges v) := stored ▸ openFrame v s.external
  have w := old.heap.window
  have floor := old.layout.stackBase
  have static {b : BitVec 64} {n : Nat} (hb : b.toNat + n / 8 ≤ 0x419000) :
      memLoad s'.external b n = memLoad s.external b n :=
    staticKeptOpen w floor v4 v5 fr hb
  have readS {b : BitVec 64} {n : Nat} (r : Readable s.external b n) : Readable s'.external b n := fr.readable r
  obtain ⟨backing, eq⟩ := fr.eq
  refine {
    rsp := by rw [rsp, old.rsp]; bv_omega
    rbp := rbp.trans old.rbp
    saved := fun save member =>
      frameWordKeptOpen w v4 v5 fr (by revert member save; decide) (BitVec.isLt _) top (old.saved save member)
    ret := by
      have := frameWordKeptOpen (d := 0) (val := 0x401220) w v4 v5 fr (by decide) (by decide) top (by simpa using old.ret)
      simpa using this
    fs := fs.trans old.fs
    df := df.trans old.df
    heap := old.heap.keptSafe init fr (fun x hx =>
      old.heap.windowSafe (mainCaller_rsp (atPrefix l entry) ▸ Build.mainOpenWrites regs (by decide) hx))
    layout := old.layout
    kept := fun r hr i hi => (bank r hr i hi).trans (old.kept r hr i hi)
    built := old.built.stored bank fr
    fresh := old.fresh
    row := old.row
    walk := old.walk
    kernel := kernelOnMain old.kernel (by rw [eq]) fr.nextPage
    reentry := reentry
    shutdown := ⟨⟨readS old.shutdown.fini.1, (static (by decide)).trans old.shutdown.fini.2⟩,
      ⟨readS old.shutdown.weak.1, (static (by decide)).trans old.shutdown.weak.2⟩,
      ⟨readS old.shutdown.lock.1, (static (by decide)).trans old.shutdown.lock.2⟩,
      readS old.shutdown.tid, readS old.shutdown.flag⟩
    tid := (static (by decide)).trans old.tid
    auxv := fun z => absurd z init
    beforeChat := old.beforeChat.ofFields (static (by decide)) (static (by decide)) (static (by decide)) }

private theorem openRangesWritable {m : KernelData} {v : Regs}
    (room : Room m (Llama2c.word v 5)) (push : Writable Img.code m (Build.slot v) 8) :
    ∀ r ∈ openRanges v, Writable Img.code m r.1 r.2 := by
  have wrVec (i : Nat) (hi : i < 32) : Writable Img.code m (dest (Llama2c.word v 5) i) 16 :=
    room.dest ⟨i, hi⟩
  have wrCopies (i n : Nat) (fit : i + n ≤ 32) : ∀ r ∈ ranges (Llama2c.word v 5) i n, Writable Img.code m r.1 r.2 := by
    induction n generalizing i with
    | zero => intro r hr; simp [ranges] at hr
    | succ n ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | rest
      · exact wrVec i (by omega)
      · exact ih (i + 1) (by omega) r rest
  intro r hr
  unfold openRanges initialRanges at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((((a | b) | c) | d) | e) | last
  · rcases a with (rfl | rfl | rfl | rfl) | more
    · exact room.scores
    · exact wrVec 0 (by decide)
    · exact room.sorted
    · exact wrVec 1 (by decide)
    · exact wrCopies 2 3 (by decide) r more
  · exact wrCopies 5 7 (by decide) r b
  · exact wrCopies 12 7 (by decide) r c
  · exact wrCopies 19 7 (by decide) r d
  · exact wrCopies 26 6 (by decide) r e
  · exact last ▸ push

/-- **The builder state at the public `fopen` entry.** From `TablesBack` at
    block 2, the walk's expiries to `k`, and the 35 stores of blocks 2–6,
    the reached state `y` satisfies `OpenEntryFacts`. -/
theorem openCallState {l entry H₀ start J x tables v p k w y}
    (cut : CutState l .tokenizer entry H₀)
    (h : TablesBack l entry H₀ start J x tables)
    (run₀ : Running x l.tid (openThread v x.machine.external))
    (regs : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078)
    (room : Room k (Llama2c.word v 5)) (push : Writable Img.code k (Build.slot v) 8)
    (times : TimersExpired x.machine.external k) (args : OpenArgs v w)
    (outside : OutsidePrefix l start p) (state : atPrefix l (start ++ p) = y.machine)
    (stored : y.machine.external = openedMem v k)
    (active : AtThread l.tid y (fopenTarget w (openedMem v k))) :
    OpenEntryFacts l entry H₀ (start ++ p) J y v w k tables := by
  have act0 : AtThread l.tid x (openThread v x.machine.external) := ⟨h.agrees, run₀⟩
  let g : KernelState := {x.machine with external := k}
  let S := reg (atPrefix l entry) .rsp
  obtain ⟨moved, _⟩ := h.frame.timers h.physical.safe times
  have physG : AllocatorReplies.PhysicalFacts l g := PhysicalFacts.timers h.physical times
  have yv (i : Nat) (hi : i < Reg.count) (m : i ∈ ([4, 5, 22, 53] : List Nat)) := fopenVal active i hi m
  have xv (i : Nat) (hi : i < Reg.count) (m : i ∈ ([0, 4, 5, 22, 53] : List Nat)) := openVal act0 i hi m
  have rspY : reg y.machine .rsp = Llama2c.word w 4 :=
    (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (yv 4 (by decide) (by decide)))
  have rspX : reg x.machine .rsp = Llama2c.word v 4 :=
    (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (xv 4 (by decide) (by decide)))
  have rbpX : reg x.machine .rbp = Llama2c.word v 5 :=
    (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (xv 5 (by decide) (by decide)))
  have rbpY : reg y.machine .rbp = reg x.machine .rbp :=
    (argsOf_get64 _ 5 (by decide)).symm.trans ((congrArg (Value.get 64) ((yv 5 (by decide) (by decide)).trans
      ((args.saved.get 5 (by decide) (by decide)).trans (xv 5 (by decide) (by decide)).symm))).trans
      (argsOf_get64 _ 5 (by decide)))
  have fs : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 =
      Llama2c.word (argsOf (Machine.ThreadContext.capture x.machine)) 53 := by
    change Value.get 64 _ = Value.get 64 _
    rw [yv 53 (by decide) (by decide), xv 53 (by decide) (by decide), args.saved.get 53 (by decide) (by decide)]
  have df : (argsOf (Machine.ThreadContext.capture y.machine))[22].get 1 =
      (argsOf (Machine.ThreadContext.capture x.machine))[22].get 1 := by
    rw [yv 22 (by decide) (by decide), xv 22 (by decide) (by decide), args.saved.get 22 (by decide) (by decide)]
  have v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72 := rspX.symm.trans h.frame.rsp
  have v5 : Llama2c.word v 5 = S + 8 + 368 := rbpX.symm.trans h.frame.rbp
  have rsp : reg y.machine .rsp = reg x.machine .rsp - 8 := by
    rw [rspY, args.stack]; change Llama2c.word v 4 - 8 = _; rw [rspX]
  have own := moved.built.owns 9 (by decide)
  have init : J.ctx.initDone ≠ 0 := by
    rcases own with zero | ⟨_, owned⟩
    · exact (moved.built.classifier zero).elim
    · exact initOfAlloc moved.heap.inv owned
  have re := fopenReentry active.agrees active.running (ripOfPc active.agrees active.running
    (show Thread.pc image (fopenTarget w (openedMem v k)) = some fopenEntry from rfl))
  have fr : KeptBytes k y.machine.external (openRanges v) := stored ▸ openFrame v k
  have bank : BytesKept g.external y.machine.external (frameKeep (atPrefix l entry)) :=
    frameKeepOpen cut.extra.1 moved.heap.window v4 v5 fr
  have frame80 : TokFrame l entry H₀ (start ++ p) J y.machine 80 :=
    (moved.openWrites (s' := y.machine) regs stored v4 v5 rsp rbpY fs df re init bank cut.extra.1.top).travel
      (outsideGap outside)
  have closedStart := h.frame.outside cut.closed
  have gap := OrdinaryTravel.noReturn outside.noEntry closedStart.noCrossing
  have heapY : HeapAt l (start ++ p) J :=
    heapOnMain h.heap gap (by rw [state]; exact frame80.heap.inv)
  have censusY : FrontBound l (start ++ p) 2 := Llama2c.MapWeights.PageAllowance.travel h.receipts gap
  have files : Files k y.machine.external :=
    filesKept ⟨physG.apart, rfl, fun _ _ _ _ => rfl⟩ fr (openRangesWritable room push)
  obtain ⟨b, eqb⟩ := fr.eq
  have store : y.machine.external = {g.external with backing := y.machine.external.backing} := by
    rw [eqb]
  have space : Memory.space y.machine.external = Memory.space g.external := by rw [store]; rfl
  have pages : y.machine.external.backing.nextPage = g.external.backing.nextPage := fr.nextPage
  have physY : AllocatorReplies.PhysicalFacts l y.machine :=
    physG.backing store ⟨files.2.1, files.2.2⟩
      ⟨fun q hq => pages ▸ physG.space.allocated.files q (files.2.1 ▸ hq),
       fun a q off found => pages ▸ physG.space.allocated.mapped a q off (space ▸ found)⟩
      files.1
  have filesK : BeforeFopen l entry J {y.machine with external := k} := by
    have bf := h.files.timers times
    exact ⟨concreteStdioSameStore bf.streams rfl, bf.pristine.sameStore rfl, bf.path, bf.openRoom,
      bf.unmapped, bf.zero⟩
  have kept := Build.mainAllocationsStack moved.layout moved.heap.inv moved.heap.window fr
    (fun _ hx => mainCaller_rsp (atPrefix l entry) ▸ Build.mainOpenWrites regs (by decide) hx)
  have memory : FrontMemory (atPrefix l entry) H₀ y.machine.external := by
    refine ⟨?_, fr.readable (readableTimers h.memory.gs.1 times),
      (staticKeptOpen moved.heap.window moved.layout.stackBase v4 v5 fr (by decide)).trans
        ((Musl.memLoad_of_memory times.memory.1 times.memory.2.1 _ _).trans h.memory.gs.2)⟩
    intro r hr i hi
    exact (kept r (h.retained _ hr) i hi).trans
      ((congrArg (fun m : KernelData => memByte m _) (timers_rest times)).trans (h.memory.bytes r hr i hi))
  exact ⟨frame80, heapY, physY, filesK, h.account, censusY, h.ownership, args, stored, memory⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
