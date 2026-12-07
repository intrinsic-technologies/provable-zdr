import ProvableZdr.Gate.Contracts.Attempt.Derive
import LinuxUserProofs.Memory.Location
import LinuxUserProofs.Step.Tasks
import LinuxUserProofs.VM.KvmRelease
import LinuxUserProofs.VM.Reply
import ProvableZdr.Gate.LinuxLemmas.Syscall

/-! The kernel's wait4 reap on one accepted edge (`WaitReapStep`).

PID 1's `wait4(tid, status, 0, NULL)` that returns `tid` reaped a process that was in the table
with a published status, and stored that status's 32-bit word at `status`.

The handler part (`wait_reap_run`, `wait_run_frame`) is about `Wait4.resume (.pid tid) status 0`,
which both the first call and a resumed wait run: a run that returns `tid` found `tid`'s zombie and
copied its status word to `status` as its last change to the kernel. The edge part lifts it through
the engine: `wait_reply_case` for a reply to the pending call (seccomp, the catalog, the driver
release, `growingStacks`, completion with signal delivery) and `wait_resume_case` for a resumed
blocked wait (`resumeStep` as the current task, parking PID 1 with the value). Both end in
`reap_of_run`, which reads the stored word back from PID 1's memory. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls

set_option quotPrecheck false
local notation "DoWait" => privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait
local notation "StatusWord" => privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord
local notation "ReadUsage" => LinuxUser.Syscalls.Wait4.UsageChoice.read
local notation "CheckStackGrowthFor" => privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor

expose_eqn LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait as doWait_def
expose_eqn LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord as statusWord_def
expose_public_eqn LinuxUser.Syscalls.Wait4.UsageChoice.read as readUsage_def
expose_eqn LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor as checkStackGrowthFor_def

/-! ### Runs of the handler's steps -/

theorem run_bind_ok {α β : Type} {a : SysM α} {f : α → SysM β} {ctx after : Context} {v : β}
    (h : (a >>= f).run ctx = .ok (v, after)) : ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .ok (v, after) := by
  rw [StateT.run_bind] at h
  cases ha : a.run ctx with
  | error e => rw [ha] at h; cases h
  | ok p =>
    obtain ⟨x, mid⟩ := p
    rw [ha] at h
    exact ⟨x, mid, rfl, h⟩

/-- A step that leaves the kernel as it found it. -/
def KeepsKernel {α : Type} (a : SysM α) : Prop :=
  ∀ ctx v mid, a.run ctx = .ok (v, mid) → mid.kernel = ctx.kernel

namespace KeepsKernel

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (ha : KeepsKernel a) (hf : ∀ x, KeepsKernel (f x)) :
    KeepsKernel (a >>= f) := by
  intro ctx v after run
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok run
  rw [hf x mid v after r2, ha ctx x mid r1]

theorem pure {α : Type} (x : α) : KeepsKernel (Pure.pure x : SysM α) := by
  intro ctx v mid run; cases run; rfl

theorem throw {α : Type} (e : Stop) : KeepsKernel (MonadExcept.throw e : SysM α) := by
  intro ctx v mid run; cases run

theorem readAnswer : KeepsKernel Syscalls.readAnswer := by
  intro ctx v mid run
  unfold Syscalls.readAnswer at run
  obtain ⟨c, mid', r1, r2⟩ := run_bind_ok run
  cases r1
  split at r2
  · cases r2
  · obtain ⟨_, m2, r3, r4⟩ := run_bind_ok r2
    cases r3; cases r4; rfl

theorem get : KeepsKernel (MonadState.get : SysM Context) := by
  intro ctx v mid run; cases run; rfl

end KeepsKernel

theorem readUsage_keeps : KeepsKernel ReadUsage := by
  rw [readUsage_def]
  have counter : KeepsKernel (do
      let .value n ← Syscalls.readAnswer | MonadExcept.throw (Stop.input .invalid)
      if n ≥ 2^64 then MonadExcept.throw (Stop.input .invalid)
      return BitVec.ofNat 64 n : SysM (BitVec 64)) := by
    apply KeepsKernel.bind KeepsKernel.readAnswer
    intro answer
    cases answer <;> dsimp only <;> try apply KeepsKernel.throw
    split
    · apply KeepsKernel.throw
    · apply KeepsKernel.pure
  repeat (apply KeepsKernel.bind counter; intro)
  apply KeepsKernel.pure

namespace KeepsKernel

theorem modify {f : Context → Context} (h : ∀ c, (f c).kernel = c.kernel) :
    KeepsKernel (MonadState.modifyGet (fun c => ((), f c)) : SysM Unit) := by
  intro ctx v mid run; cases run; exact h ctx

theorem modify' {f : Context → Context} (h : ∀ c, (f c).kernel = c.kernel) :
    KeepsKernel (_root_.modify f : SysM Unit) := by
  intro ctx v mid run; cases run; exact h ctx

theorem dumpChoiceRead : KeepsKernel Wait4.DumpChoice.read := by
  unfold Wait4.DumpChoice.read
  apply bind readAnswer
  intro a
  split <;> first | apply throw | apply pure

theorem readSucceedsOr (e : Errno) : KeepsKernel (Syscalls.readSucceedsOr e) := by
  unfold Syscalls.readSucceedsOr
  apply bind readAnswer
  intro a
  split <;> first | apply throw | apply pure

end KeepsKernel

macro "keeps_base" : tactic => `(tactic| repeat' (first
  | apply KeepsKernel.pure
  | apply KeepsKernel.throw
  | apply KeepsKernel.get
  | apply KeepsKernel.readAnswer
  | apply KeepsKernel.readSucceedsOr
  | (apply KeepsKernel.modify'; intro c; rfl)
  | (apply KeepsKernel.modify; intro c; rfl)
  | (apply KeepsKernel.bind <;> try intro)
  | (dsimp only)
  | split))

theorem checkStackGrowthFor_keeps (task : Task) (access : AddressSpace.Access) (address length : Nat) :
    KeepsKernel (CheckStackGrowthFor task access address length) := by
  rw [checkStackGrowthFor_def]
  keeps_base

theorem checkUserAccess_keeps (access : AddressSpace.Access) (address length : Nat) :
    KeepsKernel (checkUserAccess access address length) := by
  unfold checkUserAccess checkUserAccessFor
  repeat' (first
    | exact checkStackGrowthFor_keeps _ _ _ _
    | apply KeepsKernel.pure
    | apply KeepsKernel.throw
    | apply KeepsKernel.get
    | (apply KeepsKernel.bind <;> try intro)
    | (dsimp only)
    | split)

/-- A completed four-byte store is the kernel's copy of its little-endian bytes. -/
theorem writeUser32_true {address : BitVec 64} {w : BitVec 32} {ctx mid : Context}
    (run : (writeUser32 address w).run ctx = .ok (true, mid)) :
    ctx.kernel.copyToUser address.toNat (littleEndianBytes w.toNat 4) = some mid.kernel := by
  unfold writeUser32 at run
  rw [LinuxLemmas.writeUserScalar_def] at run
  obtain ⟨_, m1, r1, run⟩ := run_bind_ok run
  have k1 := checkUserAccess_keeps _ _ _ ctx _ m1 r1
  obtain ⟨c2, m2, r2, run⟩ := run_bind_ok run
  cases r2
  dsimp only at run
  split at run
  · rename_i k stored
    obtain ⟨ok, m3, r3, run⟩ := run_bind_ok run
    have k3 := KeepsKernel.readSucceedsOr _ _ _ _ r3
    cases ok
    · simp only [Bool.not_false, ite_true] at run
      obtain ⟨_, m4, r4, run⟩ := run_bind_ok run
      cases run
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at run
      obtain ⟨_, m4, r4, run⟩ := run_bind_ok run
      cases r4; cases run
      rw [← k1]
      split at stored
      · exact stored
      · cases stored
  · obtain ⟨_, m3, r3, run⟩ := run_bind_ok run
    cases run

/-- The status words wait4 can store for an exit status (`Wait4.statusWord`): a core-producing
signal's word may carry `WCOREFLAG`. -/
def WordFor : ExitStatus → BitVec 32 → Prop
  | .exited code, w => w = BitVec.ofNat 32 (code <<< 8)
  | .killed sig false, w => w = BitVec.ofNat 32 sig
  | .killed sig true, w => w = BitVec.ofNat 32 sig ∨ w = BitVec.ofNat 32 (sig ||| 0x80)

theorem getCurrentTask_run {ctx mid : Context} {t : LinuxUser.Task}
    (run : getCurrentTask.run ctx = .ok (t, mid)) : mid = ctx ∧ ctx.kernel.currentTask? = some t := by
  unfold getCurrentTask at run
  obtain ⟨c, m, r1, run⟩ := run_bind_ok run
  cases r1
  split at run
  · rename_i v h; cases run; exact ⟨rfl, h⟩
  · cases run

theorem setKernel_run {k : KernelData} {ctx mid : Context} {u : Unit}
    (run : (setKernel k).run ctx = .ok (u, mid)) : mid.kernel = k := by
  cases run; rfl

theorem block_run {w : Wait} {ctx mid : Context} {o : Outcome}
    (run : (block w).run ctx = .ok (o, mid)) : o = .blocked := by
  unfold block at run
  obtain ⟨_, m1, _, run⟩ := run_bind_ok run
  obtain ⟨_, m2, _, run⟩ := run_bind_ok run
  cases run; rfl

theorem statusWord_spec {cd : Option Bool} {es : ExitStatus} {ctx mid : Context} {w : BitVec 32}
    (run : (StatusWord cd es).run ctx = .ok (w, mid)) : mid.kernel = ctx.kernel ∧ WordFor es w := by
  rw [statusWord_def] at run
  cases es with
  | exited code => cases run; exact ⟨rfl, rfl⟩
  | killed sig core =>
    cases core with
    | false => cases run; exact ⟨rfl, rfl⟩
    | true =>
      dsimp only at run
      cases cd with
      | some v =>
        simp only [pure_bind] at run
        cases run
        refine ⟨rfl, ?_⟩
        cases v
        · exact .inl rfl
        · exact .inr rfl
      | none =>
        obtain ⟨dumped, m1, r1, run⟩ := run_bind_ok run
        have k1 := KeepsKernel.dumpChoiceRead _ _ _ r1
        try simp only [pure_bind] at run
        cases run
        refine ⟨k1, ?_⟩
        cases dumped
        · exact .inr rfl
        · exact .inl rfl

theorem errno_ne_tid {e : Errno} {tid : Tid} (small : tid.val < pidMaxLimit) :
    e.result ≠ BitVec.ofNat 64 tid.val := by
  intro h
  have := congrArg BitVec.toNat h
  obtain ⟨v, h1, h2⟩ := e
  simp only [Errno.result, BitVec.toNat_ofInt, BitVec.toNat_ofNat] at this
  unfold pidMaxLimit at small
  have : (-Int.ofNat v) % ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) - v := by
    simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
    omega
  omega

theorem pure_returns_run {e v : BitVec 64} {ctx after : Context}
    (h : (Pure.pure (Outcome.returns e) : SysM Outcome).run ctx = .ok (.returns v, after)) : e = v ∧ after = ctx := by
  change Except.ok (Outcome.returns e, ctx) = Except.ok (Outcome.returns v, after) at h
  simp only [Except.ok.injEq, Prod.mk.injEq, Outcome.returns.injEq] at h
  exact ⟨h.1, h.2.symm⟩

/-- A run of the wait for `tid`'s group that returns `tid` reaped `tid`'s zombie and copied its
status word to `address` as its last change of the kernel. -/
theorem wait_reap_run {ctx after : Context} {tid : Tid} {address : BitVec 64}
    (ran : (Wait4.resume (.pid tid) address 0).run ctx = .ok (.returns (BitVec.ofNat 64 tid.val), after))
    (small : tid.val < pidMaxLimit) (nz : address ≠ 0) :
    ∃ p es, ctx.kernel.process? tid.toProcessId = some p ∧ p.exitStatus = some es ∧
      ∃ (cp : ProcessId) (f : Process → Process) (w : BitVec 32), WordFor es w ∧
        ((ctx.kernel.reapProcess tid.toProcessId).modifyProcess cp f).copyToUser address.toNat
          (littleEndianBytes w.toNat 4) = some after.kernel := by
  unfold Wait4.resume at ran
  rw [doWait_def] at ran
  obtain ⟨caller, m1, r1, ran1⟩ := run_bind_ok (a := getCurrentTask) ran
  clear ran
  obtain ⟨hm, _⟩ := getCurrentTask_run r1
  subst m1
  obtain ⟨c2, m2, r2, ran⟩ := run_bind_ok ran1
  clear ran1
  cases r2
  dsimp only at ran
  cases hp : ctx.kernel.process? tid.toProcessId with
  | none =>
    simp only [hp, Option.map_none, Option.toList_none, List.filter_nil, List.filterMap_nil,
      List.isEmpty_nil, ite_true] at ran
    exact absurd (pure_returns_run ran).1 (errno_ne_tid small)
  | some p =>
    simp only [hp, Option.map_some, Option.toList_some] at ran
    by_cases parent : (ctx.kernel.parentProcess? p == some caller.process) = true
    · simp only [List.filter_cons, parent, ite_true, List.filter_nil] at ran
      cases hs : p.exitStatus with
      | none =>
        simp only [hs, Option.map_none, List.filterMap_cons_none, List.filterMap_nil, List.isEmpty_cons,
          Bool.false_eq_true, ite_false] at ran
        cases block_run ran
      | some es =>
        simp only [List.filterMap_cons, hs, Option.map_some, List.filterMap_nil] at ran
        refine ⟨p, es, rfl, hs, ?_⟩
        obtain ⟨x, m3, r3, ran⟩ := run_bind_ok ran
        simp only [selectChild, List.isEmpty_nil, ite_true] at r3
        cases r3
        dsimp only at ran
        obtain ⟨own, m4, r4, ran⟩ := run_bind_ok ran
        have k4 := readUsage_keeps _ _ _ r4
        split at ran
        · obtain ⟨_, m5, r5, _⟩ := run_bind_ok ran
          cases r5
        · obtain ⟨_, m5, r5, ran⟩ := run_bind_ok ran
          have k5 := setKernel_run r5
          simp only [bne_iff_ne, ne_eq, nz, not_false_eq_true, decide_true, ite_true] at ran
          obtain ⟨w, m6, r6, ran⟩ := run_bind_ok ran
          obtain ⟨k6, word⟩ := statusWord_spec r6
          obtain ⟨b, m7, r7, ran⟩ := run_bind_ok ran
          cases b
          · simp only [Bool.not_false, ite_true] at ran
            exact absurd (pure_returns_run ran).1 (errno_ne_tid small)
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ran
            cases ran
            have := writeUser32_true r7
            rw [k6, k5] at this
            exact ⟨_, _, w, word, this⟩
    · simp only [List.filter_cons, parent, Bool.false_eq_true, ite_false, List.filter_nil,
        List.filterMap_nil, List.isEmpty_nil, ite_true] at ran
      exact absurd (pure_returns_run ran).1 (errno_ne_tid small)

/-! ### Reading the stored word back -/

theorem resolve_offset {space : AddressSpace} {addr : Nat} {m : AddressSpace.Mapping} {page offset : Nat}
    (res : space.resolve addr = some (m, page, offset)) : offset = addr % BackingStore.pageSize := by
  unfold AddressSpace.resolve at res
  cases mapped : space.mappingAt? addr with
  | none => simp [mapped] at res
  | some mapping =>
    cases backed : mapping.backing with
    | none => simp [mapped, backed] at res
    | some pg =>
      simp only [mapped, backed, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at res
      exact res.2.2.symm

theorem writeByte_read_self {space : AddressSpace} {b : BackingStore} {y : Nat} {v : UInt8}
    {m : AddressSpace.Mapping} {page offset : Nat} (res : space.resolve y = some (m, page, offset)) :
    (space.writeByte b y v).read page offset = v := by
  have inside : offset < BackingStore.pageSize := by rw [resolve_offset res]; exact Nat.mod_lt _ (by decide)
  unfold AddressSpace.writeByte
  rw [res]
  dsimp only
  rw [LinuxUserProofs.Memory.read_write _ _ _ _ _ _ inside inside]
  simp

theorem writeByte_read_other {space : AddressSpace} {b : BackingStore} {x y : Nat} {v : UInt8}
    {m : AddressSpace.Mapping} {page offset : Nat} (res : space.resolve y = some (m, page, offset))
    (ne : x % BackingStore.pageSize ≠ y % BackingStore.pageSize) :
    (space.writeByte b x v).read page offset = b.read page offset := by
  have off := resolve_offset res
  have inside : offset < BackingStore.pageSize := by rw [off]; exact Nat.mod_lt _ (by decide)
  unfold AddressSpace.writeByte
  cases rx : space.resolve x with
  | none => rfl
  | some cell =>
    obtain ⟨mx, px, ox⟩ := cell
    have offx := resolve_offset rx
    have insidex : ox < BackingStore.pageSize := by rw [offx]; exact Nat.mod_lt _ (by decide)
    dsimp only
    rw [LinuxUserProofs.Memory.read_write _ _ _ _ _ _ insidex inside]
    have : (px, ox) ≠ (page, offset) := by
      intro eq; simp only [Prod.mk.injEq] at eq; apply ne; rw [← offx, ← off, eq.2]
    simp [this]

/-- The bytes of a whole store within one page's span read back where they resolve. -/
theorem zipIdx_foldl_read {space : AddressSpace} {a i : Nat} {m : AddressSpace.Mapping} {page offset : Nat}
    (res : space.resolve (a + i) = some (m, page, offset)) :
    ∀ (bytes : List UInt8) (start : Nat) (b : BackingStore), start + bytes.length ≤ i + BackingStore.pageSize →
      i < start + BackingStore.pageSize →
      ((bytes.zipIdx start).foldl (fun backing (byte, off) => space.writeByte backing (a + off) byte) b).read page offset =
        if start ≤ i ∧ i < start + bytes.length then bytes[i - start]?.getD 0 else b.read page offset := by
  intro bytes
  induction bytes with
  | nil =>
    intro start b _ _
    simp only [List.zipIdx_nil, List.foldl_nil, List.length_nil, Nat.add_zero]
    rw [if_neg (by omega)]
  | cons x rest ih =>
    intro start b hlen hstart
    simp only [List.length_cons] at hlen
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
    rw [ih (start + 1) _ (by omega) (by omega)]
    by_cases si : start = i
    · subst si
      rw [if_neg (by omega), if_pos (by omega), Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      exact writeByte_read_self res
    · have ne : (a + start) % BackingStore.pageSize ≠ (a + i) % BackingStore.pageSize := by
        unfold BackingStore.pageSize at *
        omega
      by_cases inRest : start + 1 ≤ i ∧ i < start + 1 + rest.length
      · rw [if_pos inRest, if_pos ⟨by omega, by omega⟩]
        rw [show i - start = (i - (start + 1)) + 1 by omega, List.getElem?_cons_succ]
      · rw [if_neg inRest, if_neg (by omega), writeByte_read_other res ne]

theorem writeBytes_read {space : AddressSpace} {backing written : BackingStore} {a : Nat} {bytes : List UInt8}
    (stored : space.writeBytes backing a bytes = some written) (short : bytes.length ≤ BackingStore.pageSize)
    {i : Nat} (hi : i < bytes.length) {m : AddressSpace.Mapping} {page offset : Nat}
    (res : space.resolve (a + i) = some (m, page, offset)) : written.read page offset = bytes[i]?.getD 0 := by
  unfold AddressSpace.writeBytes at stored
  simp only [Option.bind_eq_bind, guard] at stored
  split at stored
  · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at stored
    subst written
    rw [zipIdx_foldl_read res bytes 0 backing (by omega) (by unfold BackingStore.pageSize at *; omega)]
    simp [hi]
  · simp [failure] at stored

theorem readPrefix_resolve {space : AddressSpace} {backing : BackingStore} {acc : AddressSpace.Access} :
    ∀ (n a : Nat), (space.readPrefix backing acc a n).bytes.length = n → ∀ i < n,
      ∃ m page offset, space.resolve (a + i) = some (m, page, offset) ∧
        (space.readPrefix backing acc a n).bytes[i]? = some (backing.read page offset) := by
  intro n
  induction n with
  | zero => intro a _ i hi; omega
  | succ n ih =>
    intro a full i hi
    unfold AddressSpace.readPrefix at full ⊢
    split at full
    · simp at full
    · rename_i user
      simp only [user] at full ⊢
      cases rb : space.readByte? backing acc a with
      | none => simp [rb] at full
      | some byte =>
        simp only [rb, List.length_cons, Nat.add_right_cancel_iff] at full ⊢
        cases i with
        | zero =>
          unfold AddressSpace.readByte? at rb
          cases rr : space.resolve a with
          | none => simp [rr] at rb
          | some cell =>
            obtain ⟨m, page, offset⟩ := cell
            simp only [rr, bind, Option.bind] at rb
            split at rb
            · cases rb; exact ⟨m, page, offset, by simpa using rr, rfl⟩
            · cases rb
        | succ i =>
          obtain ⟨m, page, offset, r, g⟩ := ih (a + 1) full i (by omega)
          exact ⟨m, page, offset, by rw [show a + (i + 1) = a + 1 + i by omega]; exact r, by simpa using g⟩

/-! ### Decoding the word -/

theorem toList_octets (l : List UInt8) : (octets l).toList = l := by
  have loop : ∀ (k i : Nat) (r : List UInt8), l.length - i = k →
      ByteArray.toList.loop (octets l) i r = r.reverse ++ l.drop i := by
    intro k
    induction k with
    | zero =>
      intro i r hk
      rw [ByteArray.toList.loop, if_neg (by simp [octets, ByteArray.size]; omega)]
      simp [List.drop_eq_nil_of_le (show l.length ≤ i by omega)]
    | succ k ih =>
      intro i r hk
      have lt : i < l.length := by omega
      rw [ByteArray.toList.loop, if_pos (by simp [octets, ByteArray.size]; omega), ih (i + 1) _ (by omega)]
      have get : (octets l).get! i = l[i] := by
        simp [octets, ByteArray.get!, lt]
      rw [get, List.reverse_cons, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons lt]
  unfold ByteArray.toList
  simpa using loop _ 0 [] rfl

theorem little_le4 (n : Nat) : little (octets (littleEndianBytes n 4)) = n % 2 ^ 32 := by
  have byte : ∀ m : Nat, (UInt8.ofNat m).toNat = m % 256 := by
    intro m
    show (BitVec.ofNat 8 m).toNat = m % 256
    simp [BitVec.toNat_ofNat]
  unfold little
  rw [toList_octets]
  simp only [littleEndianBytes, List.range, List.range.loop, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, byte]
  omega

theorem or128 : ∀ sig < 128, sig ||| 0x80 = sig + 128 := by decide

theorem reports_of_word {es : ExitStatus} {w : BitVec 32} (word : WordFor es w) (range : StatusRange es) :
    Reports es (UInt32.ofNat w.toNat) := by
  have u : ∀ n, n < 2 ^ 32 → (UInt32.ofNat n).toNat = n := by
    intro n h; simp [UInt32.toNat_ofNat, Nat.mod_eq_of_lt h]
  cases es with
  | exited code =>
    simp only [WordFor] at word
    simp only [StatusRange] at range
    subst word
    refine ⟨range, ?_⟩
    rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), u _ (by omega)]
  | killed sig core =>
    obtain ⟨pos, small⟩ := range
    refine ⟨pos, small, ?_⟩
    cases core with
    | false =>
      simp only [WordFor] at word
      subst word
      left
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), u _ (by omega)]
    | true =>
      simp only [WordFor] at word
      rcases word with rfl | rfl
      · left
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), u _ (by omega)]
      · right
        rw [BitVec.toNat_ofNat, or128 sig small, Nat.mod_eq_of_lt (by omega), u _ (by omega)]

/-! ### Kernel tables the store and stack growth keep -/

/-- The tables outside memory that a store or a stack growth leaves alone. -/
structure SameTables (k k' : KernelData) : Prop where
  tasks : k'.tasks = k.tasks
  current : k'.current = k.current
  processes : k'.processes = k.processes
  openFiles : k'.openFiles = k.openFiles
  kvm : k'.drivers.kvm = k.drivers.kvm

theorem SameTables.refl (k : KernelData) : SameTables k k := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameTables.trans {a b c : KernelData} (h1 : SameTables a b) (h2 : SameTables b c) : SameTables a c :=
  ⟨h2.tasks.trans h1.tasks, h2.current.trans h1.current, h2.processes.trans h1.processes,
    h2.openFiles.trans h1.openFiles, h2.kvm.trans h1.kvm⟩

theorem sameTables_grow (k : KernelData) (id : AddressSpaceId) (start count : Nat) (p : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) : SameTables k (StackGrowth.grow k id start count p kind) := by
  unfold StackGrowth.grow
  split
  · exact SameTables.refl k
  · constructor <;> rfl

theorem sameTables_copyFilePage {k k' : KernelData} {id : AddressSpaceId} {page : Nat}
    (h : k.copyFilePage id page = some k') : SameTables k k' := by
  unfold KernelData.copyFilePage at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := h
  constructor <;> rfl

theorem sameTables_copyFilePages (k : KernelData) (id : AddressSpaceId) (address length : Nat) :
    SameTables k (k.copyFilePages id address length) := by
  unfold KernelData.copyFilePages
  split
  · exact SameTables.refl k
  · generalize address / KernelData.pageSize = page
    generalize BackingStore.pagesSpanned address length = pages
    induction pages generalizing k page with
    | zero => exact SameTables.refl k
    | succ n ih =>
      unfold KernelData.copyFilePages.go
      split
      · exact SameTables.refl k
      · split
        · exact SameTables.refl k
        · split
          · exact SameTables.refl k
          · cases hc : k.copyFilePage id page with
            | none => simpa [hc] using ih k (page + 1)
            | some k1 => simpa [hc] using (sameTables_copyFilePage hc).trans (ih k1 (page + 1))

/-- A user copy is a write of the current task's space over the tables it keeps. -/
theorem copyToUser_frame {k k' : KernelData} {addr : Nat} {bytes : List UInt8}
    (copy : k.copyToUser addr bytes = some k') :
    SameTables k k' ∧ ∃ t space, k.currentTask? = some t ∧ k'.space? t.space = some space ∧
      space.writeBytes (k.copyFilePages t.space addr bytes.length).backing addr bytes = some k'.backing := by
  unfold KernelData.copyToUser at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨t, ht, space, hs, backing, hw, rfl⟩ := copy
  have same := sameTables_copyFilePages k t.space addr bytes.length
  refine ⟨⟨same.tasks, same.current, same.processes, same.openFiles, same.kvm⟩, t, space, ht, ?_, hw⟩
  have : (k.copyFilePages t.space addr bytes.length).currentTask? = some t := by
    have e1 : (k.copyFilePages t.space addr bytes.length).currentTask? = k.currentTask? := by
      unfold KernelData.currentTask? KernelData.task?
      rw [same.current, same.tasks]
    rw [e1]; exact ht
  unfold KernelData.currentSpace? at hs
  rw [this] at hs
  simpa [KernelData.space?] using hs

/-! ### The handler as the catalog runs it -/

/-- `growing_stacks_post` (`Contracts/Sink/Growth.lean`):
every successful `growingStacks` run is a run of the body from a pre-state reached by growths. -/
theorem growing_stacks_post {α : Type} (action : SysM α) (B : KernelData → Prop) (R : α → KernelData → Prop)
    (body : ∀ source value next, B source.kernel → action.run source = .ok (value, next) → R value next.kernel)
    (growth : ∀ k id start count permissions kind, B k → B (StackGrowth.grow k id start count permissions kind))
    {ctx next : Context} {value : α} (before : B ctx.kernel)
    (accepted : (growingStacks action).run ctx = .ok (value, next)) : R value next.kernel := by
  unfold growingStacks at accepted
  dsimp only [StateT.run] at accepted
  generalize fuelEq : ctx.answers.length + 1 = fuel at accepted
  generalize stateEq : ctx.kernel = state at accepted
  generalize answersEq : ctx.answers = answers at accepted
  rw [stateEq] at before
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at accepted => lhs; whnf
    split at accepted
    · dsimp only at accepted
      split at accepted
      · exact ih _ (growth _ _ _ _ _ _ before) _ accepted
      · contradiction
    · rename_i answer mid ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj accepted)
      exact body _ _ mid before ran
    · contradiction

/-- `wait4(tid, status, 0, rusage)` is the exact-PID wait (lxp's `wait4_live` reduction). -/
theorem wait4_execute_pid (raw : RawArguments) {tid : Tid} (small : tid.val < pidMaxLimit)
    (arg1 : raw.arg1 = BitVec.ofNat 64 tid.val) (arg3 : raw.arg3 = 0) (pos : 0 < tid.val) :
    Wait4.execute raw = Wait4.resume (.pid tid) raw.arg2 raw.arg4 := by
  unfold pidMaxLimit at small
  have p32 : raw.arg1.setWidth 32 = BitVec.ofNat 32 tid.val := by
    rw [arg1]; apply BitVec.eq_of_toNat_eq; simp
  have options : raw.arg3.setWidth 32 = 0 := by rw [arg3]; rfl
  have toInt : (BitVec.ofNat 32 tid.val).toInt = tid.val := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp; omega
  have normal : BitVec.ofNat 32 tid.val ≠ BitVec.intMin 32 := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_intMin] at this; omega
  have toNat : (BitVec.ofNat 32 tid.val).toNat = tid.val := by simp; omega
  unfold Wait4.execute
  simp [p32, options, toInt, normal, toNat, show ¬ ((tid.val : Int) = -1) by omega,
    show (0 : Int) < tid.val by omega]
  rw [if_pos pos]
  rfl

/-! ### Every run of the handler, for the engine's other outcomes -/

theorem sameTables_foldl_copyFilePage (id : AddressSpaceId) :
    ∀ (pages : List Nat) (k : KernelData), SameTables k (pages.foldl (fun s page => (s.copyFilePage id page).getD s) k) := by
  intro pages
  induction pages with
  | nil => intro k; exact SameTables.refl k
  | cons pg rest ih =>
    intro k
    simp only [List.foldl_cons]
    cases hc : k.copyFilePage id pg with
    | none => simpa using ih k
    | some k1 => simpa using (sameTables_copyFilePage hc).trans (ih k1)

theorem sameTables_failedStore (k : KernelData) (address length : Nat) :
    SameTables k (k.failedStore address length) := by
  unfold KernelData.failedStore
  split
  · exact SameTables.refl k
  · split
    · exact SameTables.refl k
    · dsimp only
      split
      · exact SameTables.refl k
      · exact sameTables_foldl_copyFilePage _ _ _

theorem writeUser32_frame {address : BitVec 64} {w : BitVec 32} {ctx mid : Context} {b : Bool}
    (run : (writeUser32 address w).run ctx = .ok (b, mid)) : SameTables ctx.kernel mid.kernel := by
  unfold writeUser32 at run
  rw [LinuxLemmas.writeUserScalar_def] at run
  obtain ⟨_, m1, r1, run⟩ := run_bind_ok run
  have k1 := checkUserAccess_keeps _ _ _ ctx _ m1 r1
  obtain ⟨c2, m2, r2, run⟩ := run_bind_ok run
  cases r2
  dsimp only at run
  split at run
  · rename_i k stored
    have tables : SameTables m1.kernel k := by
      split at stored
      · exact (copyToUser_frame stored).1
      · cases stored
    obtain ⟨ok, m3, r3, run⟩ := run_bind_ok run
    have k3 := KeepsKernel.readSucceedsOr _ _ _ _ r3
    cases ok
    · simp only [Bool.not_false, ite_true] at run
      obtain ⟨_, m4, r4, run⟩ := run_bind_ok run
      cases run; cases r4
      rw [← k1]
      show SameTables m1.kernel (m3.kernel.failedStore _ _)
      rw [k3]
      exact sameTables_failedStore _ _ _
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at run
      obtain ⟨_, m4, r4, run⟩ := run_bind_ok run
      cases r4; cases run
      rw [← k1]; exact tables
  · obtain ⟨_, m3, r3, run⟩ := run_bind_ok run
    cases run; cases r3
    rw [← k1]
    exact sameTables_failedStore _ _ _

theorem block_run_frame {w : Wait} {ctx mid : Context} {o : Outcome}
    (run : (block w).run ctx = .ok (o, mid)) :
    o = .blocked ∧ ∃ tid t en, ctx.kernel.current = some tid ∧ ctx.kernel.task? tid = some t ∧
      t.phase = .syscall en ∧ mid.kernel = ctx.kernel.setTask tid {t with phase := .blocked en w} := by
  unfold block at run
  obtain ⟨en, m1, rEntry, rest⟩ := run_bind_ok run
  clear run
  unfold getSyscallEntry at rEntry
  obtain ⟨t, m0, rTask, rMatch⟩ := run_bind_ok rEntry
  clear rEntry
  obtain ⟨hm0, ht⟩ := getCurrentTask_run rTask
  subst m0
  split at rMatch
  · rename_i e' hph
    cases rMatch
    obtain ⟨_, m2, rMod, rRet⟩ := run_bind_ok rest
    clear rest
    cases rRet
    unfold modifyCurrentTask getCurrent at rMod
    obtain ⟨tid, m3, rCur, rTail⟩ := run_bind_ok rMod
    clear rMod
    obtain ⟨c4, m4, rGet, rCur'⟩ := run_bind_ok rCur
    clear rCur
    cases rGet
    split at rCur'
    · rename_i tid' hcur
      cases rCur'
      obtain ⟨t', m5, rT, rK⟩ := run_bind_ok rTail
      clear rTail
      obtain ⟨hm5, ht'⟩ := getCurrentTask_run rT
      subst m5
      rw [ht] at ht'; cases ht'
      unfold modifyKernel at rK
      obtain ⟨c6, m6, rG, rS⟩ := run_bind_ok rK
      clear rK
      cases rG
      cases rS
      refine ⟨rfl, _, t, en, hcur, ?_, hph, rfl⟩
      unfold KernelData.currentTask? at ht
      rw [hcur] at ht
      exact ht
    · cases rCur'
  · cases rMatch

/-- The reap and the parent's usage update keep the current task, open files, KVM, and every task
not blocked in a wait. -/
theorem reap_frame (k : KernelData) (pid cp : ProcessId) (f : Process → Process) :
    let K := (k.reapProcess pid).modifyProcess cp f
    K.current = k.current ∧ K.openFiles = k.openFiles ∧ K.drivers.kvm = k.drivers.kvm ∧
      ∀ x t, k.task? x = some t → (∀ en w, t.phase ≠ .blocked en w) → K.task? x = some t := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro x t found free
  simp only [KernelData.modifyProcess, KernelData.reapProcess, KernelData.task?] at found ⊢
  rw [Std.TreeMap.get?_eq_getElem?] at found ⊢
  rw [Std.TreeMap.getElem?_map, found]
  simp only [Option.map_some, Option.some.injEq]
  split
  · rename_i en _ _ _ h; exact absurd h (free _ _)
  · rfl

theorem selectChild_keeps {α : Type} (pidOf : α → ProcessId) (first : α) (others : List α) :
    KeepsKernel (selectChild pidOf first others) := by
  unfold selectChild
  keeps_base

theorem pure_run {α : Type} {x v : α} {ctx after : Context}
    (h : (Pure.pure x : SysM α).run ctx = .ok (v, after)) : v = x ∧ after = ctx := by
  change Except.ok (x, ctx) = Except.ok (v, after) at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- Every run of the exact-PID wait: it returns, keeping each task not blocked in a wait, or it
blocks the caller in the wait. The current task, open files and KVM stay as they were. -/
theorem wait_run_frame {ctx after : Context} {tid : Tid} {address : BitVec 64} {o : Outcome}
    (ran : (Wait4.resume (.pid tid) address 0).run ctx = .ok (o, after)) :
    after.kernel.current = ctx.kernel.current ∧ after.kernel.openFiles = ctx.kernel.openFiles ∧
      after.kernel.drivers.kvm = ctx.kernel.drivers.kvm ∧
      (((∃ v, o = .returns v) ∧ ∀ x t, ctx.kernel.task? x = some t → (∀ en w, t.phase ≠ .blocked en w) →
          after.kernel.task? x = some t) ∨
        (o = .blocked ∧ ∃ x t en w, ctx.kernel.current = some x ∧ ctx.kernel.task? x = some t ∧
          t.phase = .syscall en ∧ after.kernel = ctx.kernel.setTask x {t with phase := .blocked en w})) := by
  unfold Wait4.resume at ran
  rw [doWait_def] at ran
  obtain ⟨caller, m1, r1, ran1⟩ := run_bind_ok (a := getCurrentTask) ran
  clear ran
  obtain ⟨hm, _⟩ := getCurrentTask_run r1
  subst m1
  obtain ⟨c2, m2, r2, ran⟩ := run_bind_ok ran1
  clear ran1
  cases r2
  dsimp only at ran
  split at ran
  · split at ran
    · obtain ⟨rfl, rfl⟩ := pure_run ran
      exact ⟨rfl, rfl, rfl, .inl ⟨⟨_, rfl⟩, fun x t h _ => h⟩⟩
    · simp only [Bool.false_eq_true, ite_false] at ran
      obtain ⟨rfl, x, t, en, cur, found, ph, hk⟩ := block_run_frame ran
      rw [hk]
      exact ⟨rfl, rfl, rfl, .inr ⟨rfl, x, t, en, _, cur, found, ph, rfl⟩⟩
  · obtain ⟨sel, m3, r3, ran3⟩ := run_bind_ok ran
    clear ran
    have k3 := selectChild_keeps _ _ _ _ _ _ r3
    obtain ⟨own, m4, r4, ran4⟩ := run_bind_ok ran3
    clear ran3
    have k4 := readUsage_keeps _ _ _ r4
    split at ran4
    · obtain ⟨_, m5, r5, _⟩ := run_bind_ok ran4
      cases r5
    · obtain ⟨_, m5, r5, ran5⟩ := run_bind_ok ran4
      clear ran4
      have k5 := setKernel_run r5
      obtain ⟨rc, rf, rk, rt⟩ := reap_frame ctx.kernel sel.1 caller.process
        (fun parent => {parent with reapedUsage := parent.reapedUsage.add (sel.2.1.reapedUsage.add own)})
      have back : ∀ (m : Context), SameTables m5.kernel m.kernel →
          m.kernel.current = ctx.kernel.current ∧ m.kernel.openFiles = ctx.kernel.openFiles ∧
          m.kernel.drivers.kvm = ctx.kernel.drivers.kvm ∧ ∀ x t, ctx.kernel.task? x = some t →
            (∀ en w, t.phase ≠ .blocked en w) → m.kernel.task? x = some t := by
        intro m same
        rw [k5] at same
        refine ⟨same.current.trans rc, same.openFiles.trans rf, same.kvm.trans rk, ?_⟩
        intro x t found free
        unfold KernelData.task?
        rw [same.tasks]
        exact rt x t found free
      split at ran5
      · obtain ⟨w, m6, r6, ran6⟩ := run_bind_ok ran5
        clear ran5
        have k6 := (statusWord_spec r6).1
        obtain ⟨b, m7, r7, ran7⟩ := run_bind_ok ran6
        clear ran6
        have f7 := writeUser32_frame r7
        rw [k6] at f7
        split at ran7
        · obtain ⟨hv, ha⟩ := pure_run ran7
          rw [ha]
          obtain ⟨a1, a2, a3, a4⟩ := back m7 f7
          exact ⟨a1, a2, a3, .inl ⟨⟨_, hv⟩, a4⟩⟩
        · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at ran7
          obtain ⟨hv, ha⟩ := pure_run ran7
          rw [ha]
          obtain ⟨a1, a2, a3, a4⟩ := back m7 f7
          exact ⟨a1, a2, a3, .inl ⟨⟨_, hv⟩, a4⟩⟩
      · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at ran5
        obtain ⟨hv, ha⟩ := pure_run ran5
        rw [ha]
        obtain ⟨a1, a2, a3, a4⟩ := back m5 (SameTables.refl _)
        exact ⟨a1, a2, a3, .inl ⟨⟨_, hv⟩, a4⟩⟩

/-! ### The catalog's wait4 -/

theorem catalog_wait4 :
    Syscalls.catalog.lookup Wait4.number = some (fun raw => growingStacks (Wait4.execute raw)) := by
  rfl

theorem noKvm_of_tables {k k' : KernelData} (h : LinuxUserProofs.VM.NoKvm k) (files : k'.openFiles = k.openFiles)
    (kvm : k'.drivers.kvm = k.drivers.kvm) : LinuxUserProofs.VM.NoKvm k' :=
  ⟨by rw [files]; exact h.files, by rw [kvm]; exact h.vms⟩

/-- An accepted wait4 for `tid`, with options zero and no rusage buffer, is a run of the exact-PID
wait from a kernel that differs from the caller's only by stack growths. -/
theorem execute_wait_run {k : KernelData} {raw : RawArguments} {answers : List Answer} {cpu : CpuInfo}
    {r : Syscalls.Result} {tid : Tid} (small : tid.val < pidMaxLimit) (pos : 0 < tid.val)
    (arg1 : raw.arg1 = BitVec.ofNat 64 tid.val) (arg3 : raw.arg3 = 0) (arg4 : raw.arg4 = 0)
    (noKvm : LinuxUserProofs.VM.NoKvm k)
    (run : Syscalls.execute k Wait4.number raw answers cpu = .ok r) :
    ∃ ctx1 after1, SameTables k ctx1.kernel ∧
      (Wait4.resume (.pid tid) raw.arg2 0).run ctx1 = .ok (r.outcome, after1) ∧ r.kernel = after1.kernel := by
  unfold Syscalls.execute at run
  rw [catalog_wait4] at run
  dsimp only at run
  rw [wait4_execute_pid raw small arg1 arg3 pos, arg4] at run
  unfold runOutcome at run
  generalize hstart : ({kernel := k, answers, cpu} : Context) = start at run
  cases hrun : StateT.run (withDriverReleaseOnReturn (growingStacks (Wait4.resume (.pid tid) raw.arg2 0))) start with
  | error stop =>
    rw [hrun] at run
    cases run
  | ok pair =>
    obtain ⟨out, ctxE⟩ := pair
    have result : r = {outcome := out, kernel := ctxE.kernel, events := ctxE.events} := by
      rw [hrun] at run
      simp only [bind, Except.bind] at run
      split at run
      · cases run
      · simp only [pure, Except.pure, Except.ok.injEq] at run; exact run.symm
    subst result
    -- the handler under the release
    unfold withDriverReleaseOnReturn at hrun
    obtain ⟨out', mid, rBody, rRest⟩ := run_bind_ok hrun
    -- the run of the growing body is a run of the wait
    have post := growing_stacks_post (Wait4.resume (.pid tid) raw.arg2 0) (fun kk => SameTables k kk)
      (fun o kk => ∃ ctx1 after1, SameTables k ctx1.kernel ∧
        (Wait4.resume (.pid tid) raw.arg2 0).run ctx1 = .ok (o, after1) ∧ kk = after1.kernel)
      (fun source value next before ran => ⟨source, next, before, ran, rfl⟩)
      (fun kk id st cnt pm kd before => before.trans (sameTables_grow kk id st cnt pm kd))
      (by rw [← hstart]; exact SameTables.refl k) rBody
    obtain ⟨ctx1, after1, same1, ran1, hmid⟩ := post
    obtain ⟨_, files1, kvm1, _⟩ := wait_run_frame ran1
    have noKvmMid : LinuxUserProofs.VM.NoKvm mid.kernel := by
      rw [hmid]
      exact noKvm_of_tables noKvm (files1.trans same1.openFiles) (kvm1.trans same1.kvm)
    -- the release leaves the state alone
    have endEq : ctxE = mid ∧ out = out' := by
      dsimp only at rRest
      split at rRest
      · obtain ⟨t, m3, rT, rRel⟩ := run_bind_ok rRest
        obtain ⟨hm3, _⟩ := getCurrentTask_run rT
        subst m3
        obtain ⟨u, m4, rU, rRet⟩ := run_bind_ok rRel
        have rel := LinuxUserProofs.VM.releaseUnheld_run_of_allKvmReferenced t.space mid noKvmMid.allKvmReferenced
        unfold Driver.releaseUnheld at rU
        change Kvm.releaseUnheld t.space mid = _ at rU
        rw [rel] at rU
        cases rU
        obtain ⟨hv, ha⟩ := pure_run rRet
        exact ⟨ha, hv⟩
      · obtain ⟨hv, ha⟩ := pure_run rRest
        exact ⟨ha, hv⟩
    obtain ⟨rfl, rfl⟩ := endEq
    exact ⟨ctx1, after1, same1, ran1, hmid⟩

/-! ### The engine's edge -/

/-- What `Edge.call` reads back as a completed call's value. -/
def callValue (s : KernelState) (tid : Tid) : Option (BitVec 64) := do
  let t ← s.external.task? tid
  match t.phase with
  | .user => return (Machine.ThreadContext.capture s).get .rax
  | .parked ctx => return ctx.get .rax
  | _ => none

theorem ref_task {k : KernelData} {t : Tid} (ref : KernelData.PendingSyscall k t) :
    k.task? t = some ref.task ∧ ref.task.phase = .syscall ref.entry ∧ k.current = some t := by
  refine ⟨?_, ?_, ref.selected⟩
  · simp [KernelData.PendingSyscall.task, KernelData.TaskAt.task]
  · have pending := ref.pending
    unfold KernelData.PendingSyscall.entry
    revert pending
    change ∀ p : (ref.task.phase.syscallEntry?).isSome = true, ref.task.phase = .syscall (ref.task.phase.syscallEntry?.get p)
    cases ref.task.phase <;> simp [Task.Phase.syscallEntry?]

theorem call_reply {e : Edge} {c : Call} {a : List Syscalls.Answer} (d : e.decision = .reply a)
    (call : e.call = some c) :
    ∃ ref : KernelData.PendingSyscall e.before.external c.tid,
      e.before.external.pendingSyscall? c.tid = some ref ∧
      c.nr = (Engine.syscallNumber ref.entry.context).toNat ∧ c.args = Engine.syscallArguments ref.entry.context ∧
      c.result = (callValue e.after c.tid).map BitVec.toInt := by
  obtain ⟨before, decision, after, events⟩ := e
  dsimp only at d
  subst d
  unfold Edge.call at call
  simp only [Option.bind_eq_bind] at call
  cases cur : before.external.current with
  | none => simp [cur] at call
  | some t =>
    simp only [cur, Option.bind_some] at call
    cases p : before.external.pendingSyscall? t with
    | none => simp [p] at call
    | some ref =>
      simp only [p, Option.bind_some, Option.pure_def, Option.some.injEq] at call
      subst call
      exact ⟨ref, p, rfl, rfl, rfl⟩

theorem call_resume {e : Edge} {c : Call} {t : Tid} {a : List Syscalls.Answer} (d : e.decision = .resume t a)
    (call : e.call = some c) :
    c.tid = t ∧ ∃ task entry w, e.before.external.task? t = some task ∧ task.phase = .blocked entry w ∧
      c.nr = (Engine.syscallNumber entry.context).toNat ∧ c.args = Engine.syscallArguments entry.context ∧
      c.result = (callValue e.after t).map BitVec.toInt := by
  obtain ⟨before, decision, after, events⟩ := e
  dsimp only at d
  subst d
  unfold Edge.call at call
  simp only [Option.bind_eq_bind] at call
  cases task : before.external.task? t with
  | none => simp [task] at call
  | some tk =>
    simp only [task, Option.bind_some] at call
    split at call
    · rename_i entry w phase
      simp only [Option.pure_def, Option.bind_some, Option.some.injEq] at call
      subst call
      exact ⟨rfl, tk, entry, w, rfl, phase, rfl, rfl, rfl⟩
    · simp at call

/-- An accepted reply to PID 1's pending call, with no seccomp filter, is that call's handler and
its completion. -/
theorem reply_exec {s u : KernelState} {answers : List Syscalls.Answer} {es : List Event}
    {ref : KernelData.PendingSyscall s.external pid1}
    (pend : s.external.pendingSyscall? pid1 = some ref) (filters : ref.task.seccompFilters = [])
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ result, Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
        (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) = .ok result ∧
      Engine.completeSyscall P s pid1 result = .next u es := by
  have cur := ref.selected
  simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pend] at step
  unfold Engine.replySyscall Engine.seccompVerdict at step
  simp only [filters] at step
  cases h : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
      (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) with
  | error stop =>
    rw [h] at step
    cases stop <;> simp [Step.Result.ofStop] at step
  | ok result =>
    rw [h] at step
    exact ⟨result, rfl, step⟩

/-- A returned value completes the call: the caller resumes in user mode with the value, over the
handler's kernel, when no signal or rseq refresh is pending for it. -/
theorem complete_returns {s u : KernelState} {result : Syscalls.Result} {es : List Event} {value : BitVec 64}
    (out : result.outcome = .returns value)
    (quiet : ∀ task, result.kernel.task? pid1 = some task → task.signalPending = false ∧ task.rseqNotify = false)
    (done : Engine.completeSyscall P s pid1 result = .next u es) :
    ∃ caller : KernelData.PendingSyscall result.kernel pid1,
      u = Engine.resumeSyscall {s with external := result.kernel} caller (Engine.returnFromSyscall caller.entry value) := by
  unfold Engine.completeSyscall Rseq.guardTransition at done
  split at done
  case isFalse => cases done
  simp only [out] at done
  split at done
  · exact absurd done LinuxLemmas.gap_ite_ne_next
  · cases p : result.kernel.pendingSyscall? pid1 with
    | none => simp [p] at done
    | some caller =>
      simp only [p] at done
      refine ⟨caller, ?_⟩
      obtain ⟨found, _, _⟩ := ref_task caller
      obtain ⟨q1, q2⟩ := quiet caller.task found
      have q1' : ({caller.task with phase := .user} : Task).signalPending = false := q1
      have q2' : ({caller.task with phase := .user} : Task).rseqNotify = false := q2
      rw [LinuxUserProofs.VM.deliverSignals_quiet (by
          simp only [Engine.resumeSyscall, LinuxUserProofs.task?_setTask, ite_true, Option.all_some, q1', q1,
            Bool.not_false])
        (by simp only [Engine.resumeSyscall, LinuxUserProofs.task?_setTask, ite_true, Option.all_some, q2', q2,
            Bool.not_false]) _ none] at done
      cases done
      rfl

theorem complete_rax (entry : SyscallEntry) (value : BitVec 64) : (entry.complete value).get .rax = value := by
  simp [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]

theorem callValue_resumed {s : KernelState} {k : KernelData} (caller : KernelData.PendingSyscall k pid1)
    (value : BitVec 64) :
    callValue (Engine.resumeSyscall {s with external := k} caller (Engine.returnFromSyscall caller.entry value)) pid1 =
      some value := by
  have task : (Engine.resumeSyscall {s with external := k} caller
      (Engine.returnFromSyscall caller.entry value)).external.task? pid1 = some {caller.task with phase := .user} := by
    simp [Engine.resumeSyscall, LinuxUserProofs.task?_setTask]
  unfold callValue
  rw [task]
  show some ((Machine.ThreadContext.capture (Engine.resumeSyscall {s with external := k} caller
    (Engine.returnFromSyscall caller.entry value))).get .rax) = some value
  have cap : Machine.ThreadContext.capture (Engine.resumeSyscall {s with external := k} caller
      (Engine.returnFromSyscall caller.entry value)) = Engine.returnFromSyscall caller.entry value := rfl
  rw [cap]
  exact congrArg some (complete_rax _ _)

theorem complete_blocked {s u : KernelState} {result : Syscalls.Result} {es : List Event}
    (out : result.outcome = .blocked)
    (phase : ∀ t, result.kernel.task? pid1 = some t → ∃ en w, t.phase = .blocked en w)
    (done : Engine.completeSyscall P s pid1 result = .next u es) : callValue u pid1 = none := by
  unfold Engine.completeSyscall Rseq.guardTransition at done
  split at done
  case isFalse => cases done
  simp only [out] at done
  split at done
  · cases done
    unfold callValue
    simp only [Option.bind_eq_bind]
    cases h : result.kernel.task? pid1 with
    | none => simp [KernelData.task?] at h ⊢; simp [h]
    | some t =>
      obtain ⟨en, w, ph⟩ := phase t h
      have : ({result.kernel with current := none} : KernelData).task? pid1 = some t := h
      simp [this, ph]
  · split at done
    · split at done
      · cases done
      · cases done
        unfold callValue
        cases h : result.kernel.task? pid1 with
        | none =>
          have : ({Rseq.scheduleRefreshFor result.kernel pid1 with current := none} : KernelData).task? pid1 = none := by
            unfold Rseq.scheduleRefreshFor KernelData.modifyTask KernelData.task?
            unfold KernelData.task? at h
            simp only [Std.TreeMap.get?_eq_getElem?] at h ⊢
            simp [Std.TreeMap.getElem?_modify, h]
          simp [this]
        | some t =>
          obtain ⟨en, w, ph⟩ := phase t h
          have : ({Rseq.scheduleRefreshFor result.kernel pid1 with current := none} : KernelData).task? pid1 =
              some (Rseq.scheduleRefresh t) := by
            unfold Rseq.scheduleRefreshFor KernelData.modifyTask KernelData.task?
            unfold KernelData.task? at h
            simp only [Std.TreeMap.get?_eq_getElem?] at h ⊢
            simp [Std.TreeMap.getElem?_modify, h]
          simp [this, Rseq.scheduleRefresh, ph]
    · cases done

theorem memory_of_write {s : KernelState} {t : Task} {space : AddressSpace} {b : BackingStore} {addr : Nat}
    {bytes : List UInt8} (task : s.external.task? pid1 = some t) (sp : s.external.space? t.space = some space)
    (stored : space.writeBytes b addr bytes = some s.external.backing) (short : bytes.length ≤ BackingStore.pageSize)
    {bs : ByteArray} (mem : memory s pid1 addr bytes.length = some bs) : bs = octets bytes := by
  unfold memory at mem
  simp only [Option.bind_eq_bind, task, sp, Option.bind_some, guard] at mem
  split at mem
  · rename_i full
    simp only [Option.pure_def, Option.bind_some, Option.some.injEq] at mem
    subst mem
    congr 1
    have len : (space.readPrefix s.external.backing .read addr bytes.length).bytes.length = bytes.length := by
      simpa using full
    apply List.ext_getElem?
    intro i
    by_cases hi : i < bytes.length
    · obtain ⟨m, page, offset, res, got⟩ := readPrefix_resolve bytes.length addr len i hi
      rw [got, writeBytes_read stored short hi res]
      simp [hi]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · simp [failure] at mem

theorem reports_of_bytes {es : ExitStatus} {w : BitVec 32} (word : WordFor es w) (range : StatusRange es)
    {bs : ByteArray} (eq : bs = octets (littleEndianBytes w.toNat 4)) : Reports es (UInt32.ofNat (little bs)) := by
  subst eq
  rw [little_le4, Nat.mod_eq_of_lt w.isLt]
  exact reports_of_word word range

theorem task?_eq_of_tables {k k' : KernelData} (same : SameTables k k') (x : Tid) : k'.task? x = k.task? x := by
  unfold KernelData.task?; rw [same.tasks]

theorem process?_eq_of_tables {k k' : KernelData} (same : SameTables k k') (x : ProcessId) :
    k'.process? x = k.process? x := by
  unfold KernelData.process?; rw [same.processes]

theorem value_of_toInt {v : BitVec 64} {tid : Tid} (small : tid.val < pidMaxLimit)
    (h : v.toInt = Int.ofNat tid.val) : v = BitVec.ofNat 64 tid.val := by
  unfold pidMaxLimit at small
  apply BitVec.eq_of_toInt_eq
  rw [h, BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
  simp; omega

/-- The common end of both paths: a run of the exact-PID wait that returned `tid`, from a kernel
with the edge's tables, whose final memory is what PID 1 reads after the edge. -/
theorem reap_of_run {e : Edge} {c : Call} {tid : Tid} {ctx1 after1 : Context} {task : Task}
    (small : tid.val < pidMaxLimit) (nz : c.args.arg2 ≠ 0)
    (procs : ctx1.kernel.processes = e.before.external.processes) (cur : ctx1.kernel.current = some pid1)
    (found : ctx1.kernel.task? pid1 = some task) (free : ∀ en w, task.phase ≠ .blocked en w)
    (ran : (Wait4.resume (.pid tid) c.args.arg2 0).run ctx1 = .ok (.returns (BitVec.ofNat 64 tid.val), after1))
    (taskAfter : ∀ t', e.after.external.task? pid1 = some t' → t'.space = task.space)
    (presentAfter : (e.after.external.task? pid1).isSome = true)
    (spaces : e.after.external.spaces = after1.kernel.spaces) (backing : e.after.external.backing = after1.kernel.backing) :
    ∃ (p : Process) (es : ExitStatus), e.before.external.process? tid.toProcessId = some p ∧
      p.exitStatus = some es ∧ ∀ bs, memory e.after pid1 c.args.arg2.toNat 4 = some bs →
        StatusRange es → Reports es (UInt32.ofNat (little bs)) := by
  obtain ⟨p, es, hp, hs, cp, f, w, word, copy⟩ := wait_reap_run ran small nz
  refine ⟨p, es, by unfold KernelData.process? at hp ⊢; rw [← procs]; exact hp, hs, ?_⟩
  intro bs mem range
  obtain ⟨sameK, tK, space, curK, sp, stored⟩ := copyToUser_frame copy
  obtain ⟨rc, _, _, rt⟩ := reap_frame ctx1.kernel tid.toProcessId cp f
  have tKeq : tK = task := by
    unfold KernelData.currentTask? at curK
    rw [rc, cur] at curK
    simp only [Option.bind_some] at curK
    rw [rt pid1 task found free] at curK
    cases curK; rfl
  subst tKeq
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp presentAfter
  have sp' : e.after.external.space? t'.space = some space := by
    rw [taskAfter t' ht']
    unfold KernelData.space? at sp ⊢
    rw [spaces]; exact sp
  have stored' := stored
  rw [← backing] at stored'
  have := memory_of_write ht' sp' stored' (by simp [littleEndianBytes]; decide) (by simpa [littleEndianBytes] using mem)
  exact reports_of_bytes word range this

theorem setWidth_tid {tid : Tid} (small : tid.val < pidMaxLimit) :
    (⟨((BitVec.ofNat 64 tid.val).setWidth 32).toNat⟩ : Tid) = tid := by
  unfold pidMaxLimit at small
  cases tid with
  | mk v =>
    simp only at small
    simp only [Tid.mk.injEq, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

theorem resumed_external (s : KernelState) {k : KernelData} {t : Tid} (call : KernelData.PendingSyscall k t)
    (ctx : Machine.ThreadContext) :
    (Engine.resumeSyscall {s with external := k} call ctx).external = k.setTask t {call.task with phase := .user} :=
  rfl

set_option maxHeartbeats 1000000 in
/-- The reap on an edge that replies to PID 1's wait4. -/
theorem wait_reply_case {e : Edge} {c : Call} {tid : Tid} {a : List Syscalls.Answer}
    (d : e.decision = .reply a) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 61) (res : c.result = some (Int.ofNat tid.val))
    (big : 1 < tid.val) (small : tid.val < pidMaxLimit) (arg1 : c.args.arg1 = BitVec.ofNat 64 tid.val)
    (arg3 : c.args.arg3 = 0) (site : WaitSite e c) :
    ∃ (p : Process) (es : ExitStatus), e.before.external.process? tid.toProcessId = some p ∧
      p.exitStatus = some es ∧ ∀ bs, memory e.after pid1 c.args.arg2.toNat 4 = some bs →
        StatusRange es → Reports es (UInt32.ofNat (little bs)) := by
  obtain ⟨nz, arg4, ⟨task, found, filters, notify, quiet, _⟩, files, vms⟩ := site
  have noKvm : LinuxUserProofs.VM.NoKvm e.before.external := ⟨files, vms⟩
  obtain ⟨ref, pend, hnr, hargs, hres⟩ := call_reply d call
  obtain ⟨ctid, cnr, cargs, cres⟩ := c
  dsimp only at who nr res arg1 arg3 nz arg4 ref pend hnr hargs hres ⊢
  subst who
  obtain ⟨foundRef, phaseRef, curRef⟩ := ref_task ref
  rw [found] at foundRef
  cases foundRef
  rw [d] at step
  obtain ⟨result, exec, done⟩ := reply_exec pend filters step
  have number : Engine.syscallNumber ref.entry.context = Wait4.number := by
    apply BitVec.eq_of_toNat_eq; rw [← hnr, nr]; rfl
  rw [number, ← hargs] at exec
  obtain ⟨ctx1, after1, same1, ran1, hk⟩ := execute_wait_run small (by omega) arg1 arg3 arg4 noKvm exec
  have cur1 : ctx1.kernel.current = some pid1 := same1.current.trans curRef
  have found1 : ctx1.kernel.task? pid1 = some ref.task := (task?_eq_of_tables same1 pid1).trans found
  have free : ∀ en w, ref.task.phase ≠ .blocked en w := by rw [phaseRef]; intro en w h; cases h
  obtain ⟨_, _, _, outcome⟩ := wait_run_frame ran1
  rcases outcome with ⟨⟨v, hv⟩, keep⟩ | ⟨hb, x, t, en, w, hx, ht, hph, hkb⟩
  · have taskResult : result.kernel.task? pid1 = some ref.task := by
      rw [hk]; exact keep pid1 ref.task found1 free
    obtain ⟨caller, hu⟩ := complete_returns hv (fun t h => by
      rw [taskResult] at h; cases h; exact ⟨quiet, notify⟩) done
    have callerTask : caller.task = ref.task := by
      have := (ref_task caller).1; rw [taskResult] at this; exact (Option.some.inj this).symm
    have value : cres = some v.toInt := by
      rw [hres, hu, callValue_resumed]; rfl
    rw [res] at value
    have vEq : v = BitVec.ofNat 64 tid.val := value_of_toInt small (Option.some.inj value).symm
    subst vEq
    rw [hv] at ran1
    have afterExt : e.after.external = result.kernel.setTask pid1 {caller.task with phase := .user} := by
      rw [hu, resumed_external]
    have afterTask : e.after.external.task? pid1 = some {caller.task with phase := .user} := by
      rw [afterExt, LinuxUserProofs.task?_setTask, if_pos rfl]
    refine reap_of_run (c := ⟨pid1, cnr, cargs, cres⟩) (e := e) small nz same1.processes cur1 found1 free ran1 ?_
      (by rw [afterTask]; rfl) ?_ ?_
    · intro t' h; rw [afterTask] at h; cases h; show caller.task.space = ref.task.space; rw [callerTask]
    · rw [afterExt, ← hk]; rfl
    · rw [afterExt, ← hk]; rfl
  · exfalso
    have phaseResult : ∀ t', result.kernel.task? pid1 = some t' → ∃ en w, t'.phase = .blocked en w := by
      intro t' h
      rw [hk, hkb] at h
      rw [cur1] at hx; cases hx
      rw [LinuxUserProofs.task?_setTask, if_pos rfl] at h
      cases h
      exact ⟨en, w, rfl⟩
    have none_ := complete_blocked hb phaseResult done
    rw [none_] at hres
    rw [hres] at res
    cases res

/-! ### A resumed wait -/

theorem accepted_guard {c : Prop} [Decidable c] {x : Step.Result} {s : KernelState} {es : List Event}
    (accepted : (if c then Step.Result.reject else x) = .next s es) : x = .next s es := by
  split at accepted <;> first | contradiction | exact accepted

/-- An accepted resume of PID 1 is a run of `Syscalls.resume` over the edge's kernel. -/
theorem resume_step_run {s u : KernelState} {a : List Syscalls.Answer} {es : List Event}
    (step : Engine.step P s (.resume pid1 a) = .next u es) :
    ∃ result, Syscalls.run s.external a (Syscalls.resume pid1) (Engine.cpuInfo P) = .ok result ∧
      u.external = result.kernel := by
  simp only [Engine.step] at step
  have ran := accepted_guard (accepted_guard (accepted_guard step))
  cases run : Syscalls.run s.external a (Syscalls.resume pid1) (Engine.cpuInfo P) with
  | error stop => rw [run] at ran; cases stop <;> contradiction
  | ok result =>
    simp only [run, Rseq.guardTransition] at ran
    split at ran
    · cases ran; exact ⟨result, rfl, rfl⟩
    · contradiction

theorem syscalls_run_ok {k : KernelData} {a : List Syscalls.Answer} {body : SysM (BitVec 64)} {cpu : CpuInfo}
    {result : Syscalls.Result} (h : Syscalls.run k a body cpu = .ok result) :
    ∃ v ctxE, body.run {kernel := k, answers := a, cpu} = .ok (v, ctxE) ∧ result.kernel = ctxE.kernel := by
  unfold Syscalls.run runOutcome at h
  cases hb : body.run {kernel := k, answers := a, cpu} with
  | error stop =>
    have hm : (Outcome.returns <$> body).run {kernel := k, answers := a, cpu} = .error stop := by
      show (body {kernel := k, answers := a, cpu} >>= fun p => pure (Outcome.returns p.1, p.2)) = _
      rw [show body {kernel := k, answers := a, cpu} = .error stop from hb]; rfl
    rw [hm] at h
    cases h
  | ok pair =>
    obtain ⟨v, ctxE⟩ := pair
    refine ⟨v, ctxE, rfl, ?_⟩
    have hm : (Outcome.returns <$> body).run {kernel := k, answers := a, cpu} = .ok (.returns v, ctxE) := by
      show (body {kernel := k, answers := a, cpu} >>= fun p => pure (Outcome.returns p.1, p.2)) = _
      rw [show body {kernel := k, answers := a, cpu} = .ok (v, ctxE) from hb]; rfl
    rw [hm] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; rw [← h]

theorem modifyCurrentTask_run {f : Task → Task} {ctx mid : Context} {u : Unit}
    (run : (modifyCurrentTask f).run ctx = .ok (u, mid)) :
    ∃ x t, ctx.kernel.current = some x ∧ ctx.kernel.task? x = some t ∧ mid.kernel = ctx.kernel.setTask x (f t) := by
  unfold modifyCurrentTask getCurrent at run
  obtain ⟨x, m1, rCur, rTail⟩ := run_bind_ok run
  clear run
  obtain ⟨c2, m2, rGet, rCur'⟩ := run_bind_ok rCur
  clear rCur
  cases rGet
  split at rCur'
  · rename_i x' hcur
    obtain ⟨hv, hm⟩ := pure_run rCur'
    subst hv; subst m1
    obtain ⟨t, m5, rT, rK⟩ := run_bind_ok rTail
    clear rTail
    obtain ⟨hm5, ht⟩ := getCurrentTask_run rT
    subst m5
    unfold modifyKernel at rK
    obtain ⟨c6, m6, rG, rS⟩ := run_bind_ok rK
    cases rG
    cases rS
    refine ⟨_, t, hcur, ?_, rfl⟩
    unfold KernelData.currentTask? at ht
    rw [hcur] at ht
    exact ht
  · cases rCur'

theorem release_none_run {k : KernelData} {ctx mid : Context} {u : Unit}
    (run : (setReleased k).run ctx = .ok (u, mid)) : mid.kernel = k := by
  unfold setReleased at run
  obtain ⟨_, m1, r1, r2⟩ := run_bind_ok run
  cases r1
  cases r2
  rfl

/-- `readIfNext` that reads nothing leaves the context unchanged. -/
theorem readIfNext_false_run {a : Answer} {c c' : Context}
    (h : (readIfNext a).run c = .ok (false, c')) : c' = c := by
  unfold readIfNext at h
  obtain ⟨x, m, rx, rest⟩ := run_bind_ok h
  clear h
  have hm : m = c := by
    unfold peekAnswer? at rx
    obtain ⟨_, m0, r0, rx⟩ := run_bind_ok rx
    cases r0
    exact (pure_run rx).2
  subst hm
  split at rest
  · exact (pure_run rest).2
  · obtain ⟨_, _, _, tail⟩ := run_bind_ok rest
    cases (pure_run tail).1

theorem childWait_releaseOrder (tid : Tid) (addr usage : BitVec 64) (held : OpenFileId → Bool) :
    (Wait.child (.pid tid) addr usage).releaseOrder held = [] := rfl

set_option maxHeartbeats 1000000 in
theorem resumeStep_wait {src mid : Context} {v : BitVec 64} {task : Task} {entry : SyscallEntry} {tid : Tid}
    {addr : BitVec 64} (run : (Syscalls.resumeStep pid1).run src = .ok (v, mid))
    (found : src.kernel.task? pid1 = some task) (phase : task.phase = .blocked entry (.child (.pid tid) addr 0))
    (quiet : task.signalPending = false) :
    mid.kernel.openFiles = src.kernel.openFiles ∧ mid.kernel.drivers.kvm = src.kernel.drivers.kvm ∧
    ∀ t'', mid.kernel.task? pid1 = some t'' → t''.phase ≠ .user ∧ ∀ ctxv, t''.phase = .parked ctxv →
      ∃ ctx1 after1 value, ctx1.kernel = ({src.kernel with current := some pid1} : KernelData).setTask pid1
          {task with phase := .syscall entry} ∧
        (Wait4.resume (.pid tid) addr 0).run ctx1 = .ok (.returns value, after1) ∧ ctxv = entry.complete value ∧
        t''.space = task.space ∧ mid.kernel.spaces = after1.kernel.spaces ∧
        mid.kernel.backing = after1.kernel.backing := by
  unfold Syscalls.resumeStep at run
  obtain ⟨c0, m0, r0, run1⟩ := run_bind_ok run
  clear run
  cases r0
  simp only [found, phase, Syscalls.waitOperations] at run1
  by_cases notCur : (src.kernel.current == some pid1) = true
  · rw [if_pos notCur] at run1
    obtain ⟨_, _, r, _⟩ := run_bind_ok run1
    cases r
  rw [if_neg notCur] at run1
  -- the interrupt answer
  obtain ⟨ai, m1, rAI, run2⟩ := run_bind_ok run1
  clear run1
  obtain ⟨g, m1', rg, rAI'⟩ := run_bind_ok rAI
  clear rAI
  have aiCases : (∃ b, ai = some b) ∨ (ai = none ∧ m1 = src) := by
    cases g
    · have same := readIfNext_false_run rg
      subst same
      simp only [Bool.not_false, ite_true] at rAI'
      obtain ⟨hv, ha⟩ := pure_run rAI'
      exact .inr ⟨hv, ha⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at rAI'
      obtain ⟨hv, _⟩ := pure_run rAI'
      exact .inl ⟨_, hv⟩
  rcases aiCases with ⟨b, rfl⟩ | ⟨rfl, rfl⟩
  · simp only at run2
    obtain ⟨x, m2, rx, run3⟩ := run_bind_ok run2
    obtain ⟨rfl, rfl⟩ := pure_run rx
    simp only [quiet, Bool.not_false, Bool.and_self, ite_true] at run3
    obtain ⟨_, _, r, _⟩ := run_bind_ok run3
    cases r
  simp only at run2
  obtain ⟨x, m2, rx, run3⟩ := run_bind_ok run2
  clear run2
  obtain ⟨rfl, rfl⟩ := pure_run rx
  simp only [Bool.false_and, Bool.false_eq_true, ite_false] at run3
  obtain ⟨_, m3, rSet, run4⟩ := run_bind_ok run3
  clear run3
  have k3 := setKernel_run rSet
  obtain ⟨o, m4, rWait, run6⟩ := run_bind_ok run4
  clear run4
  obtain ⟨cur4, files4, kvm4, outcome⟩ := wait_run_frame rWait
  have cur3 : m3.kernel.current = some pid1 := by rw [k3]; rfl
  have task3 : m3.kernel.task? pid1 = some {task with phase := .syscall entry} := by
    rw [k3, LinuxUserProofs.task?_setTask, if_pos rfl]
  rcases outcome with ⟨⟨value, rfl⟩, keep⟩ | ⟨rfl, x, t, en, w, hx, ht, hph, hk4⟩
  · have task4 : m4.kernel.task? pid1 = some {task with phase := .syscall entry} :=
      keep pid1 _ task3 (by intro en w h; cases h)
    have curTask4 : m4.kernel.currentTask? = some {task with phase := .syscall entry} := by
      unfold KernelData.currentTask?; rw [cur4, cur3]; exact task4
    dsimp only at run6
    have run7 := run6
    clear run6
    cases hrc : Errno.restartCode? value with
    | some code =>
      simp only [hrc, quiet, Bool.not_false, Bool.and_true, ite_true] at run7
      obtain ⟨_, _, r, _⟩ := run_bind_ok run7
      cases r
    | none =>
      simp only [hrc, Bool.false_and, Bool.false_eq_true, ite_false] at run7
      obtain ⟨_, m7, rMod, run8⟩ := run_bind_ok run7
      clear run7
      obtain ⟨x7, t7, cur7, ht7, hk7⟩ := modifyCurrentTask_run rMod
      rw [cur4, cur3] at cur7
      cases cur7
      rw [task4] at ht7
      cases ht7
      obtain ⟨g8, m8, rG, run9⟩ := run_bind_ok run8
      clear run8
      cases rG
      rw [childWait_releaseOrder] at run9
      obtain ⟨_, m9, rRel, rRet⟩ := run_bind_ok run9
      clear run9
      have k9 := release_none_run rRel
      obtain ⟨_, hmid⟩ := pure_run rRet
      subst hmid
      rw [k9]
      refine ⟨?_, ?_, ?_⟩
      · show m7.kernel.openFiles = _
        rw [hk7]
        show m4.kernel.openFiles = _
        rw [files4, k3]; rfl
      · show m7.kernel.drivers.kvm = _
        rw [hk7]
        show m4.kernel.drivers.kvm = _
        rw [kvm4, k3]; rfl
      · intro t'' ht''
        change m7.kernel.task? pid1 = some t'' at ht''
        rw [hk7, LinuxUserProofs.task?_setTask, if_pos rfl] at ht''
        cases ht''
        refine ⟨(by intro h; cases h), ?_⟩
        intro ctxv hp
        cases hp
        refine ⟨m3, m4, value, k3, rWait, rfl, rfl, ?_, ?_⟩
        · show m7.kernel.spaces = _
          rw [hk7]; rfl
        · show m7.kernel.backing = _
          rw [hk7]; rfl
  · rw [cur3] at hx
    cases hx
    rw [task3] at ht
    cases ht
    dsimp only at run6
    obtain ⟨t4, m6, rT, run7⟩ := run_bind_ok run6
    clear run6
    obtain ⟨hm6, ht4⟩ := getCurrentTask_run rT
    subst m6
    have curTask4 : m4.kernel.currentTask? = some {task with phase := .blocked en w} := by
      unfold KernelData.currentTask?
      rw [cur4, cur3, Option.bind_some, hk4, LinuxUserProofs.task?_setTask, if_pos rfl]
    rw [curTask4] at ht4
    cases ht4
    simp only [quiet, Bool.false_and, Bool.false_eq_true, ite_false] at run7
    obtain ⟨g8, m8, rG, run9⟩ := run_bind_ok run7
    clear run7
    cases rG
    rw [childWait_releaseOrder] at run9
    obtain ⟨_, m9, rRel, rRet⟩ := run_bind_ok run9
    clear run9
    have k9 := release_none_run rRel
    obtain ⟨_, hmid⟩ := pure_run rRet
    subst hmid
    rw [k9]
    refine ⟨?_, ?_, ?_⟩
    · show m4.kernel.openFiles = _
      rw [files4, k3]; rfl
    · show m4.kernel.drivers.kvm = _
      rw [kvm4, k3]; rfl
    · intro t'' ht''
      have : ({m4.kernel with current := m2.kernel.current} : KernelData).task? pid1 = m4.kernel.task? pid1 := rfl
      rw [this, hk4, LinuxUserProofs.task?_setTask, if_pos rfl] at ht''
      cases ht''
      exact ⟨(by intro h; cases h), (fun ctxv h => by cases h)⟩

/-- What a resumed child wait leaves in the kernel, as `growingStacks` sees it. -/
def ResumedWait (k0 : KernelData) (task : Task) (entry : SyscallEntry) (tid : Tid) (addr : BitVec 64)
    (kk : KernelData) : Prop :=
  ∃ kS, SameTables k0 kS ∧ kk.openFiles = kS.openFiles ∧ kk.drivers.kvm = kS.drivers.kvm ∧
    ∀ t'', kk.task? pid1 = some t'' → t''.phase ≠ .user ∧ ∀ ctxv, t''.phase = .parked ctxv →
      ∃ ctx1 after1 value, ctx1.kernel = ({kS with current := some pid1} : KernelData).setTask pid1
          {task with phase := .syscall entry} ∧
        (Wait4.resume (.pid tid) addr 0).run ctx1 = .ok (.returns value, after1) ∧ ctxv = entry.complete value ∧
        t''.space = task.space ∧ kk.spaces = after1.kernel.spaces ∧ kk.backing = after1.kernel.backing

theorem resume_release_wait {k0 : KernelData} {task : Task} {entry : SyscallEntry} {tid : Tid} {addr : BitVec 64}
    (found : k0.task? pid1 = some task) (phase : task.phase = .blocked entry (.child (.pid tid) addr 0))
    (quiet : task.signalPending = false) (noKvm : LinuxUserProofs.VM.NoKvm k0)
    {source next : Context} {value : BitVec 64} (before : SameTables k0 source.kernel)
    (run : (withDriverReleaseOnCompletion pid1 (Syscalls.resumeStep pid1)).run source = .ok (value, next)) :
    ResumedWait k0 task entry tid addr next.kernel := by
  have foundS : source.kernel.task? pid1 = some task := (task?_eq_of_tables before pid1).trans found
  unfold withDriverReleaseOnCompletion at run
  obtain ⟨g, m0, rG, run1⟩ := run_bind_ok run
  clear run
  cases rG
  simp only [foundS] at run1
  obtain ⟨v, mid, rStep, run2⟩ := run_bind_ok run1
  clear run1
  obtain ⟨files, kvm, tasks⟩ := resumeStep_wait rStep foundS phase quiet
  have noKvmMid : LinuxUserProofs.VM.NoKvm mid.kernel :=
    noKvm_of_tables noKvm (files.trans before.openFiles) (kvm.trans before.kvm)
  have nextEq : next = mid := by
    obtain ⟨g2, m2, rG2, run3⟩ := run_bind_ok run2
    clear run2
    cases rG2
    try dsimp only at run3
    split at run3
    · obtain ⟨_, m4, rRel, rRet⟩ := run_bind_ok run3
      have rel := LinuxUserProofs.VM.releaseUnheld_run_of_allKvmReferenced task.space mid noKvmMid.allKvmReferenced
      unfold Driver.releaseUnheld at rRel
      change Kvm.releaseUnheld task.space mid = _ at rRel
      rw [rel] at rRel
      cases rRel
      exact (pure_run rRet).2
    · exact (pure_run run3).2
  subst nextEq
  exact ⟨source.kernel, before, files, kvm, tasks⟩

set_option maxHeartbeats 1000000 in
/-- The reap on an edge that resumes PID 1's blocked wait4. -/
theorem wait_resume_case {e : Edge} {c : Call} {tid : Tid} {a : List Syscalls.Answer}
    (d : e.decision = .resume pid1 a) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (res : c.result = some (Int.ofNat tid.val))
    (big : 1 < tid.val) (small : tid.val < pidMaxLimit) (arg1 : c.args.arg1 = BitVec.ofNat 64 tid.val)
    (site : WaitSite e c) :
    ∃ (p : Process) (es : ExitStatus), e.before.external.process? tid.toProcessId = some p ∧
      p.exitStatus = some es ∧ ∀ bs, memory e.after pid1 c.args.arg2.toNat 4 = some bs →
        StatusRange es → Reports es (UInt32.ofNat (little bs)) := by
  obtain ⟨nz, arg4, ⟨task', found', filters, notify, quiet, waitEq⟩, files, vms⟩ := site
  have noKvm : LinuxUserProofs.VM.NoKvm e.before.external := ⟨files, vms⟩
  obtain ⟨_, task, entry, w, found, phase, _, _, hres⟩ := call_resume d call
  have tEq : task' = task := Option.some.inj (found'.symm.trans found)
  subst task'
  have wEq := waitEq entry w phase
  rw [arg1, arg4, setWidth_tid small] at wEq
  subst wEq
  rw [d] at step
  obtain ⟨result, runOk, hext⟩ := resume_step_run step
  obtain ⟨v, ctxE, bodyRun, hk⟩ := syscalls_run_ok runOk
  have post := growing_stacks_post (withDriverReleaseOnCompletion pid1 (Syscalls.resumeStep pid1))
    (fun kk => SameTables e.before.external kk)
    (fun _ kk => ResumedWait e.before.external task entry tid c.args.arg2 kk)
    (fun source value next before ran => resume_release_wait found phase quiet noKvm before ran)
    (fun kk id st cnt pm kd before => before.trans (sameTables_grow kk id st cnt pm kd))
    (SameTables.refl _) bodyRun
  obtain ⟨kS, sameS, _, _, tasks⟩ := post
  rw [← hk, ← hext] at tasks
  -- what PID 1 holds after the edge
  have value : ∃ val, callValue e.after pid1 = some val ∧ val.toInt = Int.ofNat tid.val := by
    cases hv : callValue e.after pid1 with
    | none => rw [hv] at hres; rw [hres] at res; cases res
    | some val =>
      rw [hv] at hres; rw [hres] at res
      exact ⟨val, rfl, Option.some.inj res⟩
  obtain ⟨val, hv, hval⟩ := value
  unfold callValue at hv
  cases ht : e.after.external.task? pid1 with
  | none => rw [ht] at hv; cases hv
  | some t'' =>
    rw [ht] at hv
    obtain ⟨notUser, parked⟩ := tasks t'' ht
    change (match t''.phase with
      | .user => some ((Machine.ThreadContext.capture e.after).get .rax)
      | .parked ctx => some (ctx.get .rax)
      | _ => none) = some val at hv
    split at hv
    · rename_i hu; exact absurd hu notUser
    · rename_i ctxv hp
      obtain ⟨ctx1, after1, value', hctx1, ran1, hcv, hsp, hspaces, hbacking⟩ := parked ctxv hp
      cases hv
      rw [hcv, complete_rax] at hval
      have vEq := value_of_toInt small hval
      subst vEq
      refine reap_of_run (e := e) (c := c) (task := {task with phase := .syscall entry}) small nz ?_ ?_ ?_
        (by intro en w h; cases h) ran1 ?_ (by rw [ht]; rfl) hspaces hbacking
      · rw [hctx1]; exact sameS.processes
      · rw [hctx1]; rfl
      · rw [hctx1, LinuxUserProofs.task?_setTask, if_pos rfl]
      · intro t' h; rw [ht] at h; cases h; exact hsp
    · cases hv

/-- The kernel's wait4 reap on one accepted edge, on either the first reply or a resumed wait. -/
theorem wait_reap_step : WaitReapStep := by
  intro e c tid step call who nr res big small arg1 arg3 site
  rcases call_cases call with ⟨a, d, _⟩ | ⟨a, d⟩
  · exact wait_reply_case d step call who nr res big small arg1 arg3 site
  · rw [who] at d
    exact wait_resume_case d step call res big small arg1 site

end ProvableZdr.Gate.Contracts.Attempt
