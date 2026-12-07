import ProvableZdr.Gate.Proof.Machine.Extra.ReadCopy
import ProvableZdr.Gate.Proof.Machine.Extra.WaitPages
import ProvableZdr.Gate.Proof.Files.PrivateCopy

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

abbrev WriterPages (k : KernelData) := ProvableZdr.Gate.Proof.Files.PrivatePages (fun _ => False) k
abbrev sameExceptBacking (k u : KernelData) : Prop := u = {k with backing := u.backing}

private theorem pages_after {k u : KernelData} (pages : WriterPages k) (saved : sameExceptBacking k u) :
    WriterPages u := by
  refine ⟨?_, fun _ _ _ _ _ _ _ _ no => no⟩
  intro sp row
  have found : k.space? ⟨0⟩ = some sp := by simpa only [KernelData.space?, show u.spaces = k.spaces from by rw [show u = {k with backing := u.backing} from saved]] using row
  exact pages.anonymous sp found

/-- During a scatter into PID 1's anonymous writable pages, following segments
see the same mappings and the backing bytes written by earlier segments. -/
structure WriteFrame (k : KernelData) (c last : Context) : Prop where
  tables : sameExceptBacking k last.kernel
  growth : last.failedGrowths ≠ none
  length : last.answers.length ≤ c.answers.length

def WriteStep {α : Type} (k : KernelData) (a : SysM α) : Prop :=
  ∀ c, sameExceptBacking k c.kernel → c.failedGrowths ≠ none →
    match a.run c with
    | .ok (_,last) => WriteFrame k c last
    | .error why => ReadStop k c why

namespace WriteStep

private theorem from_read {k : KernelData} {α} {a : SysM α}
    (read : ∀ u, sameExceptBacking k u → ReadStep u a) : WriteStep k a := by
  intro c tables scope
  have h := read c.kernel tables c rfl scope
  cases ran : a.run c with
  | error why =>
    rw [ran] at h
    refine ⟨⟨h.quiet, ?_⟩, h.packet⟩
    intro sid start count left eq
    obtain ⟨m, hit⟩ := h.upper _ _ _ _ eq
    exact ⟨m,by simpa only [KernelData.mappingAt?, KernelData.space?, show c.kernel.spaces = k.spaces from by rw [show c.kernel = {k with backing := c.kernel.backing} from tables]] using hit⟩
  | ok pair =>
    obtain ⟨v,last⟩ := pair
    rw [ran] at h
    exact ⟨by rw [h.kernel]; exact tables, h.activeGrowth, h.length⟩

private theorem of_bind {α β} {k : KernelData} {a : SysM α} {f : α → SysM β} (first : WriteStep k a)
    (rest : ∀ x, WriteStep k (f x)) : WriteStep k (a >>= f) := by
  intro c tables scope
  have h := first c tables scope
  rw [StateT.run_bind]
  cases step : a.run c with
  | error why => simpa only [step,bind,Except.bind] using h
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [step] at h
    have r := rest x mid h.tables h.growth
    dsimp only [bind,Except.bind]
    cases tail : (f x).run mid with
    | error why =>
      rw [tail] at r
      refine ⟨r.toCopyStop, ?_⟩
      intro sid start count left eq
      have pos := List.length_pos_iff.mpr (r.packet _ _ _ _ eq)
      exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le pos h.length)
    | ok pair =>
      obtain ⟨y,last⟩ := pair
      rw [tail] at r
      exact ⟨r.tables,r.growth,Nat.le_trans r.length h.length⟩

private theorem of_forIn {α β : Type} {k : KernelData} (xs : List α) (initial : β)
    {f : α → β → SysM (ForInStep β)} (step : ∀ x ∈ xs, ∀ v, WriteStep k (f x v)) :
    WriteStep k (forIn xs initial f) := by
  induction xs generalizing initial with
  | nil => exact from_read fun u _ => ReadStep.of_pure u _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply of_bind (step x (by simp) initial)
    intro item
    cases item with
    | done v => exact from_read fun u _ => ReadStep.of_pure u _
    | yield v => exact ih v (fun y mem => step y (by simp [mem]))

private theorem answer (k : KernelData) : ReadStep k readAnswer := by
  intro c same scope
  cases packet : c.answers with
  | nil =>
    simp [readAnswer, packet, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.bind, Except.pure]
    exact ⟨⟨.input _, fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
  | cons a rest =>
    simp [readAnswer, packet, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      set, MonadStateOf.set, StateT.set, pure, StateT.pure, Except.bind, Except.pure]
    exact ⟨same,scope,by simp [packet]⟩

private theorem shortCopy (k : KernelData) (n len) : ReadStep k (checkShortCopyFault n len) := by
  unfold checkShortCopyFault
  repeat' first
    | with_reducible apply ReadStep.of_pure
    | with_reducible apply ReadStep.of_invalid
    | with_reducible apply answer
    | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
    | split

private theorem if_check {k : KernelData} {β} (p : Prop) [Decidable p] {a : SysM Unit} {f : Unit → SysM β}
    (first : WriteStep k a) (rest : ∀ x, WriteStep k (f x)) :
    WriteStep k (if p then a >>= f else f ()) := by
  split
  · exact of_bind first rest
  · exact rest ()

/-- One copy-out to PID 1's private pages, however it ends (`writeUserBytesEnd`). -/
theorem ended {k : KernelData} {t : Task} {sp : AddressSpace} (pages : WriterPages k)
    (row : k.currentTask? = some t) (pidSpace : t.space = ⟨0⟩) (space : k.currentSpace? = some sp)
    (addr : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    WriteStep k (writeUserBytesEnd addr bytes n full) := by
  unfold writeUserBytesEnd
  dsimp +zetaHave only
  apply if_check _ _ (fun _ => ?_)
  · apply from_read
    intro u saved
    apply ReadStep.access
    intro other hit
    have lookup : u.currentTask? = k.currentTask? := by rw [show u = {k with backing := u.backing} from saved]; rfl
    have same := Option.some.inj ((lookup.trans row).symm.trans hit)
    subst other
    rw [pidSpace]
    exact write_no_past_end (pages_after pages saved).anonymous _ _
  · intro c saved growth
    have kept : c.kernel.currentSpace? = k.currentSpace? := by rw [show c.kernel = {k with backing := c.kernel.backing} from saved]; rfl
    have found := kept.trans space
    have selected : c.kernel.currentTask? = some t := by rw [show c.kernel = {k with backing := c.kernel.backing} from saved]; exact row
    have still : WriteFrame k c c := ⟨saved,growth,Nat.le_refl _⟩
    have invalid : ReadStop k c (.input .invalid) :=
      ⟨⟨.input _, fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
    simp [getAddressSpace, found, get, getThe, MonadStateOf.get, StateT.get, StateT.run, bind,
      StateT.bind, pure, StateT.pure, Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw]
    by_cases outside : Memory.Range.taskSize < addr.toNat ∨ full = true ∧ AddressSpace.isUserRange addr.toNat bytes.length = false
    · by_cases zero : n = 0 <;> simp only [outside, zero, ite_true, ite_false]
      · exact still
      · exact invalid
    simp only [outside, ite_false]
    by_cases many : min bytes.length (Memory.Range.taskSize - addr.toNat) < n
    · simp only [many, ite_true]
      exact invalid
    simp only [many, ite_false]
    cases ok : c.kernel.copyToUser addr.toNat (bytes.take n) with
    | none => exact invalid
    | some copied =>
      have tables := (ProvableZdr.Gate.Proof.Files.private_copy_memory (pages_after pages saved) selected pidSpace ok).1
      let accessible := sp.accessiblePrefix c.kernel.backing .write addr.toNat (min bytes.length (Memory.Range.taskSize - addr.toNat))
      dsimp only [StateT.bind, bind, Except.bind]
      cases answer : (checkShortCopyFault n accessible).run c with
      | error why =>
        have h := from_read (k := k) (fun u _ => shortCopy u n accessible) c saved growth
        rw [answer] at h
        change (checkShortCopyFault n accessible) c = .error why at answer
        rw [answer]
        exact h
      | ok pair =>
        obtain ⟨_,mid⟩ := pair
        have h := shortCopy c.kernel n accessible c rfl growth
        rw [answer] at h
        change (checkShortCopyFault n accessible) c = .ok ((),mid) at answer
        rw [answer]
        dsimp only [setKernel, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind,
          Except.bind, pure, StateT.pure, Except.pure]
        refine ⟨?_,h.activeGrowth,h.length⟩
        change copied = {k with backing := copied.backing}
        calc
          copied = {c.kernel with backing := copied.backing} := tables
          _ = {k with backing := copied.backing} := by rw [show c.kernel = {k with backing := c.kernel.backing} from saved]

theorem counted {k : KernelData} {t : Task} {sp : AddressSpace} (pages : WriterPages k)
    (row : k.currentTask? = some t) (pidSpace : t.space = ⟨0⟩) (space : k.currentSpace? = some sp)
    (addr : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    WriteStep k (writeUserBytesWithCount addr bytes n full) := by
  unfold writeUserBytesWithCount
  exact of_bind (ended pages row pidSpace space addr bytes n full)
    (fun _ => from_read fun u _ => ReadStep.of_pure u _)

local macro "write_walk" : tactic => `(tactic| (try dsimp +zetaHave only) <;> first
  | with_reducible exact from_read (fun _ _ => ReadStep.of_pure _ _)
  | with_reducible exact from_read (fun _ _ => ReadStep.of_invalid _)
  | with_reducible exact from_read (fun _ _ => answer _)
  | with_reducible refine of_bind ?_ (fun _ => ?_)
  | split)

/-- The scatter loop can stop midway through any segment or finish the chosen
prefix. All preceding stores keep the mappings used by subsequent growth checks. -/
theorem scatter {k : KernelData} {t : Task} {sp : AddressSpace} (pages : WriterPages k)
    (row : k.currentTask? = some t) (pidSpace : t.space = ⟨0⟩) (space : k.currentSpace? = some sp)
    (bs : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    WriteStep k (LinuxUser.Syscalls.Files.scatterWithCount bs bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first
    | (with_reducible apply of_forIn; intro b member st)
    | with_reducible apply ended pages row pidSpace space
    | write_walk

/-- Reading the reply's count (`readCount`) only consumes an answer. -/
theorem countStep (k : KernelData) : WriteStep k LinuxUser.Syscalls.readCount := by
  unfold LinuxUser.Syscalls.readCount
  repeat' write_walk

/-- A pipe read's count is accepted within the bytes it took and is malformed input past them. -/
theorem ofCountStep (k : KernelData) (available n : Nat) :
    WriteStep k (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount
  repeat' write_walk

theorem discardStep {α : Type} {k : KernelData} {a : SysM α} (first : WriteStep k a) : WriteStep k (discard a) :=
  show WriteStep k (a >>= fun _ => pure PUnit.unit) from of_bind first (fun _ => from_read fun u _ => ReadStep.of_pure u _)

/-- Retry stack growth maintains the page provenance needed by a PID-1 copy-out. -/
theorem pages_after_growth {h s w k} (inv : Invariant installed h s w) (growth : KernelFrame.Grows s.external k) :
    WriterPages k :=
  ⟨fun _ sp _ _ found => growth_anonymous inv growth sp found, fun _ _ _ _ _ _ _ _ no => no⟩

end WriteStep

/-- A computation whose failures, from a state that differs from `k` only in its backing, are
copy stops. Its successful results are not constrained, so a step after the copies may change
other tables. -/
def StopsOnly {α : Type} (k : KernelData) (a : SysM α) : Prop :=
  ∀ c why, sameExceptBacking k c.kernel → c.failedGrowths ≠ none → a.run c = .error why → ReadStop k c why

namespace StopsOnly

theorem of_bind {α β : Type} {k : KernelData} {a : SysM α} {f : α → SysM β} (first : WriteStep k a)
    (rest : ∀ x, StopsOnly k (f x)) : StopsOnly k (a >>= f) := by
  intro c why tables growth err
  have h := first c tables growth
  rw [StateT.run_bind] at err
  cases step : a.run c with
  | error w =>
    rw [step] at h err
    cases err
    exact h
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [step] at h err
    have r := rest x mid why h.tables h.growth err
    refine ⟨r.toCopyStop,fun sid start count left eq => ?_⟩
    exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (r.packet _ _ _ _ eq)) h.length)

theorem of_noError {α : Type} {k : KernelData} {a : SysM α} (never : ∀ c why, a.run c ≠ .error why) :
    StopsOnly k a :=
  fun c why _ _ err => (never c why err).elim

end StopsOnly

namespace FullCopy

/-- A computation that never asks for stack growth. -/
def NoGrow {α : Type} (a : SysM α) : Prop :=
  ∀ c why, a.run c = .error why → ∀ sid start count left, why ≠ .input (.grewStack sid start count left)

theorem NoGrow.bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : NoGrow a)
    (rest : ∀ x, NoGrow (f x)) : NoGrow (a >>= f) := by
  intro c why err
  rw [StateT.run_bind] at err
  cases step : a.run c with
  | error w => rw [step] at err; cases err; exact first c _ step
  | ok p =>
    obtain ⟨x,mid⟩ := p
    rw [step] at err
    exact rest x mid why err

theorem NoGrow.pure {α : Type} (x : α) : NoGrow (Pure.pure x : SysM α) := by
  intro c why err; cases err

theorem NoGrow.invalid {α : Type} : NoGrow (throw (.input .invalid) : SysM α) := by
  intro c why err; cases err; intro _ _ _ _ h; cases h

theorem NoGrow.answer : NoGrow readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ why err
  cases answers with
  | nil => cases err; intro _ _ _ _ h; cases h
  | cons a rest => cases err

theorem NoGrow.shortCopy (n len : Nat) : NoGrow (checkShortCopyFault n len) := by
  unfold checkShortCopyFault
  repeat' first
    | with_reducible apply NoGrow.pure
    | with_reducible apply NoGrow.invalid
    | with_reducible apply NoGrow.answer
    | with_reducible refine NoGrow.bind ?_ (fun _ => ?_)
    | split

/-- With its whole range writable, a copy-out's access check passes without changing anything. -/
theorem access_full {c : Context} {t : Task} {sp : AddressSpace} {access : AddressSpace.Access}
    {address length : Nat} (row : c.kernel.currentTask? = some t) (area : c.kernel.space? t.space = some sp)
    (past : c.kernel.pastEndStop? t.space access address length = none)
    (full : sp.accessiblePrefix c.kernel.backing access address length = length)
    (growth : c.failedGrowths ≠ none) :
    (checkUserAccess access address length).run c = .ok ((), c) := by
  obtain ⟨failed,fs⟩ := Option.ne_none_iff_exists'.mp growth
  simp [checkUserAccess, checkUserAccessFor, row, past, StateT.run_bind, StateT.run_get, pure_bind,
    ProvableZdr.Gate.Contracts.Attempt.checkStackGrowthFor_def, fs, area, full,
    bind, StateT.bind, StateT.run, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.bind, Except.pure]

/-- One copy of a nonempty prefix into a single buffer that holds it is that buffer's copy-out. -/
theorem scatter_single {c : Context} {a m : Nat} {bytes : List UInt8} {copied : Nat}
    (nonempty : bytes ≠ []) (fits : bytes.length ≤ m) :
    (Files.scatterWithCount [⟨a,m⟩] bytes copied).run c =
      (writeUserBytesEnd (BitVec.ofNat 64 a) bytes (min copied bytes.length) true).run c := by
  have len : min m bytes.length = bytes.length := Nat.min_eq_right fits
  have full : bytes.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
  have nz : (bytes.length == 0) = false := by
    cases bytes with
    | nil => exact (nonempty rfl).elim
    | cons _ _ => rfl
  unfold Files.scatterWithCount
  simp only [List.forIn_cons, List.forIn_nil, full, len, nz, Bool.false_eq_true, ↓reduceIte, List.take_length,
    List.drop_length]
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind]
  cases h : (writeUserBytesEnd (BitVec.ofNat 64 a) bytes (min copied bytes.length) true).run c with
  | error e => rfl
  | ok p =>
    obtain ⟨e,c'⟩ := p
    cases e <;> rfl

/-- A copy-out whose bounded range is in user memory and writable never asks for stack growth, and
one stopped by the reply after a first byte and short of its end is the environment's fault. -/
theorem ended_full {c : Context} {t : Task} {sp : AddressSpace} (row : c.kernel.currentTask? = some t)
    (area : c.kernel.space? t.space = some sp) (space : c.kernel.currentSpace? = some sp)
    {addr : BitVec 64} {bytes : List UInt8} {n : Nat}
    (inRange : addr.toNat + bytes.length ≤ Memory.Range.taskSize)
    (past : c.kernel.pastEndStop? t.space .write addr.toNat bytes.length = none)
    (full : sp.accessiblePrefix c.kernel.backing .write addr.toNat bytes.length = bytes.length)
    (growth : c.failedGrowths ≠ none) :
    match (writeUserBytesEnd addr bytes n true).run c with
    | .error why => ∀ sid start count left, why ≠ .input (.grewStack sid start count left)
    | .ok (ended, _) => n ≠ 0 → n < bytes.length → ended = .environmentFault := by
  have bounded : min bytes.length (Memory.Range.taskSize - addr.toNat) = bytes.length := by omega
  have low : addr.toNat ≤ Memory.Range.taskSize := by omega
  have notHigh : ¬ addr.toNat > Memory.Range.taskSize := by omega
  have user : AddressSpace.isUserRange addr.toNat bytes.length = true := by
    simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq]
    change addr.toNat + bytes.length ≤ AddressSpace.userAddressLimit at inRange
    omega
  have checked := access_full row area past full growth
  have spaceRun : getAddressSpace.run c = .ok (sp,c) := by
    simp [getAddressSpace, space, StateT.run_bind, StateT.run_get, pure_bind]; rfl
  unfold writeUserBytesEnd
  simp only [low, notHigh, user, bounded, decide_true, decide_false, Bool.not_true, Bool.false_or,
    Bool.true_and, Bool.and_true, Bool.or_false, Bool.not_false, Bool.true_or, Bool.false_and, ↓reduceIte,
    Bool.and_false, Bool.false_eq_true]
  have okb : ∀ {α β : Type} (x : α) (f : α → Except Stop β), (Except.ok x >>= f) = f x :=
    fun _ _ => rfl
  have errb : ∀ {α β : Type} (e : Stop) (f : α → Except Stop β), (Except.error e >>= f) = Except.error e :=
    fun _ _ => rfl
  have thr : ∀ {α : Type} (e : Stop) (c : Context), (throw e : SysM α).run c = .error e :=
    fun _ _ => rfl
  rw [StateT.run_bind, checked, okb]
  dsimp only
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [StateT.run_bind, spaceRun, okb]
  dsimp only
  by_cases big : n > bytes.length
  · simp only [big, ↓reduceIte]
    rw [StateT.run_bind, thr, errb]
    intro _ _ _ _ h; cases h
  · simp only [big, ↓reduceIte, full]
    cases cp : c.kernel.copyToUser addr.toNat (List.take n bytes) with
    | none =>
      simp only []
      rw [thr]
      intro _ _ _ _ h; cases h
    | some copied =>
      simp only []
      rw [StateT.run_bind]
      cases sc : (checkShortCopyFault n bytes.length).run c with
      | error w =>
        rw [errb]
        exact NoGrow.shortCopy n bytes.length c w sc
      | ok q =>
        obtain ⟨u,c2⟩ := q
        rw [okb]
        dsimp only
        show n ≠ 0 → n < bytes.length →
          (if (n == bytes.length) = true then CopyEnd.completed
            else if n < bytes.length then CopyEnd.environmentFault else CopyEnd.memoryFault) = .environmentFault
        intro _ less
        have ne : (n == bytes.length) = false := by simp only [beq_eq_false_iff_ne]; omega
        simp only [ne, less, Bool.false_eq_true, ↓reduceIte]

end FullCopy
end ProvableZdr.Gate.Proof.Extra.KernelStop
