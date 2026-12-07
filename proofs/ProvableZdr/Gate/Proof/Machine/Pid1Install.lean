import ProvableZdr.Gate.Proof.Machine.Pid1Slots
import ProvableZdr.Gate.Proof.Files.WriteActions
import ProvableZdr.Gate.LinuxLemmas.FileTable

/-! # PID 1's allocating calls and the slot table

`pipe2` reserves the lowest free descriptor of the caller's table twice
(`Files.DescriptorReservation.lowest`) and installs a description of one pipe under each
(`Installs.pipe_run_at`, `pipe_run` with the two reservations kept). With slots 0 and 1
held and two of slots 2 to 7 free, both ends land in slots 2 to 7, each of which admits a pipe end,
so the slot table holds on the handler's kernel (`slots_pipe2`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls

/-! ## One installed description -/

theorem fileTable?_installed (k : KernelData) {id : FileTableId} {table : FileTable}
    (tabled : k.fileTable? id = some table) (fd : DescriptorNumber) (file : OpenFile)
    (flag : Bool) :
    (k.installOpenFile id fd file flag).fileTable? id =
      some (table.insert fd ⟨k.freshOpenFile, flag⟩) := by
  change (k.modifyFileTable id (·.insert fd ⟨k.freshOpenFile, flag⟩)).fileTable? id = _
  rw [fileTable?_modifyFileTable, if_pos rfl, tabled]
  rfl

/-- PID 1's descriptors after one install in its table: the new descriptor names the new
description, and every other descriptor reads as before. -/
theorem descriptorFile?_installed (s : KernelState) (k : KernelData) {init : Task}
    {table : FileTable} (found : k.task? pid1 = some init)
    (tabled : k.fileTable? init.fileTable = some table) (fd : DescriptorNumber) (file : OpenFile)
    (flag : Bool) (n : DescriptorNumber) :
    descriptorFile? {s with external := k.installOpenFile init.fileTable fd file flag} pid1 n =
      if n = fd then some file else descriptorFile? {s with external := k} pid1 n := by
  have task : (k.installOpenFile init.fileTable fd file flag).task? pid1 = some init := found
  have tbl := fileTable?_installed k tabled fd file flag
  simp only [descriptorFile?, Option.bind_eq_bind, task, found, Option.bind_some, tbl, tabled,
    descriptors_insert]
  split
  · simp only [Option.bind_some, openFiles_installOpenFile, if_true]
  · cases slot : table.descriptors.get? n with
    | none => rfl
    | some entry =>
      simp only [Option.bind_some, openFiles_installOpenFile]
      rw [if_neg (LinuxUserProofs.VM.descriptor_ne_freshOpenFile tabled slot)]

/-- The kinds of description each of PID 1's slots admits. -/
def SlotAdmits (fd : Nat) (target : OpenTarget) : Prop :=
  (fd = 0 → target = .file 6 ∨ target = .driver (.nsm 2)) ∧
  (fd = 1 → ∃ socket, target = .socket socket) ∧
  (fd = 2 → target = .file 7 ∨ ∃ pipe, target = .pipe pipe) ∧
  (3 ≤ fd → ∃ pipe, target = .pipe pipe) ∧ fd ≤ 7

theorem SlotAdmits.pipe {fd : Nat} {target : OpenTarget} (low : 2 ≤ fd) (high : fd ≤ 7)
    (pipe : ∃ id, target = .pipe id) : SlotAdmits fd target :=
  ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => .inr pipe, fun _ => pipe,
    high⟩

/-- The slot table after PID 1 installs a description its slot admits. -/
theorem Pid1FdsSlots.installed {s : KernelState} {k : KernelData} {init : Task}
    (old : Pid1FdsSlots {s with external := k}) (found : k.task? pid1 = some init)
    {fd : Nat} {file : OpenFile} (flag : Bool) (fits : SlotAdmits fd file.target) :
    Pid1FdsSlots {s with external := k.installOpenFile init.fileTable fd file flag} := by
  cases tabled : k.fileTable? init.fileTable with
  | none =>
    have tbl : (k.installOpenFile init.fileTable fd file flag).fileTable? init.fileTable = none := by
      change (k.modifyFileTable init.fileTable
        (·.insert fd ⟨k.freshOpenFile, flag⟩)).fileTable? init.fileTable = none
      rw [fileTable?_modifyFileTable, if_pos rfl, tabled]
      rfl
    have task : (k.installOpenFile init.fileTable fd file flag).task? pid1 = some init := found
    have empty : ∀ n, descriptorFile?
        {s with external := k.installOpenFile init.fileTable fd file flag} pid1 n = none := by
      intro n
      simp only [descriptorFile?, Option.bind_eq_bind, task, Option.bind_some, tbl,
        Option.bind_none]
    have free : ∀ n kind, Pid1OptionalDescriptor
        {s with external := k.installOpenFile init.fileTable fd file flag} n kind :=
      fun n _ => .inl (by rw [empty n]; rfl)
    exact ⟨free _ _, free _ _, free _ _, free _ _, free _ _, free _ _, free _ _, free _ _,
      fun n _ => empty n⟩
  | some table =>
    have at_ (n : Nat) (kind : OpenTarget → Prop)
        (slot : Pid1OptionalDescriptor {s with external := k} n kind)
        (accept : n = fd → kind file.target) :
        Pid1OptionalDescriptor
          {s with external := k.installOpenFile init.fileTable fd file flag} n kind := by
      unfold Pid1OptionalDescriptor
      rw [descriptorFile?_installed s k found tabled fd file flag n]
      split
      · rename_i same
        exact .inr ⟨file, rfl, accept same⟩
      · exact slot
    obtain ⟨at0, at1, at2, pipes, high⟩ := fits
    obtain ⟨nsm, sock, model, p3, p4, p5, p6, p7, above⟩ := old
    refine ⟨at_ 0 _ nsm (fun h => at0 h.symm), at_ 1 _ sock (fun h => at1 h.symm),
      at_ 2 _ model (fun h => at2 h.symm), at_ 3 _ p3 (fun h => pipes (h ▸ Nat.le_refl 3)),
      at_ 4 _ p4 (fun h => pipes (h ▸ (by decide : 3 ≤ 4))),
      at_ 5 _ p5 (fun h => pipes (h ▸ (by decide : 3 ≤ 5))),
      at_ 6 _ p6 (fun h => pipes (h ▸ (by decide : 3 ≤ 6))),
      at_ 7 _ p7 (fun h => pipes (h ▸ (by decide : 3 ≤ 7))), ?_⟩
    intro n large
    have ne : n ≠ fd :=
      Nat.ne_of_gt (Nat.lt_of_le_of_lt high (Nat.lt_of_lt_of_le (by decide) large))
    rw [descriptorFile?_installed s k found tabled fd file flag n, if_neg ne]
    exact above n large

/-! ## Lowest free descriptors -/

theorem lowestFree_spec {table : FileTable} {limit fd : Nat}
    (low : table.LowestFree limit 0 fd) :
    table.occupied fd = false ∧ ∀ c, c < fd → table.occupied c = true := by
  unfold FileTable.LowestFree at low
  rw [FileTable.lowestFree_eq] at low
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at low
  refine ⟨low.1.2, fun c lt => ?_⟩
  rcases low.2 c lt with bad | good
  · omega
  · exact good

theorem occupied_insert (table : FileTable) (fd n : DescriptorNumber) (entry : DescriptorEntry) :
    (table.insert fd entry).occupied n = (decide (n = fd) || table.occupied n) := by
  unfold FileTable.occupied
  rw [descriptors_insert]
  by_cases same : n = fd <;> simp [same, FileTable.insert]

namespace Installs
open LinuxUser.Syscalls.Files Walk Transfers

/-- What `pipe2` leaves: nothing a task can see, or descriptions of one pipe under the two lowest
free descriptors of the caller's table. -/
def PipedAt (k u : KernelData) (flag : Bool) : Prop :=
  Quiet k u ∨ ∃ (mid : KernelData) (caller : Task) (table : FileTable) (limit : Nat)
      (entry : DescriptorEntry) (rd wr : Nat) (f1 f2 : OpenFile) (id : PipeId)
      (pipes : Std.TreeMap PipeId LinuxUser.Pipe compare),
    Quiet k mid ∧ mid.currentTask? = some caller ∧ k.currentFileTable? = some table ∧
    table.LowestFree limit 0 rd ∧ (table.insert rd entry).LowestFree limit 0 wr ∧
    f1.target = .pipe id ∧ f2.target = .pipe id ∧
    u = { (mid.installOpenFile caller.fileTable rd f1 flag).installOpenFile caller.fileTable
      wr f2 flag with pipes := pipes }

private def LandsAt (k : KernelData) (flag : Bool) (op : SysM (BitVec 64)) : Prop :=
  ∀ {ctx last v}, Quiet k ctx.kernel → op.run ctx = .ok (v, last) → PipedAt k last.kernel flag

private theorem LandsAt.seq {k : KernelData} {flag : Bool} {α : Type} {op : SysM α}
    {f : α → SysM (BitVec 64)} (first : Quiets op) (rest : ∀ x, LandsAt k flag (f x)) :
    LandsAt k flag (op >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x (prior.trans (first left)) right

private theorem LandsAt.table {k : KernelData} {flag : Bool} {f : FileTable → SysM (BitVec 64)}
    (rest : ∀ table, k.currentFileTable? = some table → LandsAt k flag (f table)) :
    LandsAt k flag (getFileTable >>= f) := by
  intro ctx last v prior ran
  obtain ⟨table, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨same, tabled⟩ := run_getFileTable got
  subst same
  refine rest table ?_ prior tail
  have tasks : mid.kernel.task? = k.task? :=
    funext fun t => by simp only [KernelData.task?, prior.tasks]
  have tables : mid.kernel.fileTable? = k.fileTable? :=
    funext fun t => by simp only [KernelData.fileTable?, prior.tables]
  show (k.current.bind k.task?).bind (fun t => k.fileTable? t.fileTable) = some table
  rw [← prior.current, ← tasks, ← tables]
  exact tabled

private theorem LandsAt.ret {k : KernelData} {flag : Bool} (v : BitVec 64) :
    LandsAt k flag (pure v) := by
  rintro _ _ _ prior ⟨⟩; exact .inl prior

private theorem LandsAt.stop {k : KernelData} {flag : Bool} (err : Stop) :
    LandsAt k flag (throw err) := by
  rintro _ _ _ _ ⟨⟩

private theorem LandsAt.abort {k : KernelData} {flag : Bool} {α : Type} (err : Stop)
    (f : α → SysM (BitVec 64)) : LandsAt k flag ((throw err : SysM α) >>= f) := by
  rintro _ _ _ _ ⟨⟩

private theorem LandsAt.branch {k : KernelData} {flag : Bool} (c : Prop) [Decidable c]
    (yes no : SysM (BitVec 64)) (left : LandsAt k flag yes) (right : LandsAt k flag no) :
    LandsAt k flag (if c then yes else no) := by
  split <;> assumption

private theorem LandsAt.install {k : KernelData} {flag : Bool} {f : Task → SysM (BitVec 64)}
    (rest : ∀ caller, ∀ {ctx last v}, ctx.kernel.currentTask? = some caller →
      Quiet k ctx.kernel → (f caller).run ctx = .ok (v, last) → PipedAt k last.kernel flag) :
    LandsAt k flag (getCurrentTask >>= f) := by
  intro ctx last v prior ran
  obtain ⟨caller, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := run_getCurrentTask got
  rw [same] at tail
  exact rest caller found prior tail

set_option maxHeartbeats 1600000 in
/-- `pipe2` from a kernel that is `Quiet` from `k`, with the reservations it made. -/
theorem pipe_run_at (fildes : BitVec 64) (flags : BitVec 32) {k : KernelData} {ctx last : Context}
    {v : BitVec 64} (prior : Quiet k ctx.kernel)
    (ran : (Pipe.create fildes flags).run ctx = .ok (v, last)) :
    PipedAt k last.kernel (flags &&& OpenFlags.O_CLOEXEC != 0) := by
  refine (?_ : LandsAt k _ (Pipe.create fildes flags)) prior ran
  clear ran prior
  unfold Pipe.create
  repeat' (try dsimp only) <;> first
    | with_reducible refine LandsAt.seq (Reads.quiets Reads.allocation) (fun _ => ?_)
    | with_reducible refine LandsAt.table (fun table tabled => ?_)
    | with_reducible refine LandsAt.seq (Reads.quiets (Reads.limit _)) (fun _ => ?_)
    | with_reducible refine LandsAt.seq (Reads.quiets Reads.getState) (fun _ => ?_)
    | with_reducible refine LandsAt.seq (Reads.quiets Reads.answer) (fun _ => ?_)
    | with_reducible refine LandsAt.seq (Reads.quiets (Reads.reservation ..)) (fun _ => ?_)
    | with_reducible refine LandsAt.seq (Quiets.write ..) (fun _ => ?_)
    | with_reducible apply LandsAt.ret
    | with_reducible apply LandsAt.stop
    | with_reducible apply LandsAt.abort
    | with_reducible apply LandsAt.branch
    | split
  all_goals
    refine LandsAt.install (fun caller => ?_)
    intro ctx last v found prior ran
    have tail := run_get_bind ran
    try dsimp only at tail
    simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind] at tail
    obtain ⟨_, c1, first, tail⟩ := run_bind_ok tail
    cases first
    obtain ⟨_, c2, second, tail⟩ := run_bind_ok tail
    cases second
    obtain ⟨_, c3, third, tail⟩ := run_bind_ok tail
    cases third
    cases tail
    exact .inr ⟨ctx.kernel, caller, _, _, _, _, _, _, _, _, _, prior, found, tabled,
      DescriptorReservation.lowest _, DescriptorReservation.lowest _, rfl, rfl, rfl⟩

end Installs

/-- The slot table after PID 1's `pipe2`, with slots 0 and 1 held and two of slots 2 to 7 free. -/
theorem Pid1FdsSlots.piped {s : KernelState} {u : KernelData} {flag : Bool}
    (old : Pid1FdsSlots s) (current : s.external.current = some pid1)
    (held0 : Pid1SlotHeld s 0) (held1 : Pid1SlotHeld s 1)
    (free : ∃ a b : Nat, 2 ≤ a ∧ a < b ∧ b ≤ 7 ∧ Pid1SlotFree s a ∧ Pid1SlotFree s b)
    (piped : Installs.PipedAt s.external u flag) : Pid1FdsSlots {s with external := u} := by
  rcases piped with quiet |
    ⟨mid, caller, table, limit, entry, rd, wr, f1, f2, id, pipes, quiet, found, tabled, low1, low2,
      t1, t2, rfl⟩
  · exact old.of_back (u := {s with external := u}) (.of_kept quiet.kept)
  · have selected : mid.current = some pid1 := quiet.current.trans current
    have init : mid.task? pid1 = some caller := by
      simpa only [KernelData.currentTask?, selected, Option.bind_some] using found
    have was : s.external.task? pid1 = some caller := by
      simpa only [KernelData.task?, quiet.tasks] using init
    have tableK : s.external.fileTable? caller.fileTable = some table := by
      simpa only [KernelData.currentFileTable?, KernelData.currentTask?, current, Option.bind_some,
        was] using tabled
    have tableMid : mid.fileTable? caller.fileTable = some table := by
      simpa only [KernelData.fileTable?, quiet.tables] using tableK
    have occ : ∀ n, Pid1SlotHeld s n → table.occupied n = true := by
      intro n held
      obtain ⟨file, got⟩ := Option.isSome_iff_exists.mp held
      simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at got
      obtain ⟨task, tf, tbl, tt, e, slot, _⟩ := got
      cases Option.some.inj (was.symm.trans tf)
      cases Option.some.inj (tableK.symm.trans tt)
      unfold FileTable.occupied
      rw [slot]
      rfl
    obtain ⟨a, b, a2, ab, b7, freeA, freeB⟩ := free
    have fa := freeA caller table was tableK
    have fb := freeB caller table was tableK
    obtain ⟨open1, below1⟩ := lowestFree_spec low1
    obtain ⟨open2, below2⟩ := lowestFree_spec low2
    have rd0 : rd ≠ 0 := fun eq => by rw [eq, occ 0 held0] at open1; cases open1
    have rd1 : rd ≠ 1 := fun eq => by rw [eq, occ 1 held1] at open1; cases open1
    have rdA : rd ≤ a := Nat.le_of_not_lt fun lt => by
      have bad := below1 a lt
      rw [fa] at bad
      cases bad
    rw [occupied_insert] at open2
    have wrNe : wr ≠ rd := fun eq => by simp [eq] at open2
    have wr0 : wr ≠ 0 := fun eq => by simp [eq, occ 0 held0] at open2
    have wr1 : wr ≠ 1 := fun eq => by simp [eq, occ 1 held1] at open2
    have wrB : wr ≤ b := Nat.le_of_not_lt fun lt => by
      have bad := below2 b lt
      rw [occupied_insert, fb] at bad
      have ne : b ≠ rd := by omega
      simp [ne] at bad
    have slotsMid : Pid1FdsSlots {s with external := mid} :=
      old.of_back (u := {s with external := mid}) (.of_kept quiet.kept)
    have first := slotsMid.installed init (fd := rd) (file := f1) flag
      (.pipe (by omega) (by omega) ⟨id, t1⟩)
    have second := Pid1FdsSlots.installed (s := s)
      (k := mid.installOpenFile caller.fileTable rd f1 flag) (init := caller) first init
      (fd := wr) (file := f2) flag (.pipe (by omega) (by omega) ⟨id, t2⟩)
    exact second.of_back
      (u := {s with external :=
        { (mid.installOpenFile caller.fileTable rd f1 flag).installOpenFile caller.fileTable
          wr f2 flag with pipes := pipes }})
      ⟨.of_eq rfl, .of_eq rfl, fun new present => ⟨new, present, rfl⟩⟩

namespace Walk

/-- A catalog dispatch for a predicate of the kernel that the driver sweep keeps. -/
theorem dispatch_keeps {Φ : KernelData → Prop} {k : KernelData} {nr : BitVec 64}
    {raw answers cpu result} {handler : Handler} {post : Outcome → Prop}
    (which : catalog.lookup nr = some handler)
    (sweeps : ∀ a b, Handled a b → Φ a → Φ b)
    (footprint : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      Φ last.kernel ∧ post out)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    Φ result.kernel ∧ post result.outcome := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run
      { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨inner, mid, bodyRan, rest⟩ := run_bind_ok eq
    obtain ⟨holds, good⟩ := footprint bodyRan
    dsimp only at rest
    split at rest
    · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
      obtain ⟨same, _⟩ := run_getCurrentTask got
      subst same
      obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
      cases tail
      exact ⟨sweeps _ _ (driver _ sweep) holds, good⟩
    · cases rest
      exact ⟨holds, good⟩

end Walk

/-! ## `socket` (41) -/

namespace Installs
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Walk Transfers

/-- What `socket` leaves: a steady step, or a socket description under the lowest free descriptor
of the caller's table. -/
def SocketedAt (k u : KernelData) (flag : Bool) : Prop :=
  Steady k u ∨ ∃ (mid : KernelData) (caller : Task) (table : FileTable) (limit : Nat) (fd : Nat)
      (id : SocketId) (status : BitVec 32) (sockets : SocketTable),
    Steady k mid ∧ mid.currentTask? = some caller ∧ k.currentFileTable? = some table ∧
    table.LowestFree limit 0 fd ∧
    u = ({ mid with sockets := sockets } : KernelData).installOpenFile caller.fileTable fd
      { target := .socket id, offset := 0, status := status } flag

/-- lean-x86 `Socket.Create.execute`: every step before the install only reads, so a run
keeps the kernel or installs one socket description at the lowest free descriptor of the caller's
table. -/
private def Placed (k u : KernelData) (flag : Bool) : Prop :=
  u = k ∨ ∃ (caller : Task) (table : FileTable) (limit fd : Nat) (id : SocketId) (status : BitVec 32)
      (sockets : SocketTable), k.currentTask? = some caller ∧ k.currentFileTable? = some table ∧
    table.LowestFree limit 0 fd ∧
    u = ({ k with sockets := sockets } : KernelData).installOpenFile caller.fileTable fd
      { target := .socket id, offset := 0, status := status } flag

private def PlacedBy (k : KernelData) (flag : Bool) (op : SysM (BitVec 64)) : Prop :=
  ∀ {ctx last v}, ctx.kernel = k → op.run ctx = .ok (v, last) → Placed k last.kernel flag

private theorem PlacedBy.seq {k : KernelData} {flag : Bool} {α : Type} {op : SysM α}
    {f : α → SysM (BitVec 64)} (first : Reads op) (rest : ∀ x, PlacedBy k flag (f x)) :
    PlacedBy k flag (op >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x ((first left).trans prior) right

private theorem PlacedBy.ret {k : KernelData} {flag : Bool} (v : BitVec 64) :
    PlacedBy k flag (pure v) := by
  rintro _ _ _ prior ⟨⟩
  exact .inl prior

private theorem PlacedBy.branch {k : KernelData} {flag : Bool} (c : Prop) [Decidable c]
    (yes no : SysM (BitVec 64)) (left : PlacedBy k flag yes) (right : PlacedBy k flag no) :
    PlacedBy k flag (if c then yes else no) := by
  split <;> assumption

private theorem PlacedBy.table {k : KernelData} {flag : Bool} {f : FileTable → SysM (BitVec 64)}
    (rest : ∀ table, k.currentFileTable? = some table → PlacedBy k flag (f table)) :
    PlacedBy k flag (getFileTable >>= f) := by
  intro ctx last v prior ran
  obtain ⟨table, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨same, tabled⟩ := run_getFileTable got
  subst same
  exact rest table (prior ▸ tabled) prior tail

private theorem PlacedBy.task {k : KernelData} {flag : Bool} {f : Task → SysM (BitVec 64)}
    (rest : ∀ task, k.currentTask? = some task → PlacedBy k flag (f task)) :
    PlacedBy k flag (getCurrentTask >>= f) := by
  intro ctx last v prior ran
  obtain ⟨task, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := run_getCurrentTask got
  subst same
  exact rest task (prior ▸ found) prior tail

/-- The install reads the kernel and places the new socket at the reserved descriptor. -/
private theorem PlacedBy.install {k : KernelData} {flag : Bool} {task : Task} {table : FileTable}
    {limit fd : Nat} (found : k.currentTask? = some task) (tabled : k.currentFileTable? = some table)
    (lowest : table.LowestFree limit 0 fd) {f : Context → SysM (BitVec 64)}
    (step : ∀ (c : Context) {last v}, (f c).run c = .ok (v, last) → ∃ id status sockets,
      last.kernel = ({ c.kernel with sockets := sockets } : KernelData).installOpenFile task.fileTable fd
        { target := .socket id, offset := 0, status := status } flag) :
    PlacedBy k flag (get >>= f) := by
  intro ctx last v prior ran
  obtain ⟨id, status, sockets, eq⟩ := step ctx (run_get_bind ran)
  subst prior
  exact .inr ⟨task, table, limit, fd, id, status, sockets, found, tabled, lowest, eq⟩

private theorem placed (arguments : Create.Arguments) {ctx last : Context} {v : BitVec 64}
    (ran : (Create.execute arguments).run ctx = .ok (v, last)) :
    Placed ctx.kernel last.kernel arguments.closeOnExec := by
  refine (?_ : PlacedBy ctx.kernel _ (Create.execute arguments)) rfl ran
  clear ran
  unfold Create.execute
  repeat' (try dsimp only) <;> first
    | with_reducible refine PlacedBy.table (fun table tabled => ?_)
    | with_reducible refine PlacedBy.task (fun task found => ?_)
    | (with_reducible refine PlacedBy.install found tabled (DescriptorReservation.lowest (by assumption)) ?_
       intro c last v ran
       try dsimp only at ran
       try split at ran
       obtain ⟨_, mid, set, ret⟩ := run_bind_ok ran
       cases ret
       cases set
       exact ⟨_, _, _, rfl⟩)
    | with_reducible refine PlacedBy.seq (Reads.discard Reads.fileAllocError) (fun _ => ?_)
    | with_reducible refine PlacedBy.seq (Reads.sockCreate _) (fun _ => ?_)
    | with_reducible refine PlacedBy.seq (Reads.limit _) (fun _ => ?_)
    | with_reducible refine PlacedBy.seq Reads.getState (fun _ => ?_)
    | with_reducible refine PlacedBy.seq (Reads.reservation ..) (fun _ => ?_)
    | with_reducible apply PlacedBy.ret
    | with_reducible apply PlacedBy.branch
    | split

/-- A socket allocation changes the kernel only when it installs the socket and its open
description. On lean-x86 nothing is retained before the install, so `reserve` is not
used. -/
theorem socket_preserves_at (Φ : KernelData → Prop)
    (reserve : ∀ (k : KernelData) caller fd, Φ k → k.currentTask? = some caller → Φ (k.modifyFileTable caller.fileTable (·.retainCapacity fd)))
    (install : ∀ (k : KernelData) caller fd sockets id status flag, Φ k → k.currentTask? = some caller →
      Φ (({k with sockets} : KernelData).installOpenFile caller.fileTable fd
        {target := .socket id, status, offset := 0} flag))
    (args : Create.Arguments) : Files.WriteActions.KernelKeeps Φ (Create.execute args) := by
  intro ctx next value held ran
  rcases placed args ran with same | ⟨caller, _, _, fd, id, status, sockets, found, _, _, eq⟩
  · rw [same]; exact held
  · rw [eq]; exact install _ caller fd sockets id status _ held found

theorem socket_preserves (Φ : KernelData → Prop)
    (reserve : ∀ (k : KernelData) table fd, Φ k → Φ (k.modifyFileTable table (·.retainCapacity fd)))
    (install : ∀ (k : KernelData) table fd sockets id status flag, Φ k →
      Φ (({k with sockets} : KernelData).installOpenFile table fd
        {target := .socket id, status, offset := 0} flag))
    (args : Create.Arguments) : Files.WriteActions.KernelKeeps Φ (Create.execute args) :=
  socket_preserves_at Φ (fun k caller fd h _ => reserve k caller.fileTable fd h)
    (fun k caller fd sockets id status flag h _ => install k caller.fileTable fd sockets id status flag h) args

/-- `socket` with the reservation it made. -/
theorem socket_run_at (arguments : Create.Arguments) {ctx last : Context} {v : BitVec 64}
    (ran : (Create.execute arguments).run ctx = .ok (v, last)) :
    SocketedAt ctx.kernel last.kernel arguments.closeOnExec := by
  rcases placed arguments ran with same | ⟨caller, table, limit, fd, id, status, sockets, found, tabled, low, eq⟩
  · rw [same]; exact .inl (Steady.refl _)
  · exact .inr ⟨ctx.kernel, caller, table, limit, fd, id, status, sockets, Steady.refl _, found, tabled,
      low, eq⟩

end Installs

/-- The slot table after PID 1's `socket`, with slot 0 held and slot 1 free. -/
theorem Pid1FdsSlots.socketed {s : KernelState} {u : KernelData} {flag : Bool}
    (old : Pid1FdsSlots s) (current : s.external.current = some pid1)
    (held0 : Pid1SlotHeld s 0) (free1 : Pid1SlotFree s 1)
    (made : Installs.SocketedAt s.external u flag) : Pid1FdsSlots {s with external := u} := by
  rcases made with steady |
    ⟨mid, caller, table, limit, fd, id, status, sockets, steady, found, tabled, low, rfl⟩
  · exact old.of_back (u := {s with external := u}) (.of_replied steady.handled.replied)
  · have selected : mid.current = some pid1 := steady.current.trans current
    have init : mid.task? pid1 = some caller := by
      simpa only [KernelData.currentTask?, selected, Option.bind_some] using found
    have was : s.external.task? pid1 = some caller := by
      simpa only [KernelData.task?, steady.tasks] using init
    have tableK : s.external.fileTable? caller.fileTable = some table := by
      simpa only [KernelData.currentFileTable?, KernelData.currentTask?, current, Option.bind_some,
        was] using tabled
    have occ0 : table.occupied 0 = true := by
      obtain ⟨file, got⟩ := Option.isSome_iff_exists.mp held0
      simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at got
      obtain ⟨task, tf, tbl, tt, e, slot, _⟩ := got
      cases Option.some.inj (was.symm.trans tf)
      cases Option.some.inj (tableK.symm.trans tt)
      unfold FileTable.occupied
      rw [slot]
      rfl
    have f1 := free1 caller table was tableK
    obtain ⟨open1, below⟩ := lowestFree_spec low
    have fd0 : fd ≠ 0 := fun eq => by rw [eq, occ0] at open1; cases open1
    have fd1 : fd ≤ 1 := Nat.le_of_not_lt fun lt => by
      have bad := below 1 lt
      rw [f1] at bad
      cases bad
    obtain rfl : fd = 1 := by omega
    have slotsMid : Pid1FdsSlots {s with external := mid} :=
      old.of_back (u := {s with external := mid}) (.of_replied steady.handled.replied)
    have allocated : Pid1FdsSlots {s with external := ({ mid with sockets := sockets } : KernelData)} :=
      slotsMid.of_back (u := {s with external := ({ mid with sockets := sockets } : KernelData)})
        ⟨.of_eq rfl, .of_eq rfl, fun new present => ⟨new, present, rfl⟩⟩
    exact allocated.installed (k := ({ mid with sockets := sockets } : KernelData)) init flag
      ⟨fun h => absurd h (by decide), fun _ => ⟨id, rfl⟩, fun h => absurd h (by decide),
        fun h => absurd h (by decide), by decide⟩

/-- The slot table on the kernel PID 1's `pipe2` (293) returns, with slots 0 and 1 held and two of
slots 2 to 7 free. -/
theorem slots_pipe2 {s : KernelState} {raw answers cpu r} (old : Pid1FdsSlots s)
    (current : s.external.current = some pid1)
    (held0 : Pid1SlotHeld s 0) (held1 : Pid1SlotHeld s 1)
    (free : ∃ a b : Nat, 2 ≤ a ∧ a < b ∧ b ≤ 7 ∧ Pid1SlotFree s a ∧ Pid1SlotFree s b)
    (ran : Syscalls.execute s.external 293 raw answers cpu = .ok r) :
    Pid1FdsSlots {s with external := r.kernel} := by
  refine (Walk.dispatch_keeps (Φ := fun k => Pid1FdsSlots {s with external := k})
    (post := fun _ => True)
    (handler := Handler.returning fun raw =>
      growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) rfl ?_ (fun body => ?_) ran).1
  · intro a b handled held
    exact Pid1FdsSlots.of_back (s := {s with external := a}) (u := {s with external := b}) held
      (.of_replied handled.replied)
  · obtain ⟨v, inner, _⟩ := Walk.returning_run body
    refine ⟨?_, trivial⟩
    have piped := Installs.retry_fields (P := fun k => Quiet s.external k)
      (Q := fun k => Installs.PipedAt s.external k
        (raw.arg2.setWidth 32 &&& LinuxUser.Syscalls.Files.OpenFlags.O_CLOEXEC != 0))
      (fun k id start count permissions kind held =>
        held.trans (Quiet.grow k id start count permissions kind))
      (fun held ran => Installs.pipe_run_at _ _ held ran) (Quiet.refl _) inner
    exact old.piped current held0 held1 free piped

/-- The slot table on the kernel PID 1's `socket` (41) returns, with slot 0 held and slot 1
free. -/
theorem slots_socket {s : KernelState} {raw answers cpu r} (old : Pid1FdsSlots s)
    (current : s.external.current = some pid1)
    (held0 : Pid1SlotHeld s 0) (free1 : Pid1SlotFree s 1)
    (ran : Syscalls.execute s.external 41 raw answers cpu = .ok r) :
    Pid1FdsSlots {s with external := r.kernel} := by
  refine (Walk.dispatch_keeps (Φ := fun k => Pid1FdsSlots {s with external := k})
    (post := fun _ => True)
    (handler := Handler.returning fun raw =>
      LinuxUser.Syscalls.Socket.Create.execute
        (LinuxUser.Syscalls.Socket.Create.Arguments.decode raw)) rfl ?_ (fun body => ?_) ran).1
  · intro a b handled held
    exact Pid1FdsSlots.of_back (s := {s with external := a}) (u := {s with external := b}) held
      (.of_replied handled.replied)
  · obtain ⟨v, inner, _⟩ := Walk.returning_run body
    exact ⟨old.socketed current held0 free1 (Installs.socket_run_at _ inner), trivial⟩

end ProvableZdr.Gate.Proof
