import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReplyPath
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecWalk
import ProvableZdr.Gate.LinuxLemmas.ExecveGrowth
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

/-! # `ExecNoGrowth`: no copy of the setup child's `execve` grows a stack

`checkStackGrowthFor` returns at once when every byte of the range it checks is accessible
(`accessiblePrefix = length`). A byte the child's space reads (`readByte?`) on a page whose backing
is allocated is accessible, so a check over readable bytes neither grows a stack nor asks for a
growth (`check_none`, `access_none`, `string_none`). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecNoGrowthProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs
open Extra Extra.ChildTrack KernelFrame
open Sub.ChildExecPath

/-! ## Accessible bytes -/

/-- Every page's backing in `sp` is allocated in `b`. -/
def Alloc (sp : AddressSpace) (b : BackingStore) : Prop :=
  ∀ (page : Nat) (pb : BackingStore.PageId),
    (sp.pages[page]?).bind (·.backing) = some pb → pb < b.nextPage

/-- Every byte of `[a, a + n)` reads in `sp`. -/
def Readable (sp : AddressSpace) (b : BackingStore) (a n : Nat) : Prop :=
  ∀ i < n, ∃ v, sp.readByte? b .read (a + i) = some v

theorem Readable.mono {sp b a n m} (r : Readable sp b a n) (le : m ≤ n) : Readable sp b a m :=
  fun i lt => r i (Nat.lt_of_lt_of_le lt le)

/-- A readable byte on an allocated page: its mapping lets the kernel read it and its backing is
allocated. -/
theorem allows_of_read {sp : AddressSpace} {b : BackingStore} {a v} (alloc : Alloc sp b)
    (rd : sp.readByte? b .read a = some v) :
    ∃ m pb, sp.mapping? (a / BackingStore.pageSize) = some m ∧ m.backing = some pb ∧
      m.kernelAllows .read = true ∧ pb < b.nextPage := by
  cases row : sp.mappingAt? a with
  | none => simp [AddressSpace.readByte?, AddressSpace.resolve, row] at rd
  | some m =>
    cases back : m.backing with
    | none => simp [AddressSpace.readByte?, AddressSpace.resolve, row, back] at rd
    | some pb =>
      have loc : LinuxUserProofs.Memory.location sp a = some (pb, a % BackingStore.pageSize) := by
        simp [LinuxUserProofs.Memory.location, AddressSpace.resolve, row, back]
      have perm : m.permissions.allows .read = true := by
        cases hp : m.permissions.allows .read
        · simp [AddressSpace.readByte?, AddressSpace.resolve, row, back, hp] at rd
        · rfl
      refine ⟨m, pb, by simpa [AddressSpace.mappingAt?] using row, back, ?_,
        alloc _ _ (VM.location_backing_page loc)⟩
      simp [AddressSpace.Mapping.kernelAllows, AddressSpace.Mapping.present, perm, back]

-- Adapted from Sub/ReadParts/MachineBssRel.lean (`bss_accessiblePrefix`, private there), for reads.
theorem accessible_of_readable {sp : AddressSpace} {b : BackingStore} {a len : Nat}
    (alloc : Alloc sp b) (r : Readable sp b a len) : sp.accessiblePrefix b .read a len = len := by
  unfold AddressSpace.accessiblePrefix
  by_cases h0 : len = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hGo : ∀ pages last, a ≤ last → last < a + len →
        pages = (a + len - 1) / BackingStore.pageSize - last / BackingStore.pageSize + 1 →
        AddressSpace.accessiblePrefix.go sp b .read a len last pages = a + len := by
      intro pages
      induction pages with
      | zero => intro last _ _ hP; omega
      | succ p ih =>
        intro last hlo hlt hP
        unfold AddressSpace.accessiblePrefix.go
        obtain ⟨v, rd⟩ := r (last - a) (by omega)
        rw [Nat.add_sub_of_le hlo] at rd
        obtain ⟨mp, pb, hmap, hback, hperm, hpb⟩ := allows_of_read alloc rd
        have halloc : Option.any b.allocated mp.backing = true := by
          simp [hback, Option.any, BackingStore.allocated, hpb]
        simp only [hmap, hperm, halloc, Bool.and_self, ↓reduceIte]
        by_cases hEnd : min (a + len) ((last / BackingStore.pageSize + 1) * BackingStore.pageSize) = a + len
        · rw [hEnd]
          have hp0 : p = 0 := by
            have hle : a + len ≤ (last / BackingStore.pageSize + 1) * BackingStore.pageSize := by omega
            have hdiv : (a + len - 1) / BackingStore.pageSize ≤ last / BackingStore.pageSize := by
              unfold BackingStore.pageSize at hle ⊢; omega
            omega
          subst hp0
          rfl
        · have hnext : min (a + len) ((last / BackingStore.pageSize + 1) * BackingStore.pageSize) =
              (last / BackingStore.pageSize + 1) * BackingStore.pageSize := by omega
          rw [hnext]
          apply ih
          · have : last < (last / BackingStore.pageSize + 1) * BackingStore.pageSize := by
              unfold BackingStore.pageSize; omega
            omega
          · omega
          · have hlast : ((last / BackingStore.pageSize + 1) * BackingStore.pageSize) / BackingStore.pageSize =
                last / BackingStore.pageSize + 1 := by
              unfold BackingStore.pageSize; omega
            rw [hlast]
            have : last / BackingStore.pageSize < (a + len - 1) / BackingStore.pageSize := by
              unfold BackingStore.pageSize at hEnd ⊢; omega
            omega
    have hSpan : BackingStore.pagesSpanned a len =
        (a + len - 1) / BackingStore.pageSize - a / BackingStore.pageSize + 1 := by
      unfold BackingStore.pagesSpanned; simp
    rw [hSpan, hGo _ a (Nat.le_refl a) (by omega) rfl]; omega

open Lean in
local macro "checkGrowth%" : term =>
  pure (mkIdent (mkPrivateNameCore `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))

/-- A growth check over readable bytes returns without a change. -/
theorem check_none {c : Context} {task : Task} {sp : AddressSpace} {a n : Nat}
    (vm : c.kernel.space? task.space = some sp) (alloc : Alloc sp c.kernel.backing)
    (r : Readable sp c.kernel.backing a n) :
    ((checkGrowth%) task .read a n).run c = .ok ((), c) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  simp only [StateT.run_bind, StateT.run_get, pure_bind, vm, accessible_of_readable alloc r,
    beq_self_eq_true, ↓reduceIte]
  rfl

/-- An access check over readable bytes returns without a change. -/
theorem access_none {c : Context} {task : Task} {sp : AddressSpace} {a n : Nat}
    (vm : c.kernel.space? task.space = some sp) (alloc : Alloc sp c.kernel.backing)
    (r : Readable sp c.kernel.backing a n) :
    (checkUserAccessFor task .read a n).run c = .ok ((), c) := by
  have past : c.kernel.pastEndStop? task.space .read a n = none := by
    simp [KernelData.pastEndStop?, vm, accessible_of_readable alloc r, guard, failure]
  unfold checkUserAccessFor
  simp only [StateT.run_bind, StateT.run_get, pure_bind, past, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte]
  exact check_none vm alloc r

theorem readPrefix_bytes {sp : AddressSpace} {b : BackingStore} {acc : AddressSpace.Access} :
    ∀ (xs : List UInt8) (a len : Nat), xs.length ≤ len →
      (∀ i (h : i < xs.length), AddressSpace.isUserAddress (a + i) = true ∧
        sp.readByte? b acc (a + i) = some xs[i]) →
      ∃ rest, (sp.readPrefix b acc a len).bytes = xs ++ rest
  | [], _, _, _, _ => ⟨_, rfl⟩
  | x :: xs, a, len + 1, le, bytes => by
    obtain ⟨user, rd⟩ := bytes 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at user rd
    obtain ⟨rest, eq⟩ := readPrefix_bytes xs (a + 1) len (by simpa using le)
      (fun i h => by
        have := bytes (i + 1) (by simpa using h)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    refine ⟨rest, ?_⟩
    simp [AddressSpace.readPrefix, user, rd, eq]
  | _ :: _, _, 0, le, _ => by simp at le

theorem readPrefix_exact {sp : AddressSpace} {b : BackingStore} {acc : AddressSpace.Access} :
    ∀ (xs : List UInt8) (a : Nat),
      (∀ i (h : i < xs.length), AddressSpace.isUserAddress (a + i) = true ∧
        sp.readByte? b acc (a + i) = some xs[i]) →
      (sp.readPrefix b acc a xs.length).bytes = xs
  | [], _, _ => by simp [AddressSpace.readPrefix]
  | x :: xs, a, bytes => by
    obtain ⟨user, rd⟩ := bytes 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at user rd
    have eq := readPrefix_exact xs (a + 1)
      (fun i h => by
        have := bytes (i + 1) (by simpa using h)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    simp [AddressSpace.readPrefix, user, rd, eq]

theorem idxOf_zero_none : ∀ (xs : List UInt8), (∀ x ∈ xs, x ≠ 0) → xs.idxOf? 0 = none
  | [], _ => rfl
  | x :: xs, nz => by
    have ne := nz x (by simp)
    have rest := idxOf_zero_none xs (fun y mem => nz y (by simp [mem]))
    simp [List.idxOf?, List.findIdx?_cons, ne] at rest ⊢
    exact rest

theorem idxOf_zero_some : ∀ (xs rest : List UInt8), (∀ x ∈ xs, x ≠ 0) →
    (xs ++ 0 :: rest).idxOf? 0 = some xs.length
  | [], _, _ => by simp [List.idxOf?, List.findIdx?_cons]
  | x :: xs, rest, nz => by
    have ne := nz x (by simp)
    have tail := idxOf_zero_some xs rest (fun y mem => nz y (by simp [mem]))
    simp [List.idxOf?, List.findIdx?_cons, ne] at tail ⊢
    simp [tail]

/-- The string check of a NUL-terminated literal `w` whose eight-byte words are readable returns
without a change, whatever the length bound. -/
theorem string_none {c : Context} {task : Task} {sp : AddressSpace} {a len : Nat} {w : List UInt8}
    (cur : c.kernel.currentTask? = some task) (vm : c.kernel.space? task.space = some sp)
    (alloc : Alloc sp c.kernel.backing) (nz : ∀ x ∈ w, x ≠ 0)
    (bytes : ∀ i (h : i < (w ++ [0]).length), AddressSpace.isUserAddress (a + i) = true ∧
      sp.readByte? c.kernel.backing .read (a + i) = some (w ++ [0])[i])
    (pad : Readable sp c.kernel.backing a (8 * (w.length / 8 + 1))) :
    (checkUserString a len).run c = .ok ((), c) := by
  unfold checkUserString
  simp only [StateT.run_bind, StateT.run_get, pure_bind, cur, vm]
  by_cases long : w.length + 1 ≤ len
  · obtain ⟨rest, eq⟩ := readPrefix_bytes (sp := sp) (b := c.kernel.backing) (acc := .read)
      (w ++ [0]) a len (by simpa using long) bytes
    rw [eq, List.append_assoc, List.singleton_append, idxOf_zero_some w rest nz]
    dsimp only
    split
    · exact check_none vm alloc pad
    · rfl
  · have short : len ≤ w.length := by omega
    have exact := readPrefix_exact (sp := sp) (b := c.kernel.backing) (acc := .read) (w.take len) a
      (fun i h => by
        have hi : i < w.length := by simp at h; omega
        have := bytes i (by simp; omega)
        simpa [List.getElem_append_left hi, List.getElem_take] using this)
    rw [List.length_take, Nat.min_eq_left short] at exact
    rw [exact, idxOf_zero_none _ (fun x mem => nz x (List.mem_of_mem_take mem))]
    dsimp only
    rw [List.length_take, Nat.min_eq_left short, Nat.min_eq_left (Nat.le_succ _)]
    exact access_none vm alloc (pad.mono (by omega))

/-! ## Reads of the child's space -/

theorem readByte_of {sp : AddressSpace} {b : BackingStore} {a : Nat} {v : UInt8}
    (rd : sp.readByte? b .read a = some v) : sp.readByte b a = v := by
  unfold AddressSpace.readByte? at rd
  unfold AddressSpace.readByte
  cases r : sp.resolve a with
  | none => simp [r] at rd
  | some x =>
    obtain ⟨m, page, off⟩ := x
    simp [r] at rd ⊢
    exact rd.2

theorem readBytes_eq {sp : AddressSpace} {b : BackingStore} {a : Nat} {xs : List UInt8}
    (alloc : Alloc sp b) (bytes : ∀ i (h : i < xs.length), sp.readByte? b .read (a + i) = some xs[i]) :
    sp.readBytes b a xs.length = some xs := by
  have r : Readable sp b a xs.length := fun i h => ⟨_, bytes i h⟩
  simp only [AddressSpace.readBytes, accessible_of_readable alloc r, beq_self_eq_true]
  show some (List.map (fun offset => sp.readByte b (a + offset)) (List.range xs.length)) = some xs
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact readByte_of (bytes i h2)

theorem bytes_of_task {s : KernelState} {tid : Tid} {t : Task} {sp : AddressSpace} {a : Nat}
    {xs : List UInt8} (found : s.external.task? tid = some t) (vm : s.external.space? t.space = some sp)
    (bytes : taskBytes s tid a xs) :
    ∀ i (h : i < xs.length), AddressSpace.isUserAddress (a + i) = true ∧
      sp.readByte? s.external.backing .read (a + i) = some xs[i] := by
  intro i h
  have b := bytes i h
  simp only [taskByte, found, vm, Option.bind_eq_bind, Option.bind_some] at b
  split at b
  · exact ⟨‹_›, b⟩
  · cases b

/-- The argv pointer in slot `j`: an argument literal below slot 12, then the terminating zero. -/
def ptr (j : Nat) : Nat := if h : j < 12 then argAddress ⟨j, h⟩ else 0

/-- The pointers the argv loop has saved after `j` slots, in reverse order. -/
def ptrsRev : Nat → List Nat
  | 0 => []
  | j + 1 => ptr j :: ptrsRev j

theorem ptr_values : ∀ j : Fin 13,
    littleEndian (leBytes 8 (ptr j.val)) = ptr j.val ∧ ptr j.val < 2 ^ 64 - Errno.MAX_ERRNO ∧
      AddressSpace.isUserRange (argvBase + 8 * j.val) 8 = true ∧ (ptr j.val = 0 ↔ j.val = 12) := by
  decide +kernel

theorem ptrsRev_mem : ∀ j p, p ∈ ptrsRev j → j ≤ 12 → ∃ i : Fin 12, p = argAddress i
  | 0, _, mem, _ => by cases mem
  | j + 1, p, mem, le => by
    rcases List.mem_cons.mp mem with eq | rest
    · exact ⟨⟨j, by omega⟩, by simp only [eq, ptr, show j < 12 by omega, ↓reduceDIte]⟩
    · exact ptrsRev_mem j p rest (by omega)

/-- The facts the copies of the child's `execve` need about the kernel they run on. -/
structure Facts (k : KernelData) (t : Task) (sp : AddressSpace) : Prop where
  cur : k.currentTask? = some t
  vm : k.space? t.space = some sp
  alloc : Alloc sp k.backing
  literals : Readable sp k.backing 0x4070d8 0x60
  path : ∀ i (h : i < (pathBytes ++ [0]).length), AddressSpace.isUserAddress (pathAddress + i) = true ∧
    sp.readByte? k.backing .read (pathAddress + i) = some (pathBytes ++ [0])[i]
  args : ∀ a : Fin 12, ∀ i (h : i < (argText a ++ [0]).length),
    AddressSpace.isUserAddress (argAddress a + i) = true ∧
      sp.readByte? k.backing .read (argAddress a + i) = some (argText a ++ [0])[i]
  «slots» : ∀ j < 13, ∀ i (h : i < (leBytes 8 (ptr j)).length),
    sp.readByte? k.backing .read (argvBase + 8 * j + i) = some (leBytes 8 (ptr j))[i]
  env : ∀ i (h : i < (leBytes 8 0).length),
    sp.readByte? k.backing .read (0x4070d8 + i) = some (leBytes 8 0)[i]

theorem Facts.within {k t sp} (f : Facts k t sp) {a n : Nat} (lo : 0x4070d8 ≤ a)
    (hi : a + n ≤ 0x407138) : Readable sp k.backing a n := by
  intro i lt
  have := f.literals (a + i - 0x4070d8) (by omega)
  rwa [show 0x4070d8 + (a + i - 0x4070d8) = a + i by omega] at this

/-- The facts survive clearing the caller's RLIMIT_NPROC flag: the row keeps its space, and the
backing store is untouched. -/
theorem Facts.cleared {k : KernelData} {tid : Tid} {t : Task} {sp : AddressSpace} (f : Facts k t sp)
    (current : k.current = some tid) :
    Facts (k.setTask tid (LinuxLemmas.Execve.limitCleared t)) (LinuxLemmas.Execve.limitCleared t) sp := by
  refine ⟨?_, f.vm, f.alloc, f.literals, f.path, f.args, f.slots, f.env⟩
  show (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).current.bind
    (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).task? = _
  rw [show (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).current = some tid from current,
    Option.bind_some, task?_setTask, if_pos rfl]

/-! ## Runs that leave the context unchanged -/

theorem space_run {c : Context} {t : Task} {sp : AddressSpace}
    (cur : c.kernel.currentTask? = some t) (vm : c.kernel.space? t.space = some sp) :
    getAddressSpace.run c = .ok (sp, c) := by
  unfold getAddressSpace
  simp only [StateT.run_bind, StateT.run_get, pure_bind, KernelData.currentSpace?, cur,
    Option.bind_some, vm]
  rfl

theorem access_run {c : Context} {t : Task} {sp : AddressSpace} {a n : Nat}
    (cur : c.kernel.currentTask? = some t) (vm : c.kernel.space? t.space = some sp)
    (alloc : Alloc sp c.kernel.backing) (r : Readable sp c.kernel.backing a n) :
    (checkUserAccess .read a n).run c = .ok ((), c) := by
  unfold checkUserAccess
  simp only [StateT.run_bind, StateT.run_get, pure_bind, cur]
  exact access_none vm alloc r

theorem lift_exact {α : Type} {op : SysM α} {c : Context} {v : α} (run : op.run c = .ok (v, c)) :
    (liftM op : ExceptT Errno SysM α).run.run c = .ok (.ok v, c) := by
  show (Except.ok <$> op).run c = _
  rw [StateT.run_map, run]
  rfl

theorem bind_exact {α β : Type} {x : ExceptT Errno SysM α} {f : α → ExceptT Errno SysM β}
    {c : Context} {v : α} (run : x.run.run c = .ok (.ok v, c)) :
    (x >>= f).run.run c = (f v).run.run c := by
  rw [ExceptT.run_bind, StateT.run_bind, run]
  rfl

open Lean in
local macro "pointersLoop%" : term =>
  pure (mkIdent (mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers.loop))
open Lean in
local macro "pointers%" : term =>
  pure (mkIdent (mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers))

/-- One slot of the pointer loop over readable bytes holding `v`. -/
theorem loop_step {c : Context} {t : Task} {sp : AddressSpace} {a v fuel : Nat} {rev : List Nat}
    (cur : c.kernel.currentTask? = some t) (vm : c.kernel.space? t.space = some sp)
    (alloc : Alloc sp c.kernel.backing)
    (bytes : ∀ i (h : i < (leBytes 8 v).length),
      sp.readByte? c.kernel.backing .read (a + i) = some (leBytes 8 v)[i])
    (value : littleEndian (leBytes 8 v) = v) (small : v < 2 ^ 64 - Errno.MAX_ERRNO)
    (user : AddressSpace.isUserRange a 8 = true) {R : Except Stop (Except Errno (List Nat) × Context)}
    (next : ((pointersLoop%) fuel (a + 8) (v :: rev)).run.run c = R) :
    ((pointersLoop%) (fuel + 1) a rev).run.run c = if v = 0 then .ok (.ok rev, c) else R := by
  have len : (leBytes 8 v).length = 8 := by simp [leBytes]
  have read := readBytes_eq (a := a) alloc bytes
  rw [len] at read
  have r : Readable sp c.kernel.backing a 8 := fun i h => ⟨_, bytes i (by omega)⟩
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers.loop))))
  rw [bind_exact (lift_exact (access_run cur vm alloc r)), bind_exact (lift_exact (space_run cur vm)),
    bind_exact (lift_exact (v := c) rfl)]
  simp only [user, read, value, ↓reduceIte]
  by_cases zero : v = 0
  · subst zero
    simp
    rfl
  · have notBig : ¬ (2 ^ 64 - Errno.MAX_ERRNO ≤ v) := by omega
    simp [zero, notBig]
    exact next

theorem pointers_argv {c : Context} {t : Task} {sp : AddressSpace} (f : Facts c.kernel t sp) :
    ((pointers%) argvBase).run.run c = .ok (.ok (ptrsRev 12), c) := by
  have walk : ∀ m j fuel, j + m = 12 → m < fuel →
      ((pointersLoop%) fuel (argvBase + 8 * j) (ptrsRev j)).run.run c = .ok (.ok (ptrsRev 12), c) := by
    intro m
    induction m with
    | zero =>
      intro j fuel sum lt
      obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by omega⟩
      obtain rfl : j = 12 := by omega
      obtain ⟨value, small, user, zero⟩ := ptr_values ⟨12, by omega⟩
      dsimp only at value small user zero
      rw [loop_step f.cur f.vm f.alloc (f.slots 12 (by omega)) value small user rfl]
      simp [zero.mpr rfl]
    | succ m ih =>
      intro j fuel sum lt
      obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨value, small, user, zero⟩ := ptr_values ⟨j, by omega⟩
      dsimp only at value small user zero
      have next := ih (j + 1) g (by omega) (by omega)
      rw [show argvBase + 8 * (j + 1) = argvBase + 8 * j + 8 by omega] at next
      have nz : ptr j ≠ 0 := fun eq => by have := zero.mp eq; omega
      rw [loop_step f.cur f.vm f.alloc (f.slots j (by omega)) value small user next]
      simp [nz]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers))))
  have nz : (argvBase == 0) = false := by decide
  have fuel : 12 < Loader.maxArgStrings + 1 := by decide
  simp only [nz, Bool.false_eq_true, ↓reduceIte]
  exact walk 12 0 _ rfl fuel

theorem pointers_env {c : Context} {t : Task} {sp : AddressSpace} (f : Facts c.kernel t sp) :
    ((pointers%) 0x4070d8).run.run c = .ok (.ok [], c) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers))))
  have nz : ((0x4070d8 : Nat) == 0) = false := by decide
  simp only [nz, Bool.false_eq_true, ↓reduceIte]
  have value : littleEndian (leBytes 8 0) = 0 := by decide
  have user : AddressSpace.isUserRange 0x4070d8 8 = true := by decide
  rw [loop_step f.cur f.vm f.alloc f.env value (by decide) user rfl]
  simp

/-! ## Steps that never grow a stack from any state -/

theorem quiet_throw {α : Type} (err : Stop) (never : ∀ i a n r, err ≠ .input (.grewStack i a n r)) :
    Files.NoGrowth (throw err : SysM α) :=
  fun _ _ _ _ _ bad => never _ _ _ _ (Except.error.inj bad)

theorem quiet_get : Files.NoGrowth (get : SysM Context) := by
  intro _ _ _ _ _ bad; cases bad

theorem quiet_set (c : Context) : Files.NoGrowth (set c : SysM Unit) := by
  intro _ _ _ _ _ bad; cases bad

theorem quiet_modify (f : Context → Context) : Files.NoGrowth (modify f : SysM Unit) := by
  intro _ _ _ _ _ bad; cases bad

theorem quiet_liftRequire {α : Type} (x : Except MissingFact α) : Files.NoGrowth (liftRequire x) := by
  cases x with
  | ok v => exact Files.NoGrowth.pure v
  | error fact =>
    refine quiet_throw _ (fun _ _ _ _ => ?_)
    unfold MissingFact.stop
    split <;> nofun

local macro "quiet_step" : tactic => `(tactic| (try dsimp only) <;> first
  | exact Files.NoGrowth.answer
  | exact Files.NoGrowth.get
  | apply Files.NoGrowth.pure
  | exact quiet_throw _ (fun _ _ _ _ h => by cases h)
  | exact quiet_set _
  | exact quiet_modify _
  | exact quiet_liftRequire _
  | apply Files.NoGrowth.branch
  | refine Files.NoGrowth.dependent (fun _ => ?_) (fun _ => ?_)
  | refine Files.NoGrowth.bind ?_ (fun _ => ?_)
  | (split))

theorem quiet_space : Files.NoGrowth getAddressSpace := by
  unfold getAddressSpace; repeat' quiet_step
theorem quiet_task : Files.NoGrowth getCurrentTask := by
  unfold getCurrentTask; repeat' quiet_step
theorem quiet_current : Files.NoGrowth getCurrent := by
  unfold getCurrent; repeat' quiet_step
theorem quiet_modifyCurrentTask (g : Task → Task) : Files.NoGrowth (modifyCurrentTask g) := by
  unfold modifyCurrentTask modifyKernel setKernel
  repeat' first | exact quiet_current | exact quiet_task | quiet_step
theorem quiet_getProcess : Files.NoGrowth getProcess := by
  unfold getProcess; repeat' quiet_step
/-- `execve`'s allocation-failure read (`readIfNext (.error e)`) never grows a stack. -/
theorem quiet_allocationFailed (error : Errno) : Files.NoGrowth (readIfNext (.error error)) :=
  LinuxLemmas.Execve.Growth.Quiet.readIfNext _

/-! ## Walks that never grow a stack -/

/-- From any state whose kernel `S` allows, `op` never stops for a stack growth. -/
def NoGrow (S : KernelData → Prop) {α : Type} (op : SysM α) : Prop :=
  ∀ (c : Context) (sid start count rem : Nat), S c.kernel →
    op.run c ≠ .error (.input (.grewStack sid start count rem))

namespace NoGrow
variable {S : KernelData → Prop}

theorem of_files {α : Type} {op : SysM α} (quiet : Files.NoGrowth op) : NoGrow S op :=
  fun c sid start count rem _ => quiet c sid start count rem

theorem ret {α : Type} (v : α) : NoGrow S (pure v) := by
  intro c _ _ _ _ _ bad; cases bad

theorem stop {α : Type} (err : Stop) (never : ∀ i a n r, err ≠ .input (.grewStack i a n r)) :
    NoGrow S (throw err : SysM α) :=
  fun _ _ _ _ _ _ bad => never _ _ _ _ (Except.error.inj bad)

theorem reads_bind {α β : Type} {a : SysM α} {f : α → SysM β} (reads : Reads a)
    (first : NoGrow S a) (rest : ∀ v, NoGrow S (f v)) : NoGrow S (a >>= f) := by
  intro c sid start count rem held bad
  rcases KWalk.run_bind_error bad with e | ⟨x, mid, ran, e⟩
  · exact first _ _ _ _ _ held e
  · exact rest x _ _ _ _ _ (by rw [reads ran]; exact held) e

end NoGrow

/-- A copy that never stops for a stack growth from a kernel `S` allows. -/
def CNoGrow (S : KernelData → Prop) {α : Type} (x : ExceptT Errno SysM α) : Prop := NoGrow S x.run

namespace CNoGrow
variable {S : KernelData → Prop}

theorem bind {α β : Type} {x : ExceptT Errno SysM α} {f : α → ExceptT Errno SysM β}
    (reads : CopyReads x) (first : CNoGrow S x) (rest : ∀ a, CNoGrow S (f a)) :
    CNoGrow S (x >>= f) := by
  unfold CNoGrow at *
  rw [ExceptT.run_bind]
  refine NoGrow.reads_bind reads first (fun r => ?_)
  cases r with
  | ok a => exact rest a
  | error e => exact NoGrow.ret _

theorem exact_bind {α β : Type} {x : ExceptT Errno SysM α} {f : α → ExceptT Errno SysM β} {v : α}
    (run : ∀ c, S c.kernel → x.run.run c = .ok (.ok v, c)) (rest : CNoGrow S (f v)) :
    CNoGrow S (x >>= f) := by
  intro c sid start count rem held bad
  rw [bind_exact (run c held)] at bad
  exact rest _ _ _ _ _ held bad

theorem ret {α : Type} (a : α) : CNoGrow S (pure a : ExceptT Errno SysM α) := NoGrow.ret _

theorem fail_bind {α β : Type} (e : Errno) (f : α → ExceptT Errno SysM β) :
    CNoGrow S ((throw e : ExceptT Errno SysM α) >>= f) := by
  intro c sid start count rem _ bad
  rw [ExceptT.run_bind] at bad
  cases bad

theorem fail {α : Type} (e : Errno) : CNoGrow S (throw e : ExceptT Errno SysM α) := NoGrow.ret _

theorem lift {α : Type} {op : SysM α} (calm : NoGrow S op) :
    CNoGrow S (liftM op : ExceptT Errno SysM α) := by
  intro c sid start count rem held bad
  change (Except.ok <$> op).run c = _ at bad
  rw [StateT.run_map] at bad
  cases inner : op.run c with
  | error e => rw [inner] at bad; cases bad; exact calm _ _ _ _ _ held inner
  | ok pair => rw [inner] at bad; cases bad

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : ExceptT Errno SysM α)
    (left : CNoGrow S yes) (right : CNoGrow S no) : CNoGrow S (if c then yes else no) := by
  split <;> assumption

theorem loop {α β : Type} (items : List α) (init : β)
    (f : α → β → ExceptT Errno SysM (ForInStep β)) (reads : ∀ x b, CopyReads (f x b))
    (each : ∀ x ∈ items, ∀ b, CNoGrow S (f x b)) : CNoGrow S (forIn items init f) := by
  induction items generalizing init with
  | nil => simp only [List.forIn_nil]; exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (reads x init) (each x (by simp) init) (fun step => ?_)
    cases step with
    | done b => exact ret b
    | yield b => exact ih b (fun y mem => each y (by simp [mem]))

end CNoGrow

namespace CQuiet

end CQuiet

/-! ## The copies of the child's `execve` -/

open Lean in
local macro "strings%" : term =>
  pure (mkIdent (mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.strings))
open Lean in
local macro "input%" : term =>
  pure (mkIdent (mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.input))

theorem string_calm_arg {S : KernelData → Prop} {t : Task} {sp : AddressSpace}
    (facts : ∀ {k}, S k → Facts k t sp) (i : Fin 12) (len : Nat) :
    NoGrow S (checkUserString (argAddress i) len) := by
  intro c sid start count rem held bad
  have f := facts held
  have nz : ∀ i : Fin 12, ∀ x ∈ argText i, x ≠ 0 := by decide +kernel
  have pos : ∀ i : Fin 12, 0x4070d8 ≤ argAddress i ∧
      argAddress i + 8 * ((argText i).length / 8 + 1) ≤ 0x407138 := by decide +kernel
  rw [string_none f.cur f.vm f.alloc (nz i) (f.args i) (f.within (pos i).1 (pos i).2)] at bad
  cases bad

theorem string_calm_path {S : KernelData → Prop} {t : Task} {sp : AddressSpace}
    (facts : ∀ {k}, S k → Facts k t sp) (len : Nat) :
    NoGrow S (checkUserString pathAddress len) := by
  intro c sid start count rem held bad
  have f := facts held
  have nz : ∀ x ∈ pathBytes, x ≠ 0 := by decide
  rw [string_none f.cur f.vm f.alloc nz f.path (f.within (by decide) (by decide))] at bad
  cases bad

open Lean in
local macro "growthGap%" : term =>
  pure (mkIdent (mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.growthGap))

/-- The argument copy's growth gap stops with a gap, never a stack growth. -/
theorem calm_growthGap {S : KernelData → Prop} : CNoGrow S (growthGap%) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.growthGap))))
  exact CNoGrow.lift (NoGrow.stop _ (fun _ _ _ _ h => by cases h))

theorem copy_growthGap : CopyReads (growthGap%) :=
  fun {_ _ _} ran => LinuxLemmas.Execve.except_growthGap ran

theorem strings_calm {S : KernelData → Prop} (ptrs : List Nat) (budget used : Nat)
    (mayFail : Nat → Bool) (each : ∀ p ∈ ptrs, ∀ len, NoGrow S (checkUserString p len)) :
    CNoGrow S ((strings%) ptrs budget used mayFail) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.strings))))
  repeat' first
    | exact CNoGrow.ret _
    | exact CNoGrow.fail _
    | (refine CNoGrow.loop _ _ _ (fun _ _ => ?_) (fun address mem _ => ?_))
    | (refine CopyReads.loop _ _ _ (fun _ _ => ?_))
    | with_reducible exact copy_growthGap
    | with_reducible exact calm_growthGap
    | with_reducible exact CNoGrow.lift (NoGrow.of_files quiet_space)
    | with_reducible exact CNoGrow.lift (NoGrow.of_files quiet_get)
    | with_reducible exact CNoGrow.lift (each _ mem _)
    | execve_let
    | (with_reducible refine CNoGrow.bind ?_ ?_ (fun _ => ?_))
    | (with_reducible apply CNoGrow.branch)
    | copy_step

theorem input_calm {S : KernelData → Prop} {t : Task} {sp : AddressSpace}
    (facts : ∀ {k}, S k → Facts k t sp) (path : List UInt8) (limit : Nat) (mayFail : Nat → Bool) :
    CNoGrow S ((input%) path argvBase 0x4070d8 limit mayFail) := by
  have args : ∀ budget used, CNoGrow S ((strings%) (ptrsRev 12) budget used mayFail) :=
    fun budget used => strings_calm _ _ _ _ (fun p mem len => by
      obtain ⟨i, rfl⟩ := ptrsRev_mem 12 p mem (Nat.le_refl _)
      exact string_calm_arg facts i len)
  have env : ∀ budget used, CNoGrow S ((strings%) [] budget used mayFail) :=
    fun budget used => strings_calm _ _ _ _ (fun p mem => by cases mem)
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.input))))
  refine CNoGrow.exact_bind (fun c held => pointers_argv (facts held)) ?_
  refine CNoGrow.exact_bind (fun c held => pointers_env (facts held)) ?_
  repeat' first
    | execve_let
    | with_reducible apply CNoGrow.branch
    | with_reducible exact CNoGrow.ret _
    | with_reducible exact CNoGrow.fail _
    | with_reducible exact CNoGrow.fail_bind _ _
    | with_reducible exact calm_growthGap
    | with_reducible exact copy_growthGap
    | with_reducible exact args _ _
    | with_reducible exact env _ _
    | with_reducible exact copy_strings ..
    | with_reducible refine CNoGrow.bind copy_growthGap calm_growthGap (fun _ => ?_)
    | with_reducible refine CNoGrow.bind (copy_strings ..) (args _ _) (fun _ => ?_)
    | with_reducible refine CNoGrow.bind (copy_strings ..) (env _ _) (fun _ => ?_)
    -- the `readIfNext (.error .E2BIG)` step (one line: a continuation would end the `first`)
    | with_reducible refine CNoGrow.bind (CopyReads.lift (reads_allocationFailed _)) (CNoGrow.lift (NoGrow.of_files (quiet_allocationFailed _))) (fun _ => ?_)
    | (with_reducible refine CNoGrow.bind ?_ ?_ (fun _ => ?_))
    | copy_step
    | (try dsimp (config := { zeta := false }) only) <;> split

/-- `execve` by the setup child, from the kernel `k0` the handler starts in, never stops for a
stack growth: before the commit every copy is over readable bytes (from `k0`, or from the row with
the RLIMIT_NPROC flag cleared), and the commit itself is `leaf`. -/
theorem execute_calm {k0 : KernelData} {tid : Tid} {task : Task} {raw : RawArguments}
    {sp : AddressSpace} (facts : Facts k0 task sp) (path : raw.arg1.toNat = pathAddress)
    (argv : raw.arg2.toNat = argvBase) (envp : raw.arg3.toNat = 0x4070d8)
    (current : k0.current = some tid) (found : k0.task? tid = some task)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid)
    (leaf : ∀ work, NoGrow
      (fun x => x = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (Execve.complete work)) :
    NoGrow (fun g => g = k0) (Execve.execute raw) := by
  have facts0 : ∀ {k}, (fun g => g = k0) k → Facts k task sp := by
    intro k held
    have eq : k = k0 := held
    subst eq
    exact facts
  have factsL : ∀ {k}, (fun g => g = k0.setTask tid (LinuxLemmas.Execve.limitCleared task)) k →
      Facts k (LinuxLemmas.Execve.limitCleared task) sp := by
    intro k held
    have eq : k = k0.setTask tid (LinuxLemmas.Execve.limitCleared task) := held
    subst eq
    exact facts.cleared current
  have peersEmpty : ((k0.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty =
      true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro ⟨a, b⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have was : k0.task? a = some b := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have same : b.process = task.process := by simpa using grouped
    simp [alone a b was same]
  intro c sid start count rem held bad
  exact LinuxLemmas.Execve.Growth.execute_errors (G := fun _ _ _ _ => False) current found peersEmpty
    (fun n => by
      intro c' s1 s2 s3 s4 kernel ran
      rw [path] at ran
      exact string_calm_path facts0 n c' s1 s2 s3 s4 kernel ran)
    (fun p l m => by
      intro c' s1 s2 s3 s4 kernel ran
      rw [argv, envp] at ran
      rcases kernel with kernel | kernel
      · exact input_calm facts0 p l m c' s1 s2 s3 s4 kernel ran
      · exact input_calm factsL p l m c' s1 s2 s3 s4 kernel ran)
    (fun work => by
      intro c' s1 s2 s3 s4 kernel ran
      exact leaf work c' s1 s2 s3 s4 kernel ran)
    held bad

/-! ## The claim -/

/-- Proved as `CompleteNoGrowthProof.completeNoGrowth` (`CompleteNoGrowth.lean`): the commit of the setup child's `execve`
never stops for a stack growth. From the source kernel with the caller's rseq refresh requested,
`Execve.complete` writes no user memory: the cleanup has no robust list (`KernelStop.exitWork`)
and does not clear the child-TID word (the child's space is not PID 1's, so `Exit.mmShared` is
false); a loader failure only queues the group's exit (PID 1 lives, so `Exit.fatal` runs no
stages); and the release of the old resources raises no growth (no KVM objects, only vsock
sockets). -/
def CompleteNoGrowth : Prop :=
  ∀ {h : List Edge} {s : KernelState} {tid : Tid} (call : KernelData.PendingSyscall s.external tid),
    SourceFacts h s → tid ≠ pid1 → s.external.pendingSyscall? tid = some call →
    Engine.syscallNumber call.entry.context = 59 →
    ∀ (work : PendingExec) (c : Context) (space start count remaining : Nat),
      c.kernel = s.external.setTask tid
        (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)) →
      (Execve.complete work).run c ≠ .error (.input (.grewStack space start count remaining))

/-- The child's path state gives the copies' facts on the source kernel. -/
theorem facts_of {s : KernelState} {tid : Tid} (call : KernelData.PendingSyscall s.external tid)
    (mi : MachineInv s) (other : tid ≠ pid1) (old : PathState s tid)
    (nr : Engine.syscallNumber call.entry.context = 59) :
    (∃ sp, Facts s.external call.task sp) ∧
      (Engine.syscallArguments call.entry.context).arg2.toNat = argvBase ∧
      (Engine.syscallArguments call.entry.context).arg3.toNat = 0x4070d8 := by
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  have bytes := old.storage.bytes _ found
  have lit := old.storage.literals _ found
  let r : Extra.Resume := ⟨true, call.entry.returnPoint.rip.toNat, call.entry.context⟩
  have shown : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have pc : r.pc = 0x400257 := pending_return mi other call nr
  have row := old.args r shown
  have inArgv : r.pc ∈ argvUses := by rw [pc]; decide
  have inEnv : r.pc ∈ envUses := by rw [pc]; decide
  have depth : argvDepth r.pc = 13 := by rw [pc]; decide
  have «slots» := row.slots
  rw [depth] at «slots»
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨sp, vm⟩ : ∃ sp, s.external.space? call.task.space = some sp := by
      cases vm : s.external.space? call.task.space with
      | none =>
        have b := bytes.2.2 0 (by simp)
        simp [taskByte, found, vm] at b
      | some sp => exact ⟨sp, rfl⟩
    refine ⟨sp, ⟨?_, vm, (mi.peerPages.2.peers tid call.task other found).2 sp vm, ?_,
      fun i h => bytes_of_task found vm bytes.2.2 i h, fun a i h => bytes_of_task found vm (lit.string a) i h,
      ?_, fun i h => (bytes_of_task found vm lit.environment i h).2⟩⟩
    · simp [KernelData.currentTask?, current, found]
    · intro i lt
      have b := lit ⟨i, lt⟩
      simp only [taskByte, found, vm, Option.bind_eq_bind, Option.bind_some] at b
      split at b
      · exact ⟨_, b⟩
      · cases b
    · intro j lt i h
      exact (bytes_of_task found vm («slots» ⟨j, lt⟩ lt) i h).2
  · have reg := row.argv inArgv
    show (call.entry.context.get .rsi).toNat = argvBase
    change r.ctx.get .rsi = _ at reg
    rw [show r.ctx = call.entry.context from rfl] at reg
    rw [reg]; decide
  · have reg := row.env inEnv
    show (call.entry.context.get .rdx).toNat = 0x4070d8
    rw [show r.ctx = call.entry.context from rfl] at reg
    rw [reg]; decide

/-- `ExecNoGrowth` from the commit's `CompleteNoGrowth`. -/
theorem execNoGrowth_of (complete : CompleteNoGrowth) : ExecReplyPathProof.ExecNoGrowth := by
  intro h s tid call src other old pending nr c space start count remaining at0
  have mi := src.machine
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨_, _, only, init, initFound, _, _, apart⟩ := ExecReplyPathProof.child_start mi call nr
  have alone : ∀ other t', s.external.task? other = some t' →
      t'.process = call.task.process → other = tid := by
    intro other t' got same
    rcases only other t' got with mine | isInit
    · exact mine
    · subst isInit
      obtain rfl : init = t' := Option.some.inj (initFound.symm.trans got)
      exact (apart same).elim
  obtain ⟨⟨sp, facts⟩, argv, envp⟩ := facts_of call mi other old nr
  have path := (old.saved mi other call nr).address call
  exact execute_calm facts path argv envp current found alone
    (fun work c' sid st co re held => complete call src other pending nr work c' sid st co re held)
    c space start count remaining at0

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecNoGrowthProof
