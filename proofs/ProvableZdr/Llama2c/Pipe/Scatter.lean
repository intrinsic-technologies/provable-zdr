import ProvableZdr.Llama2c.Pipe.ScatterMemory
import ProvableZdr.Llama2c.Pipe.Destination
import ProvableZdr.Llama2c.Pipe.Import
import ProvableZdr.Llama2c.Pipe.Read
import LinuxUserProofs.VM.Iovec

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM Spec Spec.Llama2c

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- The one oracle answer for a short copy on a completely writable range. -/
private def shortFault (n requested : Nat) (as : List Answer) : Except ReplyError (List Answer) :=
  if n < requested then match as with
    | [] => .error .missing
    | .error e :: tail => if e = Errno.EFAULT then .ok tail else .error .invalid
    | _ => .error .invalid
  else .ok as

private theorem check_short (k : KernelData) (n requested : Nat) (as : List Answer)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    let ctx : Context := ⟨k,as,[],g,cpu⟩
    (checkShortCopyFault n requested).run ctx = match shortFault n requested as with
      | .error e => .error (.input e)
      | .ok tail => .ok ((),{ctx with answers := tail}) := by
  intro ctx
  by_cases short : n < requested
  · cases as with
    | nil => simp [checkShortCopyFault, shortFault, short, StateT.run_bind, readAnswer, ctx]; rfl
    | cons a as =>
      cases a <;> simp [checkShortCopyFault, shortFault, short, StateT.run_bind, readAnswer, ctx] <;> try rfl
      rename_i err
      by_cases eq : err = Errno.EFAULT
      · subst err; simp; rfl
      · simp [eq]; rfl
  · simp [checkShortCopyFault, shortFault, short, ctx]; rfl

private theorem write_destination_eval {k : KernelData} {sp : AddressSpace} {t : Task}
    (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    {addr : Nat} (bytes : List UInt8) {n : Nat} (within : n ≤ bytes.length)
    (range : AddressSpace.isUserRange addr bytes.length = true)
    (mapped : sp.accessiblePrefix k.backing .write addr bytes.length = bytes.length)
    (plain : NoFilePages sp addr bytes.length) (as : List Answer) :
    ∃ bk, sp.writeBytes k.backing addr (bytes.take n) = some bk ∧ ∀ g cpu,
      (writeUserBytesEnd (BitVec.ofNat 64 addr) bytes n true).run ⟨k,as,[],g,cpu⟩ =
        match shortFault n bytes.length as with
        | .error err => .error (.input err)
        | .ok tail => .ok (if n == bytes.length then .completed else .environmentFault,
            ⟨{k with backing := bk},tail,[],g,cpu⟩) := by
  have bounds : addr ≤ Memory.Range.taskSize ∧ bytes.length ≤ Memory.Range.taskSize - addr := by
    simpa [AddressSpace.isUserRange, Memory.Range.taskSize] using range
  have ptr : (BitVec.ofNat 64 addr).toNat = addr := by
    have limit := bounds.1; change addr ≤ 2^47-4096 at limit
    apply Nat.mod_eq_of_lt; omega
  have sel : k.currentSpace? = some sp := by simp [KernelData.currentSpace?, task, space]
  have len : (bytes.take n).length = n := by simp [within]
  have copiedRange : sp.accessiblePrefix k.backing .write addr (bytes.take n).length = (bytes.take n).length :=
    full_slice mapped (by omega) (by omega)
  have pages : NoFilePages sp addr (bytes.take n).length := plain.sub (by omega) (by omega)
  obtain ⟨bk, store⟩ : ∃ bk, sp.writeBytes k.backing addr (bytes.take n) = some bk := by
    simp only [AddressSpace.writeBytes, copiedRange, beq_self_eq_true, pages.showsFileIn, Bool.not_false,
      Bool.true_and, guard, ↓reduceIte, Option.pure_def]; exact ⟨_,rfl⟩
  have copy := copyToUser_of_noFile (s := k) task space pages (bytes := bytes.take n)
  rw [store] at copy
  have run (g cpu) :=
    checkUserAccess_run (growths := g) (cpu := cpu) k sp .write addr bytes.length as sel mapped
  have getSp (g cpu) : getAddressSpace.run (⟨k,as,[],g,cpu⟩ : Context) =
      .ok (sp,⟨k,as,[],g,cpu⟩) := by simp [getAddressSpace, StateT.run_bind, sel]; rfl
  have effect (g cpu) := check_short k n bytes.length as g cpu
  have ending : (if n == bytes.length then CopyEnd.completed
      else if n < bytes.length then .environmentFault else .memoryFault) =
      if n == bytes.length then .completed else .environmentFault := by
    by_cases eq : n = bytes.length
    · simp [eq]
    · simp [eq, Nat.lt_of_le_of_ne within eq]
  refine ⟨bk,store,?_⟩
  intro g cpu
  cases packet : shortFault n bytes.length as <;>
    simp only [writeUserBytesEnd, ptr, bounds.1, range, Bool.true_and,
      Bool.or_true, decide_true, ite_true, Nat.min_eq_left bounds.2, StateT.run_bind, run,
      ok_bind, pure_bind, StateT.run_get, getSp, Nat.not_lt_of_ge bounds.1, Bool.not_true,
      Bool.and_false, decide_false, Bool.false_or, Bool.false_eq_true, ite_false,
      Nat.not_lt_of_ge within, copy, Option.map_some, mapped, effect, packet, ending] <;> rfl

/-- Copying into a known writable mapping changes only backing bytes. The result
and rejected-answer reasons are the same for both syscall CPU parameters. -/
theorem write_destination_exact {k : KernelData} {sp : AddressSpace} {t : Task}
    (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    {addr : Nat} (bytes : List UInt8) {n : Nat} (within : n ≤ bytes.length)
    (range : AddressSpace.isUserRange addr bytes.length = true)
    (mapped : sp.accessiblePrefix k.backing .write addr bytes.length = bytes.length)
    (plain : NoFilePages sp addr bytes.length) (as : List Answer) :
    (∃ err, (err = .missing ∨ err = .invalid) ∧ ∀ g cpu,
      (writeUserBytesEnd (BitVec.ofNat 64 addr) bytes n true).run ⟨k,as,[],g,cpu⟩ =
        .error (.input err)) ∨
    ∃ bk rest, bk.nextPage = k.backing.nextPage ∧
      sp.writeBytes k.backing addr (bytes.take n) = some bk ∧ ∀ g cpu,
      (writeUserBytesEnd (BitVec.ofNat 64 addr) bytes n true).run ⟨k,as,[],g,cpu⟩ =
        .ok (if n == bytes.length then .completed else .environmentFault,
          ⟨{k with backing := bk},rest,[],g,cpu⟩) := by

  obtain ⟨bk,store,run⟩ := write_destination_eval task space bytes within range mapped plain as
  cases packet : shortFault n bytes.length as with
  | error err =>
    apply Or.inl
    refine ⟨err, ?_, ?_⟩
    · unfold shortFault at packet
      split at packet
      · cases as with
        | nil => cases packet; exact .inl rfl
        | cons a as =>
          cases a <;> simp_all
          split at packet <;> cases packet
          exact .inr rfl
      · cases packet
    · simpa only [packet] using run
  | ok tail => exact .inr ⟨bk,tail,writeBytes_nextPage store,store,by simpa only [packet] using run⟩

theorem write_destination {k : KernelData} {sp : AddressSpace} {t : Task}
    (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    {addr : Nat} (bytes : List UInt8) {n : Nat} (within : n ≤ bytes.length)
    (range : AddressSpace.isUserRange addr bytes.length = true)
    (mapped : sp.accessiblePrefix k.backing .write addr bytes.length = bytes.length)
    (plain : NoFilePages sp addr bytes.length) (as : List Answer) :
    (∃ err, (err = .missing ∨ err = .invalid) ∧ ∀ g cpu,
      (writeUserBytesEnd (BitVec.ofNat 64 addr) bytes n true).run ⟨k,as,[],g,cpu⟩ =
        .error (.input err)) ∨
    ∃ bk rest, bk.nextPage = k.backing.nextPage ∧ ∀ g cpu,
      (writeUserBytesEnd (BitVec.ofNat 64 addr) bytes n true).run ⟨k,as,[],g,cpu⟩ =
        .ok (if n == bytes.length then .completed else .environmentFault,
          ⟨{k with backing := bk},rest,[],g,cpu⟩) := by
  rcases write_destination_exact task space bytes within range mapped plain as with h | ⟨bk,tail,page,_,h⟩
  · exact .inl h
  · exact .inr ⟨bk,tail,page,h⟩

/-- A writable scalar scatter accepts any strictly short prefix followed by EFAULT.
The destination already contains this prefix when the pipe computes its reported count. -/
theorem scatter_scalar_short {k : KernelData} {sp : AddressSpace} {t : Task}
    (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    (b : UserBuffer) (bytes : List UInt8) {copied : Nat} (short : copied < bytes.length)
    (fits : bytes.length ≤ b.length) (range : AddressSpace.isUserRange b.address bytes.length = true)
    (mapped : sp.accessiblePrefix k.backing .write b.address bytes.length = bytes.length)
    (plain : NoFilePages sp b.address bytes.length) :
    ∃ bk, sp.writeBytes k.backing b.address (bytes.take copied) = some bk ∧ ∀ g cpu,
      (countedScatter [b] bytes).run ⟨k,[.value copied,.error Errno.EFAULT],[],g,cpu⟩ =
        .ok (copied,⟨{k with backing := bk},[],[],g,cpu⟩) := by
  obtain ⟨bk,store,h⟩ := write_destination_eval task space bytes (Nat.le_of_lt short) range mapped plain [.error Errno.EFAULT]
  refine ⟨bk,store,?_⟩
  intro g cpu
  have write := h g cpu
  have notEmpty : bytes ≠ [] := fun z => by simp [z] at short
  have nonzero : b.length ≠ 0 := by omega
  simp only [shortFault,short,ite_true,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt short),
    Bool.false_eq_true,ite_false] at write
  have value : readCount.run (⟨k,[.value copied,.error Errno.EFAULT],[],g,cpu⟩ : Context) =
      .ok (copied,⟨k,[.error Errno.EFAULT],[],g,cpu⟩) := rfl
  simp [countedScatter_run,scatterWithCount,notEmpty,value,StateT.run_bind,ok_bind,
    Nat.not_lt_of_ge (Nat.le_of_lt short),List.forIn_cons,Nat.min_eq_right fits,nonzero,
    Nat.min_eq_left (Nat.le_of_lt short),write]
  rfl

private abbrev Cursor := Option CopyEnd × List UInt8 × Nat

private def scatterStep (b : UserBuffer) (v : Cursor) : SysM (ForInStep Cursor) := do
  let remaining := v.2.1
  let left := v.2.2
  if remaining.isEmpty then return .done (none, remaining, left)
  let size := min b.length remaining.length
  if size == 0 then return .yield (none, remaining, left)
  let here := min left size
  let ended ← writeUserBytesEnd (BitVec.ofNat 64 b.address) (remaining.take size) here true
  if ended != .completed then return .done (some ended, remaining, left)
  return .yield (none, remaining.drop size, left-here)

private def scatterEnd (v : Cursor) : SysM CopyEnd := do
  if let some e := v.1 then return e
  if !v.2.1.isEmpty then throw (.input .invalid)
  return .completed

/-- `scatterWithCount` is the loop over `scatterStep` followed by `scatterEnd`. -/
private theorem scatter_eq (bs : List UserBuffer) (bytes : List UInt8) (left : Nat) :
    scatterWithCount bs bytes left = (forIn bs (none,bytes,left) scatterStep >>= scatterEnd) := by
  unfold scatterWithCount
  refine congrArg (fun f => forIn bs (none,bytes,left) scatterStep >>= f) ?_
  funext x
  obtain ⟨a,remain,left⟩ := x
  cases a <;> rfl

/-- `scatterWrites_step` without the bound on the copy count: past the offered bytes the
count clips to their length. -/
private theorem scatterWrites_step' (b : UserBuffer) (bs : List UserBuffer) (xs : List UInt8)
    (left : Nat) :
    let size := min b.length xs.length
    let here := min left size
    scatterWrites (b::bs) (xs.take left) =
      bufferWrites b.address ((xs.take size).take here) ++
        scatterWrites bs ((xs.drop size).take (left-here)) := by
  intro size here
  simp only [scatterWrites,List.take_take,List.drop_take]
  congr 2
  · rw [List.take_eq_take_iff]; dsimp [size,here]; omega
  · by_cases fits : b.length ≤ xs.length
    · rw [show size = b.length from Nat.min_eq_left fits]
      congr 1
      dsimp [here,size]; omega
    · have empty1 : xs.drop b.length = [] := List.drop_eq_nil_of_le (by omega)
      have empty2 : xs.drop size = [] := List.drop_eq_nil_of_le (by dsimp [size]; omega)
      simp [empty1, empty2]

/-- The memory slice for each successive buffer in a scatter, together with the
file-mapping invariant needed after the first copy updates backing bytes. -/
def WritableSlices (sp : AddressSpace) (bk : BackingStore) : List UserBuffer → Nat → Prop
  | [], _ => True
  | b :: bs, left =>
    let size := min b.length left
    (size ≠ 0 → AddressSpace.isUserRange b.address size = true ∧
      sp.accessiblePrefix bk .write b.address size = size ∧ NoFilePages sp b.address size) ∧
      WritableSlices sp bk bs (left-size)

private theorem writable_backing {sp bk bk' bs left}
    (same : BackingStore.nextPage bk' = bk.nextPage) (slices : WritableSlices sp bk bs left) :
    WritableSlices sp bk' bs left := by
  induction bs generalizing left with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨hd,tail⟩ := slices
    refine ⟨fun pos => ?_, ih tail⟩
    obtain ⟨range,full,nofile⟩ := hd pos
    exact ⟨range, (accessiblePrefix_of_nextPage (space := sp) same _ _ _).trans full, nofile⟩

private def ScatterPacket (k : KernelData) (as : List Answer) (body : SysM CopyEnd)
    (sp : AddressSpace) (ws : List (Nat × UInt8)) : Prop :=
  (∃ err, (err = .missing ∨ err = .invalid) ∧ ∀ g cpu,
    body.run ⟨k,as,[],g,cpu⟩ = .error (.input err)) ∨
  ∃ e bk rest, bk.nextPage = k.backing.nextPage ∧ applyWrites sp k.backing ws = bk ∧ ∀ g cpu,
    body.run ⟨k,as,[],g,cpu⟩ = .ok (e,⟨{k with backing := bk},rest,[],g,cpu⟩)

private theorem scatter_loop {sp : AddressSpace} {t : Task} (bs : List UserBuffer)
    (k : KernelData) (bytes : List UInt8) (left : Nat) (as : List Answer)
    (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    (slices : WritableSlices sp k.backing bs bytes.length) :
    ScatterPacket k as ((forIn bs (none,bytes,left) scatterStep) >>= scatterEnd) sp (scatterWrites bs (bytes.take left)) := by
  induction bs generalizing k bytes left as with
  | nil =>
    by_cases empty : bytes.isEmpty = true
    · exact .inr ⟨.completed,k.backing,as,rfl,rfl,fun _ _ => by simp [List.forIn_nil, scatterEnd, empty]; rfl⟩
    · exact .inl ⟨.invalid,.inr rfl,fun _ _ => by simp [List.forIn_nil, scatterEnd, empty]; rfl⟩
  | cons b bs ih =>
    obtain ⟨hd,tail⟩ := slices
    by_cases empty : bytes.isEmpty = true
    · exact .inr ⟨.completed,k.backing,as,rfl,by simp [List.isEmpty_iff.mp empty,scatterWrites_empty,applyWrites],fun _ _ => by simp [List.forIn_cons, scatterStep, scatterEnd, empty]; rfl⟩
    let n := min b.length bytes.length
    have sz : min b.length bytes.length = n := rfl
    by_cases zero : n = 0
    · have rest := ih k bytes left as task space (by simpa only [sz, zero,Nat.sub_zero] using tail)
      have bz : b.length = 0 := by have nz : 0 < bytes.length := List.length_pos_iff.mpr (fun eq => empty (eq ▸ rfl)); dsimp [n] at zero; omega
      have skip : scatterWrites (b::bs) (bytes.take left) = scatterWrites bs (bytes.take left) := by simp [scatterWrites,bz,bufferWrites]
      simpa only [skip,List.forIn_cons, scatterStep, empty, Bool.false_eq_true, ite_false, sz, zero,
        beq_self_eq_true, ite_true, pure_bind] using rest
    obtain ⟨bounds,full,plain⟩ := hd zero
    have length : (bytes.take n).length = n := by simp [n]
    let here := min left n
    have hereEq : min left n = here := rfl
    have dest := write_destination_exact task space (bytes.take n) (n := here) (by dsimp [here]; omega)
      (by rw [length]; exact bounds) (by rw [length]; exact full) (by rw [length]; exact plain) as
    rcases dest with ⟨err, code, stop⟩ | ⟨bk,rest,nextPage,store,write⟩
    · refine .inl ⟨err,code,fun g cpu => ?_⟩
      simp only [List.forIn_cons, scatterStep, empty, Bool.false_eq_true, ite_false, sz, beq_iff_eq,
        zero, StateT.run_bind, hereEq, stop]
      rfl
    · have stores := applyWrites_buffer store
      have spec := scatterWrites_step' b bs bytes left
      by_cases short : here = n
      · have restRun := ih {k with backing := bk} (bytes.drop n) (left-here) rest task space
          (by simpa only [List.length_drop] using writable_backing nextPage tail)
        have step (g cpu) :
            ((forIn (b::bs) (none,bytes,left) scatterStep) >>= scatterEnd).run
              ⟨k,as,[],g,cpu⟩ =
              ((forIn bs (none,bytes.drop n,left-here) scatterStep) >>= scatterEnd).run
                ⟨{k with backing := bk},rest,[],g,cpu⟩ := by
          have ok := write g cpu
          rw [length, short] at ok
          simp only [List.forIn_cons, scatterStep, empty, Bool.false_eq_true, ite_false, sz,
            beq_iff_eq, zero, StateT.run_bind, hereEq, short, ok, beq_self_eq_true, ite_true,
            bne_self_eq_false, ok_bind, StateT.run_pure, pure_bind]
        rcases restRun with ⟨err,code,stop⟩ | ⟨e,out,tail,kept,stored,ret⟩
        · exact .inl ⟨err,code,fun g cpu => (step g cpu).trans (stop g cpu)⟩
        · exact .inr ⟨e,out,tail,kept.trans nextPage,by rw [spec,applyWrites_append,stores]; exact stored,fun g cpu => (step g cpu).trans (ret g cpu)⟩
      · refine .inr ⟨.environmentFault,bk,rest,nextPage,?_,fun g cpu => ?_⟩
        · have done : left-here = 0 := by dsimp [here] at *; omega
          rw [spec,applyWrites_append,stores,show left - min left (min b.length bytes.length) = 0 from done]
          simp [applyWrites]
        · have fault : (CopyEnd.environmentFault != .completed) = true := rfl
          simp only [List.forIn_cons, scatterStep, empty, Bool.false_eq_true, ite_false, sz, beq_iff_eq,
            zero, StateT.run_bind, hereEq, write, length, beq_eq_false_iff_ne.mpr short,
            fault, ite_true, ok_bind, scatterEnd]
          rfl

private def faultTail (count available : Nat) : List Answer :=
  if count < available then [.error Errno.EFAULT] else []

/-- On writable slices any chosen prefix up to the offered size is realizable.
A short copy consumes exactly one fault answer at the first unfinished iovec. -/
private theorem scatter_selected_loop {sp : AddressSpace} {t : Task} (bs : List UserBuffer)
    (k : KernelData) (bytes : List UInt8) (left : Nat) (task : k.currentTask? = some t)
    (space : k.space? t.space = some sp) (mapped : WritableSlices sp k.backing bs bytes.length)
    (cap : left ≤ bytes.length) (fit : bytes.length ≤ (bs.map (·.length)).sum) :
    ∃ e bk, ∀ g cpu, ((forIn bs (none,bytes,left) scatterStep) >>= scatterEnd).run
        ⟨k,faultTail left bytes.length,[],g,cpu⟩ = .ok (e,⟨{k with backing := bk},[],[],g,cpu⟩) := by
  induction bs generalizing k bytes left with
  | nil =>
    have empty : bytes = [] := by cases bytes <;> simp_all
    subst bytes
    exact ⟨.completed,k.backing,fun _ _ => by simp [List.forIn_nil,scatterEnd,faultTail]; rfl⟩
  | cons b bs ih =>
    by_cases empty : bytes = []
    · subst bytes
      exact ⟨.completed,k.backing,fun _ _ => by simp [List.forIn_cons,scatterStep,scatterEnd,faultTail]; rfl⟩
    obtain ⟨head,tail⟩ := mapped
    let n := min b.length bytes.length
    have size : min b.length bytes.length = n := rfl
    have len : (bytes.take n).length = n := by simp [n]
    have has : bytes.isEmpty = false := by simpa using empty
    simp only [List.map_cons,List.sum_cons] at fit
    by_cases z : n = 0
    · have bz : b.length = 0 := by have := List.length_pos_iff.mpr empty; dsimp [n] at z; omega
      have next := ih k bytes left task space (by simpa only [size,z,Nat.sub_zero] using tail) cap (by omega)
      simpa only [List.forIn_cons,scatterStep,has,Bool.false_eq_true,ite_false,size,z,
        beq_self_eq_true,ite_true,pure_bind] using next
    obtain ⟨range,full,plain⟩ := head z
    let here := min left n
    obtain ⟨bk,store,h⟩ := write_destination_eval task space (addr := b.address) (bytes.take n) (n := here)
      (by rw [len]; exact Nat.min_le_right ..) (by rw [len]; exact range) (by rw [len]; exact full) (by rw [len]; exact plain) (faultTail left bytes.length)
    by_cases complete : n ≤ left
    · have picked : here = n := Nat.min_eq_right complete
      have cap' : left-n ≤ (bytes.drop n).length := by simp only [List.length_drop]; omega
      have fit' : (bytes.drop n).length ≤ (bs.map (·.length)).sum := by
        simp only [List.length_drop]; dsimp [n]; omega
      have mapped' := writable_backing (writeBytes_nextPage store) tail
      obtain ⟨e,out,ret⟩ := ih {k with backing := bk} (bytes.drop n) (left-n) task space
        (by simpa only [size,List.length_drop] using mapped') cap' fit'
      have same : faultTail left bytes.length = faultTail (left-n) (bytes.drop n).length := by
        unfold faultTail; simp only [List.length_drop]; split <;> split <;> first | rfl | omega
      refine ⟨e,out,fun g cpu => ?_⟩
      have write := h g cpu
      simp only [len,picked,shortFault,Nat.lt_irrefl,ite_false,beq_self_eq_true,ite_true] at write
      simp only [List.forIn_cons,scatterStep,has,Bool.false_eq_true,ite_false,size,beq_iff_eq,z,
        StateT.run_bind,show min left n = n from picked,write,ok_bind,bne_self_eq_false,StateT.run_pure,
        pure_bind]
      simpa only [← same,StateT.run_bind] using ret g cpu
    · have less : left < n := by omega
      have picked : here = left := Nat.min_eq_left (by omega)
      have offered : left < bytes.length := by dsimp [n] at less; omega
      refine ⟨.environmentFault,bk,fun g cpu => ?_⟩
      have write := h g cpu
      simp only [len,picked,shortFault,less,ite_true,faultTail,offered,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less),
        Bool.false_eq_true,ite_false] at write
      have fault : (CopyEnd.environmentFault != .completed) = true := rfl
      simp only [List.forIn_cons,scatterStep,has,Bool.false_eq_true,ite_false,size,beq_iff_eq,z,
        StateT.run_bind,show min left n = left from picked,faultTail,offered,ite_true,write,ok_bind,fault,
        scatterEnd]; rfl

theorem scatter_selected {k : KernelData} {sp : AddressSpace} {t : Task} (bs : List UserBuffer)
    (bytes : List UInt8) {copied : Nat} (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    (mapped : WritableSlices sp k.backing bs bytes.length) (_nonempty : bytes ≠ [])
    (cap : copied ≤ bytes.length) (fit : bytes.length ≤ (bs.map (·.length)).sum) :
    ∃ bk, ∀ g cpu, (countedScatter bs bytes).run
      ⟨k,.value copied :: (if copied < bytes.length then [.error Errno.EFAULT] else []),[],g,cpu⟩ =
      .ok (copied,⟨{k with backing := bk},[],[],g,cpu⟩) := by
  obtain ⟨e,bk,ret⟩ := scatter_selected_loop bs k bytes copied task space mapped cap fit
  refine ⟨bk,fun g cpu => ?_⟩
  have load : readCount.run (⟨k,.value copied :: faultTail copied bytes.length,[],g,cpu⟩ : Context) =
      .ok (copied,⟨k,faultTail copied bytes.length,[],g,cpu⟩) := rfl
  change (countedScatter bs bytes).run ⟨k,.value copied :: faultTail copied bytes.length,[],g,cpu⟩ = _
  simp only [countedScatter_run,load,ok_bind,scatter_eq,ret g cpu,Nat.not_lt_of_ge cap,ite_false]
  rfl

/-- A successful iovec import contributes one `.ok` per entry. The next
value selects the copy length, including the distinct zero-copy fault case. -/
def readCount? : List Answer → Option Nat
  | .ok :: rest => readCount? rest
  | .value n :: _ => some n
  | _ => none

theorem copyAnswers_count {bs : List UserBuffer} {as : List Answer} {opt tail}
    (packet : copyAnswers bs as = .ok (opt,tail)) :
    match opt with
    | none => readCount? as = readCount? tail
    | some _ => tail = [] → readCount? as = none := by
  induction bs generalizing as opt tail with
  | nil => cases packet; rfl
  | cons b bs ih =>
    cases as with
    | nil => cases packet
    | cons a rest =>
      cases a <;> simp only [copyAnswers,Answer.succeedsOr?] at packet <;> try contradiction
      case error err =>
        by_cases eq : err = Errno.EFAULT
        · subst err
          change Except.ok (some Errno.EFAULT,rest) = _ at packet
          cases packet; exact fun _ => rfl
        · have val : err.val ≠ Errno.EFAULT.val := fun h => eq (Subtype.ext h)
          simp [val] at packet
      case ok =>
        split at packet
        · cases packet
          rintro rfl; rfl
        · cases opt <;> exact ih packet

/-- All accepted scatter packets preserve tasks, descriptors, pipes, and allocation
cursor. The copied count is bounded by the offered queue prefix. -/
theorem scatter_answers_with_packet {k : KernelData} {sp : AddressSpace} {t : Task}
    (bs : List UserBuffer) (bytes : List UInt8) (as : List Answer)
    (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    (slices : WritableSlices sp k.backing bs bytes.length) :
    (∃ err, (err = .missing ∨ err = .invalid) ∧ ∀ g cpu,
      (countedScatter bs bytes).run ⟨k,as,[],g,cpu⟩ = .error (.input err)) ∨
    ∃ copied bk rest, copied ≤ bytes.length ∧ bk.nextPage = k.backing.nextPage ∧
      applyWrites sp k.backing (scatterWrites bs (bytes.take copied)) = bk ∧
      (rest = [] → (readCount? as).getD 0 = copied) ∧ ∀ g cpu,
      (countedScatter bs bytes).run ⟨k,as,[],g,cpu⟩ =
        .ok (copied,⟨{k with backing := bk},rest,[],g,cpu⟩) := by
  cases as with
  | nil => exact .inl ⟨.missing,.inl rfl,fun _ _ => by
      simp [countedScatter_run,readCount,readAnswer,StateT.run_bind]; rfl⟩
  | cons ans rest =>
    cases ans <;> try (exact .inl ⟨.invalid,.inr rfl,fun _ _ => by
      simp [countedScatter_run,readCount,readAnswer,StateT.run_bind]; rfl⟩)
    rename_i copied
    have load (g cpu) : readCount.run (⟨k,.value copied :: rest,[],g,cpu⟩ : Context) =
        .ok (copied,⟨k,rest,[],g,cpu⟩) := rfl
    rcases scatter_loop bs k bytes copied rest task space slices with ⟨err,code,h⟩ | ⟨e,bk,tail,hb,mem,h⟩
    · exact .inl ⟨err,code,fun g cpu => by simp only [countedScatter_run,load,ok_bind,scatter_eq,h g cpu]; rfl⟩
    by_cases over : bytes.length < copied
    · exact .inl ⟨.invalid,.inr rfl,fun g cpu => by
        simp only [countedScatter_run,load,ok_bind,scatter_eq,h g cpu,over,ite_true]; rfl⟩
    · exact .inr ⟨copied,bk,tail,by omega,hb,mem,fun _ => rfl,fun g cpu => by
        simp only [countedScatter_run,load,ok_bind,scatter_eq,h g cpu,over,ite_false]; rfl⟩

theorem scatter_answers_exact {k : KernelData} {sp : AddressSpace} {t : Task}
    (bs : List UserBuffer) (bytes : List UInt8) (as : List Answer)
    (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    (slices : WritableSlices sp k.backing bs bytes.length) :
    (∃ err, (err = .missing ∨ err = .invalid) ∧ ∀ g cpu,
      (countedScatter bs bytes).run ⟨k,as,[],g,cpu⟩ = .error (.input err)) ∨
    ∃ copied bk rest, copied ≤ bytes.length ∧ bk.nextPage = k.backing.nextPage ∧
      applyWrites sp k.backing (scatterWrites bs (bytes.take copied)) = bk ∧ ∀ g cpu,
      (countedScatter bs bytes).run ⟨k,as,[],g,cpu⟩ =
        .ok (copied,⟨{k with backing := bk},rest,[],g,cpu⟩) := by
  rcases scatter_answers_with_packet bs bytes as task space slices with h | ⟨n,bk,tail,bound,page,mem,_,h⟩
  · exact .inl h
  · exact .inr ⟨n,bk,tail,bound,page,mem,h⟩

theorem scatter_answers {k : KernelData} {sp : AddressSpace} {t : Task}
    (bs : List UserBuffer) (bytes : List UInt8) (as : List Answer)
    (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    (slices : WritableSlices sp k.backing bs bytes.length) :
    (∃ err, (err = .missing ∨ err = .invalid) ∧ ∀ g cpu,
      (countedScatter bs bytes).run ⟨k,as,[],g,cpu⟩ = .error (.input err)) ∨
    ∃ copied bk rest, copied ≤ bytes.length ∧ bk.nextPage = k.backing.nextPage ∧ ∀ g cpu,
      (countedScatter bs bytes).run ⟨k,as,[],g,cpu⟩ =
        .ok (copied,⟨{k with backing := bk},rest,[],g,cpu⟩) := by
  rcases scatter_answers_exact bs bytes as task space slices with h | ⟨n,bk,tail,bound,page,_,h⟩
  · exact .inl h
  · exact .inr ⟨n,bk,tail,bound,page,h⟩

end ProvableZdr.Llama2c.Pipe
