import LinuxUserProofs.Process.RegularReadvCopy
import LinuxUserProofs.VM.Iovec

/-! Pair every answer to the small user iovec array used by runq. -/
namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

/-- An import step can only consume answers. Its two starting kernels keep
their own memory and tables; success agrees on both the result and the answer suffix. -/
inductive ImportPair (j s : KernelData) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) {α : Type} :
    Except Stop (α × Context) → Except Stop (α × Context) → Prop where
  | missing : ImportPair j s g cpu (.error (.input .missing)) (.error (.input .missing))
  | invalid : ImportPair j s g cpu (.error (.input .invalid)) (.error (.input .invalid))
  | parsed (x : α) (rest : List Answer) :
    ImportPair j s g cpu (.ok (x,⟨j,rest,[],g,cpu⟩)) (.ok (x,⟨s,rest,[],g,cpu⟩))

local macro "import_answer" : tactic => `(tactic| first | exact .parsed _ _ | exact .missing | exact .invalid)

/-- Follow the same parsed result and remaining answers in the next syscall action. -/
private theorem ImportPair.bind {j s g cpu answers} {α β : Type}
    {left right : SysM α} {nextJ nextS : α → SysM β}
    (first : ImportPair j s g cpu (left.run ⟨j,answers,[],g,cpu⟩) (right.run ⟨s,answers,[],g,cpu⟩))
    (next : ∀ x rest, ImportPair j s g cpu ((nextJ x).run ⟨j,rest,[],g,cpu⟩) ((nextS x).run ⟨s,rest,[],g,cpu⟩)) :
    ImportPair j s g cpu ((left >>= nextJ).run ⟨j,answers,[],g,cpu⟩) ((right >>= nextS).run ⟨s,answers,[],g,cpu⟩) := by
  simp only [StateT.run_bind]
  generalize lhs : left.run ⟨j,answers,[],g,cpu⟩ = l at first ⊢
  generalize rhs : right.run ⟨s,answers,[],g,cpu⟩ = r at first ⊢
  cases first with
  | missing | invalid => import_answer
  | parsed x tail => exact next x tail

private theorem read_entry_pair {j s : KernelData} {a b rho}
    (space : ChildSpace rho a b j.backing s.backing)
    (ja : MappedPagesAllocated a j.backing) (sa : MappedPagesAllocated b s.backing)
    (js : j.currentSpace? = some a) (ss : s.currentSpace? = some b)
    (p : BitVec 64) (jok : AccessOk j .read p.toNat 16) (sok : AccessOk s .read p.toNat 16)
    (answers : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ImportPair j s g cpu ((readUserBytes p 16).run ⟨j,answers,[],g,cpu⟩)
      ((readUserBytes p 16).run ⟨s,answers,[],g,cpu⟩) := by
  have left := checkUserAccess_run_of_ok (growths := g) (cpu := cpu) j .read _ _ answers jok
  have right := checkUserAccess_run_of_ok (growths := g) (cpu := cpu) s .read _ _ answers sok
  simp only [readUserBytes,StateT.run_bind,left,right]
  simp only [show ((16 : Nat) == 0) = false from rfl,Bool.false_eq_true,↓reduceIte,
    getAddressSpace,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,
    StateT.pure,Except.pure,Except.bind,js,ss,space.readBytes ja sa]
  cases found : (if AddressSpace.isUserRange p.toNat 16 then b.readBytes s.backing p.toNat 16 else none) with
  | none => import_answer
  | some bs =>
    cases answers with
    | nil => import_answer
    | cons head tail =>
      cases answer : head.succeedsOr? Errno.EFAULT with
      | none =>
        simp only [readSucceedsOr,readAnswer,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,
          set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,answer]
        import_answer
      | some ok =>
        cases ok <;> simp only [readSucceedsOr,readAnswer,bind,StateT.bind,get,getThe,MonadStateOf.get,
          StateT.get,set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,answer] <;> import_answer

structure IovecArrayPair (j s : KernelData) (p : BitVec 64) (count : Nat) where
  jointSpace : AddressSpace
  soloSpace : AddressSpace
  pageNames : PageRenaming
  related : ChildSpace pageNames jointSpace soloSpace j.backing s.backing
  jointAllocated : MappedPagesAllocated jointSpace j.backing
  soloAllocated : MappedPagesAllocated soloSpace s.backing
  jointSelected : j.currentSpace? = some jointSpace
  soloSelected : s.currentSpace? = some soloSpace
  jointCheck : ∀ i < count, AccessOk j .read (BitVec.ofNat 64 (p.toNat + Iovec.size*i)).toNat Iovec.size
  soloCheck : ∀ i < count, AccessOk s .read (BitVec.ofNat 64 (p.toNat + Iovec.size*i)).toNat Iovec.size
  /-- The length word of each entry, which the copy checks before the whole entry (lean-x86,
  the library's `IovecEntryAccessOk`). -/
  jointLength : ∀ i < count, AccessOk j .read (p.toNat + Iovec.size*i + Iovec.lengthOffset) wordSize
  soloLength : ∀ i < count, AccessOk s .read (p.toNat + Iovec.size*i + Iovec.lengthOffset) wordSize

private theorem IovecArrayPair.loop {j s p count} (site : IovecArrayPair j s p count) (n : Nat)
    (copied : List Iovec) (enough : copied.length+n ≤ count) (answers : List Answer)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ImportPair j s g cpu ((copyIovecs.loop p.toNat n copied).run ⟨j,answers,[],g,cpu⟩)
      ((copyIovecs.loop p.toNat n copied).run ⟨s,answers,[],g,cpu⟩) := by
  induction n generalizing copied answers with
  | zero => import_answer
  | succ n ih =>
    let addr := BitVec.ofNat 64 (p.toNat+Iovec.size*copied.length)
    have one := read_entry_pair site.related site.jointAllocated site.soloAllocated site.jointSelected site.soloSelected
      addr (site.jointCheck copied.length (by omega)) (site.soloCheck copied.length (by omega)) answers g cpu
    -- The length word is checked first (lean-x86): both accesses pass, and the two spaces
    -- read the same bytes there.
    have jrun := copyIovecs_loop_run (growths := g) (cpu := cpu) j site.jointSpace p.toNat n copied answers
      site.jointSelected ⟨site.jointCheck copied.length (by omega),site.jointLength copied.length (by omega)⟩
    have srun := copyIovecs_loop_run (growths := g) (cpu := cpu) s site.soloSpace p.toNat n copied answers
      site.soloSelected ⟨site.soloCheck copied.length (by omega),site.soloLength copied.length (by omega)⟩
    dsimp only at jrun srun
    rw [jrun,srun,← site.related.readBytes site.jointAllocated site.soloAllocated]
    split <;> rename_i readable <;> try simp only [readable,↓reduceIte]
    · apply ImportPair.bind one
      intro result rest
      cases result with
      | none => import_answer
      | some bytes =>
        by_cases long : 2^63 ≤ (decodeIovec bytes).length
        · simp only [long,↓reduceIte]; import_answer
        · simpa only [long,↓reduceIte] using ih (decodeIovec bytes :: copied)
            (by simp only [List.length_cons]; omega) rest
    · import_answer

/-- For the fast (at most eight entry) array, an invalid range or segment, zero-length
transfer, injected fault, or successful import gives the same result and remaining answers.
This includes the two-entry arrays used by both readv and writev in runq. -/
theorem IovecArrayPair.imported {j s p count} (site : IovecArrayPair j s p count) (small : count ≤ fastIovCount)
    (answers : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ImportPair j s g cpu ((importUserIovecs p count).run ⟨j,answers,[],g,cpu⟩)
      ((importUserIovecs p count).run ⟨s,answers,[],g,cpu⟩) := by
  have valid : ¬ maxIovCount < count := Nat.not_lt_of_ge (Nat.le_trans small (by decide))
  by_cases zero : count = 0
  · subst count; import_answer
  have fast {k : KernelData} : (IovecAllocationChoice.read count).run ⟨k,answers,[],g,cpu⟩ =
      .ok (.available,⟨k,answers,[],g,cpu⟩) := by simp [IovecAllocationChoice.read,Nat.not_lt_of_ge small]; rfl
  simp only [importUserIovecs,valid,zero,ite_false,StateT.run_bind]
  rw [fast,fast]
  simp only [bind,Except.bind]
  have entries : ImportPair j s g cpu ((copyIovecs p.toNat count).run ⟨j,answers,[],g,cpu⟩)
      ((copyIovecs p.toNat count).run ⟨s,answers,[],g,cpu⟩) := by
    by_cases range : AddressSpace.isUserRange p.toNat (Iovec.size*count) = true
    · simpa only [copyIovecs,range,↓reduceIte] using site.loop count [] (by simp) answers g cpu
    · simp only [copyIovecs,range]; import_answer
  apply ImportPair.bind entries
  intro copied rest
  cases copied with
  | error => import_answer
  | ok buffers =>
    cases h : importIovecs buffers with
    | error => simp only [h]; import_answer
    | ok iov => simp only [h]; import_answer

end LinuxUserProofs.EngineProjection
