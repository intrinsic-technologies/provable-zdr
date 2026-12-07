import ProvableZdr.Llama2c.Musl.Stdio.VectorImport

namespace ProvableZdr.Llama2c.Musl.Stdio.VectorImport
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- For each copied entry Linux consumes an ok or an EFAULT answer. -/
def scan : Nat → List Answer → Except ReplyError (Bool × List Answer)
  | 0, answers => .ok (true,answers)
  | _+1, [] => .error .missing
  | n+1, a::rest => match a.succeedsOr? Errno.EFAULT with
    | none => .error .invalid
    | some false => .ok (false,rest)
    | some true => scan n rest

theorem scan_ok (n : Nat) (tail : List Answer) : scan n (List.replicate n .ok ++ tail)=.ok (true,tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.cons_append,scan,show Answer.ok.succeedsOr? Errno.EFAULT=some true from rfl] using ih

theorem scan_refused {n answers err} (h : scan n answers=.error err) : err=.missing ∨ err=.invalid := by
  induction n generalizing answers with
  | zero => cases h
  | succ n ih =>
    cases answers with
    | nil => exact .inl (Except.error.inj h.symm)
    | cons a rest =>
      simp only [scan] at h
      split at h
      · exact .inr (Except.error.inj h.symm)
      · cases h
      · exact ih h

private def onRead {α : Type} (result : Except ReplyError (Bool × List Answer))
    (k : KernelData) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    (fault good : α) : Except Stop (α × Context) :=
  match result with
  | .error e => .error (.input e)
  | .ok (ok,rest) => .ok (if ok then good else fault,⟨k,rest,[],growths,cpu⟩)

private theorem read {k sp a bs growths cpu} (sel : k.currentSpace?=some sp)
    (access : AccessOk k .read a.toNat 16) (range : AddressSpace.isUserRange a.toNat 16=true)
    (bytes : sp.readBytes k.backing a.toNat 16=some bs) (answers : List Answer) :
    (readUserBytes a 16).run ⟨k,answers,[],growths,cpu⟩ = onRead (scan 1 answers) k growths cpu none (some bs) := by
  simp only [readUserBytes, StateT.run_bind,checkUserAccess_run_of_ok k .read _ _ answers access]
  cases answers with
  | nil =>
    simp [scan,onRead,sel,getAddressSpace,range,bytes,readSucceedsOr,readAnswer,StateT.run,bind,StateT.bind,get,
      getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,Except.pure,Except.bind]
    rfl
  | cons a rest =>
    cases choice : a.succeedsOr? Errno.EFAULT with
    | none =>
      simp [scan,onRead,sel,getAddressSpace,range,bytes,readSucceedsOr,readAnswer,StateT.run,bind,StateT.bind,get,
        getThe,MonadStateOf.get,StateT.get,set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,choice]
      rfl
    | some b =>
      cases b <;>
        simp [scan,onRead,sel,getAddressSpace,range,bytes,readSucceedsOr,readAnswer,StateT.run,bind,StateT.bind,get,
          getThe,MonadStateOf.get,StateT.get,set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,choice] <;> rfl

private theorem okBind {α β : Type} (v : α) (f : α → Except Stop β) : (Except.ok v >>= f)=f v := rfl

/-- The length word of entry `i`, which the copy checks before the whole entry, is accessible
and readable. -/
private theorem lengthWord {k sp p vs} (found : k.currentSpace?=some sp) (atVec : Musl.IovecsAt k p vs)
    (allocated : ∀ address bp offset, LinuxUserProofs.Memory.location (LinuxUserProofs.Memory.space k) address=some (bp,offset) → bp<k.backing.nextPage)
    (i : Nat) (hi : i<vs.length) :
    AccessOk k .read (p.toNat+16*i+Iovec.lengthOffset) wordSize ∧
      (sp.readBytes k.backing (p.toNat+16*i+Iovec.lengthOffset) wordSize).isSome=true := by
  let a := BitVec.ofNat 64 (p.toNat+16*i+8)
  have low : p.toNat+16*vs.length≤2^47 := atVec.1.1
  have off : a.toNat=p.toNat+16*i+8 := by simp only [a,BitVec.toNat_ofNat]; omega
  have rd := atVec.1.sub (b:=a) (k:=8) (by omega) (by omega)
  have full := accessiblePrefix_of_accessible k a 8 .Memory_Read (.inl rfl) rd.2 rd.1 allocated
  change (LinuxUserProofs.Memory.space k).accessiblePrefix k.backing .read a.toNat 8=8 at full
  have space : LinuxUserProofs.Memory.space k=sp := congrArg (fun s : Option AddressSpace => s.getD {}) found
  rw [space,off] at full
  refine ⟨AccessOk.of_full found full,?_⟩
  change (sp.readBytes k.backing (p.toNat+16*i+8) 8).isSome=true
  simp [AddressSpace.readBytes,full,guard]

private theorem copyStep {k : KernelData} {sp growths cpu} (found : k.currentSpace?=some sp)
    (base : Nat) (done : List Iovec) (n : Nat)
    (head : Iovec) (bs : List UInt8) (answers : List Answer)
    (access : IovecEntryAccessOk k (base+16*done.length))
    (lengthReadable : (sp.readBytes k.backing (base+16*done.length+Iovec.lengthOffset) wordSize).isSome=true)
    (actual : (readUserBytes (BitVec.ofNat 64 (base+16*done.length)) 16).run ⟨k,answers,[],growths,cpu⟩ =
      onRead (scan 1 answers) k growths cpu none (some bs))
    (decoded : decodeIovec bs=head) (small : ¬2^63≤head.length) :
    (copyIovecs.loop base (n+1) done).run ⟨k,answers,[],growths,cpu⟩ =
      match scan 1 answers with
      | .error e => .error (.input e)
      | .ok (false,rest) => .ok (.error Errno.EFAULT,⟨k,rest,[],growths,cpu⟩)
      | .ok (true,rest) => (copyIovecs.loop base n (head::done)).run ⟨k,rest,[],growths,cpu⟩ := by
  have ran := copyIovecs_loop_run (growths:=growths) (cpu:=cpu) k sp base n done answers found access
  dsimp only at ran
  rw [ran,ite_eq_left lengthReadable]
  simp only [StateT.run_bind,Iovec.size,actual]
  cases scan 1 answers with
  | error e => rfl
  | ok pair =>
    obtain ⟨b,rest⟩ := pair
    cases b
    · rfl
    · change ((if 2^63≤(decodeIovec bs).length then pure (.error Errno.EINVAL)
        else copyIovecs.loop base n (decodeIovec bs::done))).run _=_
      rw [decoded,ite_eq_right small]

private theorem copy {k sp p vs growths cpu} (found : k.currentSpace?=some sp) (atVec : Musl.IovecsAt k p vs)
    (lowKernel : p.toNat+16*vs.length≤AddressSpace.userAddressLimit)
    (allocated : ∀ address bp offset, LinuxUserProofs.Memory.location (LinuxUserProofs.Memory.space k) address=some (bp,offset) → bp<k.backing.nextPage)
    (signed : ∀ v∈vs, v.length<2^63) (done todo : List Iovec) (all : done.reverse++todo=vs)
    (answers : List Answer) :
    (copyIovecs.loop p.toNat todo.length done).run ⟨k,answers,[],growths,cpu⟩ =
      onRead (scan todo.length answers) k growths cpu (.error Errno.EFAULT) (.ok vs) := by
  induction todo generalizing done answers with
  | nil =>
    have eq : done.reverse=vs := by simpa using all
    rw [←eq]; rfl
  | cons v vs' ih =>
    have len := congrArg List.length all
    simp only [List.length_append,List.length_reverse,List.length_cons] at len
    have hi : done.length<vs.length := by omega
    have elem : vs[done.length]=v := by
      subst vs
      rw [List.getElem_append_right (by simp)]
      simp
    let ptr := BitVec.ofNat 64 (p.toNat+16*done.length)
    have low : p.toNat+16*vs.length≤2^47 := atVec.1.1
    have off : ptr.toNat=p.toNat+16*done.length := by simp only [ptr,BitVec.toNat_ofNat]; omega
    have range : AddressSpace.isUserRange ptr.toNat 16=true := by
      simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq,off]
      omega
    obtain ⟨access,bytes,decoded⟩ := entry found atVec allocated done.length hi
    have actual := read (growths:=growths) (cpu:=cpu) found access range bytes answers
    rw [elem] at decoded
    have small : ¬2^63≤v.length := Nat.not_le.mpr (signed v (elem ▸ List.getElem_mem _))
    have next := ih (v::done) (by simpa using all)
    have word := lengthWord found atVec allocated done.length hi
    rw [List.length_cons,copyStep found p.toNat done vs'.length v _ answers ⟨access,word.1⟩ word.2
      actual decoded small]
    cases answers with
    | nil => rfl
    | cons a rest =>
      cases choose : a.succeedsOr? Errno.EFAULT with
      | none => simp only [scan,choose]; rfl
      | some b =>
        cases b with
        | false => simp only [scan,choose]; rfl
        | true => simpa only [scan,choose] using next rest

set_option maxHeartbeats 30000 in
/-- Exact execution of importUserIovecs, including all refused inputs and an
accepted reply consisting of one ok per entry. -/
theorem run {k sp p vs growths cpu} (found : k.currentSpace?=some sp) (atVec : Musl.IovecsAt k p vs)
    (lowKernel : p.toNat+16*vs.length≤AddressSpace.userAddressLimit)
    (allocated : ∀ address bp offset, LinuxUserProofs.Memory.location (LinuxUserProofs.Memory.space k) address=some (bp,offset) → bp<k.backing.nextPage)
    (nonempty : vs.length≠0) (fast : vs.length≤fastIovCount) (signed : ∀ v∈vs, v.length<2^63)
    (answers : List Answer) :
    (importUserIovecs p vs.length).run ⟨k,answers,[],growths,cpu⟩ =
      match scan vs.length answers with
      | .error err => .error (.input err)
      | .ok (false,rest) => .ok (.failed Errno.EFAULT,⟨k,rest,[],growths,cpu⟩)
      | .ok (true,rest) => .ok ((match importIovecs vs with
          | .error e => .failed e
          | .ok io => if io.request=0 then .empty else .imported io),⟨k,rest,[],growths,cpu⟩) := by
  have range : AddressSpace.isUserRange p.toNat (16*vs.length)=true := by
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have cap : ¬maxIovCount<vs.length := Nat.not_lt.mpr (Nat.le_trans fast (by decide : fastIovCount≤maxIovCount))
  have copied := copy (growths:=growths) (cpu:=cpu) found atVec lowKernel allocated signed [] vs rfl answers
  simp only [importUserIovecs,cap,nonempty,↓reduceIte,IovecAllocationChoice.read,Nat.not_lt_of_ge fast,
    StateT.run_bind,pure_bind,dite_false,copyIovecs,Iovec.size,range,copied]
  cases scan vs.length answers with
  | error e => rfl
  | ok pair =>
    obtain ⟨b,rest⟩ := pair
    cases b
    · rfl
    · simp only [onRead,↓reduceIte,okBind]
      cases importIovecs vs <;> rfl

end ProvableZdr.Llama2c.Musl.Stdio.VectorImport
