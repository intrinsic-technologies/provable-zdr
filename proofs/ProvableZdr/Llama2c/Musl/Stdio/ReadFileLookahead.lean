import ProvableZdr.Llama2c.Musl.Stdio.ReadFileInv

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

/-- The count in the returned vector (or scalar) data and the two FILE
cursors agree when the callback supplies the entire residual request. -/
theorem Returned.lookahead {c buf raw v m o n} (ret : Returned c buf raw v m o)
    (positive : word c.args 2≠0) (nPos : 0<n) (rawEq : raw=BitVec.ofNat 64 n)
    (fits : n≤requested c) (small : requested c≤LinuxUser.Syscalls.Files.maxRwCount)
    (complete : word o.values 0=word c.args 2) :
    directLength c<n ∧
    o.store=ReadReply.filled c (ReadReply.spilled (mode c) v m) buf (buf+BitVec.ofNat 64 (n-directLength c)) ∧
    memLoad o.store (word c.args 7+8) 64=buf+1 ∧
    memLoad o.store (word c.args 7+16) 64=buf+BitVec.ofNat 64 (n-directLength c) := by
  obtain ⟨ax,sp,fs,act⟩ := ret
  have cap : LinuxUser.Syscalls.Files.maxRwCount<2^63 := by decide
  have natRaw : raw.toNat=n := rawEq ▸ Nat.mod_eq_of_lt (by omega)
  have pos : 0<raw.toInt := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [natRaw]; omega),natRaw]; omega
  rw [ite_eq_left pos] at act
  unfold Positive at act
  have need : directLength c+1=(word c.args 2).toNat := by unfold directLength; bv_omega
  have hi : directLength c<n := by
    apply Classical.byContradiction
    intro bad
    have short : (word v 0).toNat≤directLength c := by rw [ax,natRaw]; omega
    rw [ite_eq_left short] at act
    have eq := congrArg BitVec.toNat (act.1.symm.trans complete)
    rw [ax,natRaw] at eq; omega
  rw [ite_eq_right (by rw [ax,natRaw]; omega)] at act
  have rest : word v 0-(word c.args 2-1)=BitVec.ofNat 64 (n-directLength c) := by
    apply BitVec.eq_of_toNat_eq
    have first : (word c.args 2-1).toNat=directLength c := rfl
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ax,natRaw,first]; omega)),ax,natRaw,first]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [rest,BitVec.add_comm (BitVec.ofNat 64 _)] at act
  exact ⟨hi,act.2.1,act.2.2.1,act.2.2.2.1⟩


/-- When the callback completes the request, the updated descriptor offset,
FILE cursors and surplus buffer bytes all use the same kernel count. -/
theorem lookaheadFrom {a start o rs} (prior : TimersExpired (prepared a.caller a.buf) start)
    (post : PostFrom a start o rs) (ready : TimerReady a)
    (complete : word o.values 0=word a.caller.args 2)
    (apart : ∀ r∈fillWrites a.caller, Apart a.caller.mem a.buf 1024 r.1 r.2) :
    ∃ before answers n, rs=[(before,.reply answers)] ∧ directLength a.caller<n ∧
      n≤requested a.caller ∧ n≤a.size-a.source.file.file.openFile.offset ∧
      o.store.openFiles.openFiles.get? a.source.file.file.entry.openFileId=some
        {a.source.file.file.openFile with offset:=a.source.file.file.openFile.offset+n} ∧
      memLoad o.store (word a.caller.args 7+8) 64=a.buf+1 ∧
      memLoad o.store (word a.caller.args 7+16) 64=a.buf+BitVec.ofNat 64 (n-directLength a.caller) ∧
      ∀ i<n-directLength a.caller, memByte o.store (a.buf+BitVec.ofNat 64 i)=
        FileContents.byte a.pages before.external.backing (a.source.file.file.openFile.offset+(directLength a.caller+i)) := by
  obtain ⟨_,_,before,answers,tid,raw,out,m,v,file,rsEq,cur,inc,_,opened,_,entry,data,back,actual⟩ := post
  have view := (Across.of_dataAfter prior inc cur data back).space
  have after := back.memory (data.current.trans cur)
  have finalTable := congrArg KernelData.openFiles back.eq_tasks
  change m.openFiles=out.openFiles at finalTable
  have nonzero := complete ▸ ready.input.positive
  cases data with
  | error e =>
    have neg : ¬0<e.toErrno.result.toInt := by cases e <;> decide
    rw [Returned,ite_eq_right neg] at actual
    exact (nonzero actual.2.2.2.1).elim
  | copied n dst req avail _ fr direct buffer =>
    by_cases zero : n=0
    · subst n
      rw [Returned,ite_eq_right (by decide : ¬0<(BitVec.ofNat 64 0).toInt)] at actual
      exact (nonzero actual.2.2.2.1).elim
    obtain ⟨hi,store,pos,ending⟩ := actual.lookahead ready.input.positive (Nat.pos_of_ne_zero zero) rfl req a.source.small complete
    have writes := fillFrame (c:=a.caller) (scalar:=mode a.caller) (m:=m) (buf:=a.buf)
      (ending:=a.buf+BitVec.ofNat 64 (n-directLength a.caller)) actual.2.1
    rw [←store] at writes
    refine ⟨before,answers,n,rsEq,hi,req,opened ▸ avail,?_,pos,ending,?_⟩
    · obtain ⟨b,eq⟩ := writes.eq
      rw [eq]
      change m.openFiles.openFiles.get? _=_
      rw [finalTable]; simp [KernelData.setOpenFileOffset,OpenFileTable.insert,entry,opened]
    · intro i valid
      have lo := a.source.right.writable.1
      have count : n≤directLength a.caller+1024 := req
      have addr := toNat_add_ofNat lo (i:=i) (by omega)
      have beforeByte := buffer i valid
      rw [opened] at beforeByte
      apply (writes.bytes _ (by omega) (fun r hr =>
        (Apart.of_space' view ((apart r hr).symm.sub lo (by rw [addr]; omega) (by rw [addr]; omega))).symm)).trans
      have eq := Musl.memLoad_of_memory after.1 after.2 (a.buf+BitVec.ofNat 64 i) 8
      change memLoad m _ 8=memLoad dst _ 8 at eq
      have byte : memByte m (a.buf+BitVec.ofNat 64 i)=memByte dst (a.buf+BitVec.ofNat 64 i) := by
        simpa [memLoad] using congrArg UInt8.ofBitVec eq
      exact byte.trans beforeByte

theorem Post.lookahead {a o rs} (post : Post a o rs) (ready : Ready a)
    (complete : word o.values 0=word a.caller.args 2)
    (apart : ∀ r∈fillWrites a.caller, Apart a.caller.mem a.buf 1024 r.1 r.2) :
    ∃ before answers n, rs=[(before,.reply answers)] ∧ directLength a.caller<n ∧
      n≤requested a.caller ∧ n≤a.size-a.source.file.file.openFile.offset ∧
      o.store.openFiles.openFiles.get? a.source.file.file.entry.openFileId=some
        {a.source.file.file.openFile with offset:=a.source.file.file.openFile.offset+n} ∧
      memLoad o.store (word a.caller.args 7+8) 64=a.buf+1 ∧
      memLoad o.store (word a.caller.args 7+16) 64=a.buf+BitVec.ofNat 64 (n-directLength a.caller) ∧
      ∀ i<n-directLength a.caller, memByte o.store (a.buf+BitVec.ofNat 64 i)=
        FileContents.byte a.pages before.external.backing (a.source.file.file.openFile.offset+(directLength a.caller+i)) :=
  lookaheadFrom (.refl _) post ⟨ready.input,ready.layout,ready.scratch,ready.ret,ready.quiet,ready.handler⟩ complete apart

theorem timerPostLookahead {a o rs} (post : timerSpec.post a o rs) (ready : TimerReady a)
    (complete : word o.values 0=word a.caller.args 2)
    (apart : ∀ r∈fillWrites a.caller, Apart a.caller.mem a.buf 1024 r.1 r.2) :
    ∃ before answers n, rs=[(before,.reply answers)] ∧ directLength a.caller<n ∧
      n≤requested a.caller ∧ n≤a.size-a.source.file.file.openFile.offset ∧
      o.store.openFiles.openFiles.get? a.source.file.file.entry.openFileId=some
        {a.source.file.file.openFile with offset:=a.source.file.file.openFile.offset+n} ∧
      memLoad o.store (word a.caller.args 7+8) 64=a.buf+1 ∧
      memLoad o.store (word a.caller.args 7+16) 64=a.buf+BitVec.ofNat 64 (n-directLength a.caller) ∧
      ∀ i<n-directLength a.caller, memByte o.store (a.buf+BitVec.ofNat 64 i)=
        FileContents.byte a.pages before.external.backing (a.source.file.file.openFile.offset+(directLength a.caller+i)) := by
  obtain ⟨start,nominal,prior,core,times,eq⟩ := post
  have vals := congrArg (fun x : CFG.Output X86Proofs.Lift.Value KernelData X86Proofs.Lift.Reg.count => x.values) eq
  change o.values=nominal.values at vals
  rw [vals] at complete
  obtain ⟨before,answers,n,log,hi,req,avail,desc,pos,ending,bytes⟩ :=
    lookaheadFrom prior core ready complete apart
  refine ⟨before,answers,n,log,hi,req,avail,?_,?_,?_,?_⟩
  · have preserve {m k : KernelData} (history : TimersExpired m k)
        (found : m.openFiles.openFiles.get? a.source.file.file.entry.openFileId =
          some {a.source.file.file.openFile with offset := a.source.file.file.openFile.offset+n}) :
        k.openFiles.openFiles.get? a.source.file.file.entry.openFileId =
          some {a.source.file.file.openFile with offset := a.source.file.file.openFile.offset+n} := by
        induction history with
        | refl => exact found
        | expire _ hf ht _ _ ih =>
          exact ih (expiredKernel_static _ _ _ found (.inl ⟨_,a.source.file.file.targetIsFile⟩) _ _ _ _ _ hf ht)
    exact preserve times desc
  · exact (Musl.memLoad_of_memory times.memory.1 times.memory.2.1 _ _).trans pos
  · exact (Musl.memLoad_of_memory times.memory.1 times.memory.2.1 _ _).trans ending
  · intro i valid
    apply Eq.trans _ (bytes i valid)
    simpa [memLoad] using congrArg UInt8.ofBitVec
      (Musl.memLoad_of_memory times.memory.1 times.memory.2.1 (a.buf+BitVec.ofNat 64 i) 8)

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
