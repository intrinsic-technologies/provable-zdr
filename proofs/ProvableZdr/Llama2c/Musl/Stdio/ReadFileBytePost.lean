import ProvableZdr.Llama2c.Musl.Stdio.ReadFileDest

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

private theorem bytesFrom {a start o log} (prior : TimersExpired (prepared a.caller a.buf) start)
    (p : PostFrom a start o log) (r : TimerReady a) (positive : word o.values 0≠0) :
    ∃ before answers, log=[(before,.reply answers)] ∧ ∀ i < (word o.values 0).toNat,
      memLoad o.store (word a.caller.args 6+BitVec.ofNat 64 i) 8=
        (FileContents.byte a.pages before.external.backing (a.source.file.file.openFile.offset+i)).toBitVec := by
  obtain ⟨_,_,before,answers,tid,raw,out,m,v,file,rs,cur,inc,_,opened,_,_,data,back,actual⟩ := p
  have view := (Across.of_dataAfter prior inc cur data back).space
  have phase := back.memory (data.current.trans cur)
  cases data with
  | error e =>
    have neg : ¬ 0 < e.toErrno.result.toInt := by cases e <;> decide
    rw [Returned,ite_eq_right neg] at actual
    exact False.elim (positive actual.2.2.2.1)
  | copied n mid bound _ _ fr direct buffer =>
    by_cases empty : n=0
    · subst n
      rw [Returned,ite_eq_right (by decide : ¬ 0 < (BitVec.ofNat 64 0).toInt)] at actual
      exact False.elim (positive actual.2.2.2.1)
    have loaded (x : Ptr) : memLoad m x 8=(memByte mid x).toBitVec := by
      apply (Musl.memLoad_of_memory phase.1 phase.2 x 8).trans
      change memLoad mid x 8=(memByte mid x).toBitVec
      simp [memLoad]
    refine ⟨before,answers,rs,actual.destinationAfterTimers r view rfl (Nat.pos_of_ne_zero empty) bound _ ?_ ?_⟩
    · intro i hi
      rw [loaded,direct i hi,opened]
    · intro hi
      have byte := buffer 0 (by omega)
      rw [show a.buf+BitVec.ofNat 64 0=a.buf by bv_omega,Nat.add_zero] at byte
      rw [loaded,byte,opened]

theorem Post.bytes {a o log} (p : Post a o log) (r : Ready a) (positive : word o.values 0≠0) :
    ∃ before answers, log=[(before,.reply answers)] ∧ ∀ i < (word o.values 0).toNat,
      memLoad o.store (word a.caller.args 6+BitVec.ofNat 64 i) 8=
        (FileContents.byte a.pages before.external.backing (a.source.file.file.openFile.offset+i)).toBitVec :=
  bytesFrom (.refl _) p ⟨r.input,r.layout,r.scratch,r.ret,r.quiet,r.handler⟩ positive

theorem timerPostBytes {a o log} (p : timerSpec.post a o log) (r : TimerReady a) (positive : word o.values 0≠0) :
    ∃ before answers, log=[(before,.reply answers)] ∧ ∀ i < (word o.values 0).toNat,
      memLoad o.store (word a.caller.args 6+BitVec.ofNat 64 i) 8=
        (FileContents.byte a.pages before.external.backing (a.source.file.file.openFile.offset+i)).toBitVec := by
  obtain ⟨start,nominal,prior,core,after_,eq⟩ := p
  have vals := congrArg (fun x : CFG.Output X86Proofs.Lift.Value KernelData X86Proofs.Lift.Reg.count => x.values) eq
  change o.values = nominal.values at vals
  rw [vals] at positive ⊢
  obtain ⟨before,answers,history,bytes⟩ := bytesFrom prior core r positive
  exact ⟨before,answers,history,fun i hi =>
    (Musl.memLoad_of_memory after_.memory.1 after_.memory.2.1 _ _).trans (bytes i hi)⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
