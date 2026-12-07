import ProvableZdr.Llama2c.Musl.Stdio.ReadFileCall

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

theorem positiveCount {c buf m v o raw n} (post : Returned c buf raw v m o) (rc : raw=BitVec.ofNat 64 n)
    (positive : 0<n) (fits : n≤requested c) (small : requested c≤maxRwCount) (count : word c.args 2≠0) :
    (word o.values 0).toNat = min n (word c.args 2).toNat := by
  have lim : maxRwCount<2^63 := by decide
  have natRaw : raw.toNat=n := by rw [rc]; exact Nat.mod_eq_of_lt (by omega)
  have pos : 0<raw.toInt := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [natRaw]; omega),natRaw]; omega
  obtain ⟨ax,_,_,actual⟩ := post
  rw [ite_eq_left pos] at actual
  unfold Positive at actual
  have first : directLength c+1=(word c.args 2).toNat := by
    unfold directLength; bv_omega
  by_cases short : (word v 0).toNat ≤ directLength c
  · rw [ite_eq_left short] at actual
    rw [actual.1,ax,natRaw]
    rw [ax,natRaw] at short
    exact (Nat.min_eq_left (by omega)).symm
  · rw [ite_eq_right short] at actual
    rw [actual.1]
    rw [ax,natRaw] at short
    exact (Nat.min_eq_right (by omega)).symm

/-- A callback supplying fread either returns no bytes, or returns a
positive count bounded by the residual request. The latter takes the
minimum of kernel bytes fetched and the caller's requested length. -/
theorem PostFrom.count {a start o rs} (p : PostFrom a start o rs) (input : Input a.caller a.buf a.fd) :
    (word o.values 0=0) ∨ ∃ n, 0<n ∧ n≤requested a.caller ∧ n≤a.size-a.source.file.file.openFile.offset ∧
      (word o.values 0).toNat=min n (word a.caller.args 2).toNat ∧
      0<(word o.values 0).toNat ∧ (word o.values 0).toNat≤(word a.caller.args 2).toNat := by
  obtain ⟨_,_,before,_,_,raw,out,m,v,file,_,_,_,_,opened,_,_,data,_,ret⟩ := p
  cases data with
  | error err =>
    have neg : ¬ 0 < err.toErrno.result.toInt := by cases err <;> decide
    rw [Returned,ite_eq_right neg] at ret
    exact .inl ret.2.2.2.1
  | copied n mid req avail eof fr left right =>
    by_cases nz : n=0
    · subst n
      rw [Returned,ite_eq_right (by decide : ¬ 0 < (BitVec.ofNat 64 0).toInt)] at ret
      exact .inl ret.2.2.2.1
    · have count := positiveCount ret rfl (Nat.pos_of_ne_zero nz) req a.source.small input.positive
      have nonzero : 0<(word a.caller.args 2).toNat := by
        have positive := input.positive; bv_omega
      rw [opened] at avail
      exact .inr ⟨n,Nat.pos_of_ne_zero nz,req,avail,count,by rw [count]; omega,count ▸ Nat.min_le_right ..⟩

theorem Post.count {a o rs} (p : Post a o rs) (r : Ready a) :
    (word o.values 0=0) ∨ ∃ n, 0<n ∧ n≤requested a.caller ∧ n≤a.size-a.source.file.file.openFile.offset ∧
      (word o.values 0).toNat=min n (word a.caller.args 2).toNat ∧
      0<(word o.values 0).toNat ∧ (word o.values 0).toNat≤(word a.caller.args 2).toNat :=
  PostFrom.count p r.input

theorem timerPostCount {a o rs} (p : timerSpec.post a o rs) (r : TimerReady a) :
    (word o.values 0=0) ∨ ∃ n, 0<n ∧ n≤requested a.caller ∧ n≤a.size-a.source.file.file.openFile.offset ∧
      (word o.values 0).toNat=min n (word a.caller.args 2).toNat ∧
      0<(word o.values 0).toNat ∧ (word o.values 0).toNat≤(word a.caller.args 2).toNat := by
  obtain ⟨_, nominal, _, core, _, same⟩ := p
  have values := congrArg (fun out : CFG.Output Value KernelData Reg.count => out.values) same
  change o.values = nominal.values at values
  rw [values]
  exact core.count r.input

theorem timerPostReturns {a o rs} (p : timerSpec.post a o rs) :
    a.caller.Returns o ∧ o.values[22] = a.caller.args[22] := by
  obtain ⟨_, nominal, _, core, _, same⟩ := p
  rw [same]
  exact ⟨core.1, core.2.1⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
