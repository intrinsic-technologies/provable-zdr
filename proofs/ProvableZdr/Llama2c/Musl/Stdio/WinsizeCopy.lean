import ProvableZdr.Llama2c.Musl.Stdio.WinsizeAnswers
import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.Musl.Stdio.Winsize
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Ioctl.Winsize

structure Buffer (k : KernelData) (sp : AddressSpace) (p : BitVec 64) : Prop where
  selected : k.currentSpace?=some sp
  low : p.toNat+8≤AddressSpace.userAddressLimit
  access : AccessOk k .write p.toNat 8
  anonymous : NoFilePages sp p.toNat 8
  codeApart : CodeApart k Img.code sp p.toNat 8

/-- A hung-up terminal writes no bytes. A reported size copies exactly the
prefix of the eight encoded bytes selected by the handler, even on EFAULT. -/
inductive Effect (k : KernelData) (sp : AddressSpace) (p : BitVec 64) : BitVec 64 → KernelData → Prop where
  | hungUp : Effect k sp p Errno.EIO.result k
  | reported (size : Size) (n : Nat) (b : BackingStore) (bound : n≤8)
      (copied : sp.writeBytes k.backing p.toNat (size.encode.take n)=some b) :
      Effect k sp p (if n=8 then 0 else Errno.EFAULT.result) {k with backing:=b}

private theorem okBind {α β : Type} (a : α) (f : α → Except Stop β) : (Except.ok a >>= f)=f a := rfl

private theorem copy {k sp p} (h : Buffer k sp p) (size : Size) (n : Nat) (answers : List Answer)
    {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo} :
    let m := writeUserBytesWithCount p size.encode n true
    (∃ e, NotGrowth e ∧ m.run ⟨k,answers,[],growths,cpu⟩=.error (.input e)) ∨
    ∃ copied out rest, Effect k sp p (if copied then 0 else Errno.EFAULT.result) out ∧
      m.run ⟨k,answers,[],growths,cpu⟩=.ok (copied,⟨out,rest,[],growths,cpu⟩) := by
  have sz := encodedLength size
  have bound := h.low
  have taskBound : AddressSpace.userAddressLimit≤LinuxUser.Syscalls.Memory.Range.taskSize := by decide
  have start : p.toNat≤LinuxUser.Syscalls.Memory.Range.taskSize := by omega
  have inside : ¬LinuxUser.Syscalls.Memory.Range.taskSize<p.toNat := by omega
  have range : AddressSpace.isUserRange p.toNat 8=true := by
    simp [AddressSpace.isUserRange]; omega
  have enough : min 8 (LinuxUser.Syscalls.Memory.Range.taskSize-p.toNat)=8 := Nat.min_eq_left (by omega)
  have checked := checkUserAccess_run_of_ok (growths:=growths) (cpu:=cpu) k .write p.toNat 8 answers h.access
  dsimp only
  simp only [writeUserBytesWithCount,writeUserBytesEnd,sz,start,inside,range,enough,decide_true,decide_false,Bool.true_and,
    Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte,StateT.run_bind,checked,okBind,
    StateT.run_get,pure_bind,getAddressSpace,h.selected,StateT.run_pure]
  by_cases hn : 8<n
  · exact .inl ⟨.invalid,fun _ _ _ _ => nofun,by simp [hn] <;> rfl⟩
  · have part : (size.encode.take n).length≤8 := Nat.le_trans (List.length_take_le ..) (by omega)
    obtain ⟨task,ht⟩ : ∃ task, k.currentTask?=some task := by
      cases found : k.currentTask? with
      | none => have sel := h.selected; simp [KernelData.currentSpace?,found] at sel
      | some t => exact ⟨_,rfl⟩
    have hs : k.space? task.space=some sp := by simpa only [KernelData.currentSpace?,ht,Option.bind_some] using h.selected
    have copied := copyToUser_of_noFile (bytes:=size.encode.take n) ht hs (h.anonymous.sub (Nat.le_refl _) (by omega))
    cases store : sp.writeBytes k.backing p.toNat (size.encode.take n) with
    | none =>
      exact .inl ⟨.invalid,fun _ _ _ _ => nofun,by simp [hn,copied,store] <;> rfl⟩
    | some b =>
      let reachable := sp.accessiblePrefix k.backing .write p.toNat 8
      rcases shortFault n reachable ⟨k,answers,[],growths,cpu⟩ with ⟨e,ng,bad⟩|⟨u,rest,short⟩
      · exact .inl ⟨e,ng,by simp only [hn,↓reduceIte,copied,store,Option.map_some,StateT.run_bind,bad,reachable] <;> rfl⟩
      · cases u
        dsimp only [reachable] at short
        refine .inr ⟨decide (n=8),{k with backing:=b},rest,?_,?_⟩
        · simpa using Effect.reported (k:=k) (sp:=sp) (p:=p) size n b (by omega) store
        · simp only [hn,↓reduceIte,copied,store,Option.map_some,StateT.run_bind,short,okBind]
          by_cases e8 : n=8
          · subst e8; rfl
          · have ne : (n==8)=false := by simpa using e8
            simp only [ne,Bool.false_eq_true,↓reduceIte,e8,decide_false]
            split <;> rfl

theorem handler {k sp p} (h : Buffer k sp p) (answers : List Answer) {growths cpu} :
    (∃ e, NotGrowth e ∧ (Ioctl.Winsize.execute p).run ⟨k,answers,[],growths,cpu⟩=.error (.input e)) ∨
    ∃ raw out rest, Effect k sp p raw out ∧ (Ioctl.Winsize.execute p).run ⟨k,answers,[],growths,cpu⟩=
      .ok (raw,⟨out,rest,[],growths,cpu⟩) := by
  rcases choices ⟨k,answers,[],growths,cpu⟩ with ⟨err,ng,bad⟩|⟨choice,rest,good⟩
  · exact .inl ⟨err,ng,by rw [Ioctl.Winsize.execute,StateT.run_bind,bad] <;> rfl⟩
  · cases choice with
    | hungUp => exact .inr ⟨_,k,rest,.hungUp,by rw [Ioctl.Winsize.execute,StateT.run_bind,good] <;> rfl⟩
    | reported size n =>
      rcases copy (growths:=growths) (cpu:=cpu) h size n rest with ⟨err,ng,bad⟩|⟨done_,out,left,e,ok⟩
      · exact .inl ⟨err,ng,by simp only [Ioctl.Winsize.execute,StateT.run_bind,good,okBind,bad] <;> rfl⟩
      · exact .inr ⟨_,out,left,e,by simp only [Ioctl.Winsize.execute,StateT.run_bind,good,okBind,ok] <;> rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio.Winsize
