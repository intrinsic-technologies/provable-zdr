import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.Buffered
import ProvableZdr.Llama2c.ChatLoop.PositionStep

namespace ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.ChatLoop Llama2c.Calls Public Output Musl.Fmt
open Parts.Chat
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem memByte_afterTimers_ps {m k : KernelData} (el : TimersExpired m k) (x : Ptr) :
    memByte k x = memByte m x := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem fs_afterTimers_ps {m k : KernelData} (el : TimersExpired m k) :
    k.fileSystem = m.fileSystem := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem fs_afterPhase_ps {m k tid} (ph : PhaseChanged m k tid) :
    k.fileSystem = m.fileSystem := by
  obtain ⟨_, _, _, _, _, rfl⟩ := ph; rfl

theorem taskEntry_of_kept_ps {m k : KernelData} {W : List Range} {tid : Tid}
    (fr : KeptBytes m k W) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_, eq⟩ := fr.eq
  exact h.of_tasks (by rw [eq]) (by rw [eq])

theorem taskEntry_afterTimers_ps {m k : KernelData} {tid : Tid}
    (el : TimersExpired m k) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid :=
  h.of_tasks el.memory.2.2.1 el.memory.2.2.2

theorem firstProbeRoom_withEpoch_ps {c l sp e1 e2}
    (h : FirstProbe.Room ⟨c, l, sp, e1⟩) (hTim : VisitTimers e2 c.mem) :
    FirstProbe.Room ⟨c, l, sp, e2⟩ :=
  ⟨h.file, h.access, h.kernel, hTim, h.ret, h.spill, h.apart,
    fun before m io inner ch => h.child before m ⟨io.current, io.entered, io.resumed⟩ inner ch⟩

theorem pipeSpent_eq_of_highWrites_ps {l m k W}
    (inj : AllInjective m) (fr : KeptBytes m k W)
    (hHigh : ∀ w ∈ W, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) :
    Loop.pipeSpent l k = Loop.pipeSpent l m := by
  obtain ⟨_, eq⟩ := fr.eq
  have hLoad {p : Ptr} {off : Nat} (hp : p.toNat + off + 8 ≤ 0x419000) (hA : (p + BitVec.ofNat 64 off).toNat = p.toNat + off) :
      field k p off 64 = field m p off 64 := by
    have hULim : 0x419000 ≤ Memory.userLimit := by decide
    apply fr.load (by change (p + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit; omega)
    intro w hw
    have hHw := hHigh w hw
    exact inj.apart (by change (p + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit; omega) hHw.2
      (.inl (by dsimp only; omega))
  have o40 : field k stdout 40 64 = field m stdout 40 64 := hLoad (by decide) (by decide)
  have o56 : field k stdout 56 64 = field m stdout 56 64 := hLoad (by decide) (by decide)
  have e40 : field k stderr 40 64 = field m stderr 40 64 := hLoad (by decide) (by decide)
  have e56 : field k stderr 56 64 = field m stderr 56 64 := hLoad (by decide) (by decide)
  change (Spec.Llama2c.pipeBytes { l.initial with external := k } l.ports.sink).length +
    Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
    (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
    Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
  have hPipes : k.pipes = m.pipes := by rw [eq]
  simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipes, Musl.Stdio.pending, o40, o56, e40, e56]

theorem taskAlone_afterPhase_ps {m k : KernelData} {tid : Tid}
    (hPh : PhaseChanged m k tid) (hAl : TaskAlone m tid) : TaskAlone k tid := by
  obtain ⟨_, _, _, _, _, hEq⟩ := hPh
  intro u' tk' hu'
  rw [hEq] at hu'
  by_cases he : u' = tid
  · exact he
  · rw [task?_setTask, ite_eq_right (Ne.symm he)] at hu'; exact hAl u' tk' hu'

theorem pipeWrite_task_space_fs_ps {c : Call} {l : Launch} {sp : AddressSpace} {o rs}
    (task : CallsTaskEntry c.mem l.tid)
    (hPost : PipeWrite.pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o rs) :
    CallsTaskEntry o.store l.tid ∧ o.store.currentSpace? = c.mem.currentSpace? ∧
    o.store.fileSystem = c.mem.fileSystem ∧
    o.store.currentProcess? = c.mem.currentProcess? := by
  obtain ⟨_, _, _, k, resumed, _, mid, _, wPost, _, _, elapsed, _⟩ := hPost
  obtain ⟨prior, hExpPre, hPhPre⟩ := wPost.entered
  have curPrior := hPhPre.current.symm.trans wPost.current
  have curKernel := wPost.effect.memory.1.trans wPost.current
  obtain ⟨_, eqP⟩ := (WriteRequest.frame c).eq
  obtain ⟨_, eqR⟩ := wPost.returned.frame.eq
  have taskPrep : CallsTaskEntry (WriteRequest.prepared c) l.tid := taskEntry_of_kept_ps (WriteRequest.frame c) task
  have taskPrior : CallsTaskEntry prior l.tid := taskEntry_afterTimers_ps hExpPre taskPrep
  have hAlBef := taskAlone_afterPhase_ps hPhPre taskPrior.alone
  have hAlK : TaskAlone k l.tid := fun u' tk' hu' => by
    change k.tasks.get? u' = some tk' at hu'; rw [wPost.effect.memory.2.1] at hu'; exact hAlBef u' tk' hu'
  have hAlRes : TaskAlone resumed l.tid := taskAlone_afterPhase_ps wPost.phase hAlK
  have hCurM : mid.store.current = some l.tid := by rw [eqR]; exact wPost.phase.current.trans curKernel
  have hAlM : TaskAlone mid.store l.tid := fun u' tk' hu' => by rw [eqR] at hu'; exact hAlRes u' tk' hu'
  have spMid : mid.store.currentSpace? = c.mem.currentSpace? := by
    have hs : resumed.currentSpace? = (WriteRequest.prepared c).currentSpace? :=
      (wPost.phase.memory curKernel).1.trans
        (wPost.effect.memory.2.2.2.2.2.2.trans ((hPhPre.memory curPrior).1.trans hExpPre.memory.1))
    have spPrep : (WriteRequest.prepared c).currentSpace? = c.mem.currentSpace? := by rw [eqP]; rfl
    have spM : mid.store.currentSpace? = resumed.currentSpace? := by rw [eqR]; rfl
    exact spM.trans (hs.trans spPrep)
  have fsMid : mid.store.fileSystem = c.mem.fileSystem := by
    have hEff : ∀ {k id bs rw n}, PipeWrite.Effect k id bs rw n → n.fileSystem = k.fileSystem := by
      intro _ _ _ _ _ e; cases e <;> rfl
    have h1 : mid.store.fileSystem = resumed.fileSystem := by rw [eqR]
    have h2 : resumed.fileSystem = (WriteRequest.prepared c).fileSystem :=
      (fs_afterPhase_ps wPost.phase).trans ((hEff wPost.effect).trans ((fs_afterPhase_ps hPhPre).trans (fs_afterTimers_ps hExpPre)))
    have h3 : (WriteRequest.prepared c).fileSystem = c.mem.fileSystem := by rw [eqP]
    exact h1.trans (h2.trans h3)
  have procMid : mid.store.currentProcess? = c.mem.currentProcess? :=
    (currentProcess_of_kept_pw wPost.returned.frame).trans
      ((currentProcess_afterPhase_pw wPost.phase).trans
        ((currentProcess_afterPipeWriteEffect_pw wPost.effect).trans
          ((currentProcess_afterPhase_pw hPhPre).trans
            ((currentProcess_afterTimers_pw hExpPre).trans (currentProcess_of_kept_pw (WriteRequest.frame c))))))
  exact ⟨taskEntry_afterTimers_ps elapsed ⟨hCurM, hAlM⟩,
    elapsed.memory.1.trans spMid, (fs_afterTimers_ps elapsed).trans fsMid,
    (currentProcess_afterTimers_pw elapsed).trans procMid⟩

theorem firstProbe_task_space_fs_ps {a : FirstProbe.Context} {o rs}
    (task : CallsTaskEntry a.caller.mem a.launch.tid)
    (hPost : FirstProbe.spec.post a o rs) :
    CallsTaskEntry o.store a.launch.tid ∧ o.store.currentSpace? = a.caller.mem.currentSpace? ∧
    o.store.fileSystem = a.caller.mem.fileSystem ∧
    o.store.currentProcess? = a.caller.mem.currentProcess? := by
  obtain ⟨_, _, _, m, inner, mid, _, _, _, _, io, child, wPost, _, lastExp, _, _⟩ := hPost
  have instFr := StdoutWrite.installedFrame a.caller
  have chFr := StdoutWrite.childFrame a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m
  obtain ⟨prior, hExp1, hPh1⟩ := io.entered
  have phMem := (hPh1.trans io.resumed).memory (hPh1.current.symm.trans io.current)
  have taskInst := taskEntry_of_kept_ps instFr task
  have taskPrior := taskEntry_afterTimers_ps hExp1 taskInst
  have taskM : CallsTaskEntry m a.launch.tid :=
    ⟨io.resumed.current.trans io.current, taskAlone_afterPhase_ps io.resumed (taskAlone_afterPhase_ps hPh1 taskPrior.alone)⟩
  have taskInner : CallsTaskEntry inner.mem a.launch.tid :=
    child.memory.symm ▸ taskEntry_of_kept_ps chFr taskM
  obtain ⟨tMid, spMid, fsMid, procMid⟩ := pipeWrite_task_space_fs_ps taskInner wPost
  have spInst : (StdoutWrite.installed a.caller).currentSpace? = a.caller.mem.currentSpace? := by
    obtain ⟨_, eq⟩ := instFr.eq; rw [eq]; rfl
  have spChild : (StdoutWrite.childStore a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m).currentSpace? = m.currentSpace? := by
    obtain ⟨_, eq⟩ := chFr.eq; rw [eq]; rfl
  have spInner : inner.mem.currentSpace? = a.caller.mem.currentSpace? := by
    rw [child.memory]; exact spChild.trans (phMem.1.trans (hExp1.memory.1.trans spInst))
  have fsInner : inner.mem.fileSystem = a.caller.mem.fileSystem := by
    have fsI : (StdoutWrite.installed a.caller).fileSystem = a.caller.mem.fileSystem := by obtain ⟨_, eq⟩ := instFr.eq; rw [eq]
    have fsC : (StdoutWrite.childStore a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m).fileSystem = m.fileSystem := by obtain ⟨_, eq⟩ := chFr.eq; rw [eq]
    rw [child.memory]; exact fsC.trans ((fs_afterPhase_ps io.resumed).trans ((fs_afterPhase_ps hPh1).trans ((fs_afterTimers_ps hExp1).trans fsI)))
  have procInner : inner.mem.currentProcess? = a.caller.mem.currentProcess? := by
    rw [child.memory]
    exact (currentProcess_of_kept_pw chFr).trans
      ((currentProcess_afterPhase_pw io.resumed).trans
        ((currentProcess_afterPhase_pw hPh1).trans
          ((currentProcess_afterTimers_pw hExp1).trans (currentProcess_of_kept_pw instFr))))
  exact ⟨taskEntry_afterTimers_ps lastExp tMid, lastExp.memory.1.trans (spMid.trans spInner),
    (fs_afterTimers_ps lastExp).trans (fsMid.trans fsInner),
    (currentProcess_afterTimers_pw lastExp).trans (procMid.trans procInner)⟩

theorem writeRequest_footprint_bound_ps {l entry} {c0 : Call} {d0 bound : Nat}
    (p0 : ChatPersistent l entry c0.mem)
    (hBound : bound ≤ d0) (hd0' : d0 + 144 ≤ 32712)
    (hRsp0 : c0.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d0)
    (hFile0 : word c0.args 7 = stdout) (hFs0 : word c0.args 53 = 0x418078) :
    ∀ rr ∈ WriteRequest.footprint c0, rr.1.toNat + rr.2 ≤ (mainBase entry + 968).toNat - bound := by
  have hLow := p0.window.low; have hHi := p0.window.high; have hSb := p0.layout.stackBase
  have rsp0Nat : c0.rsp.toNat = (mainBase entry + 968).toNat - d0 := by
    rw [hRsp0]; exact p0.window.at_ (by omega)
  have w0 : Llama2c.Calls.Window c0.mem c0.rsp 144 8 :=
    hRsp0 ▸ subWindow_ps p0.window (k := d0) (b := 144) (a := 8) (by omega) (by omega)
  intro rr hrr
  unfold WriteRequest.footprint at hrr
  rcases List.mem_append.mp hrr with h1 | hFileR
  · rcases List.mem_append.mp h1 with hSpill | hErr
    · unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hSpill
      simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hSpill
      obtain ⟨⟨k, _⟩, hk, rfl⟩ := hSpill
      have hk1 : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
      have ilt := k.isLt; have sNat : (StackWords.slot c0 k).toNat = c0.rsp.toNat - 8 * k.val := w0.at_ (by omega)
      dsimp only; omega
    · unfold WriteRequest.errnoRanges at hErr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hErr
      have a112 : (WriteRequest.linkSlot c0).toNat = c0.rsp.toNat - 112 := by
        have hEq : WriteRequest.linkSlot c0 = c0.rsp - BitVec.ofNat 64 112 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 112) (by decide)
      have a128 : (WriteRequest.linkSlot c0 - 16).toNat = c0.rsp.toNat - 128 := by
        have hEq : WriteRequest.linkSlot c0 - 16 = c0.rsp - BitVec.ofNat 64 128 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 128) (by decide)
      have a144 : (WriteRequest.linkSlot c0 - 32).toNat = c0.rsp.toNat - 144 := by
        have hEq : WriteRequest.linkSlot c0 - 32 = c0.rsp - BitVec.ofNat 64 144 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 144) (by decide)
      rcases hErr with rfl | rfl | rfl | rfl
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · have errnoEq : Musl.errnoSlot (WriteRequest.prepared c0) (word c0.args 53) = 0x4180ac := by
          have prepFr := WriteRequest.frame c0
          have selfEq : memLoad (WriteRequest.prepared c0) 0x418078 64 = 0x418078 := by
            have eqL : memLoad (WriteRequest.prepared c0) 0x418078 64 = memLoad c0.mem 0x418078 64 := by
              apply prepFr.load_disj p0.window.injective (by decide)
              intro u hu
              unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hu
              simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              obtain ⟨⟨k, _⟩, hk, rfl⟩ := hu
              have hk1 : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
              have ilt := k.isLt; have sNat : (StackWords.slot c0 k).toNat = c0.rsp.toNat - 8 * k.val := w0.at_ (by omega)
              have h8078 : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000 := by decide
              exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
            exact eqL.trans p0.errno.2.1
          unfold Musl.errnoSlot; rw [hFs0, selfEq]; decide
        rw [errnoEq]
        have h80ac : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
        dsimp only; omega
  · obtain rfl := List.mem_singleton.mp hFileR; rw [WriteRequest.file, hFile0]
    have hOut232 : stdout.toNat + 232 ≤ 0x419000 := by decide
    dsimp only; omega

theorem writeRequest_precise_apart_readCursors_ps {l entry} {c0 : Call} {d0 : Nat}
    (p0 : ChatPersistent l entry c0.mem)
    (hd0' : d0 + 144 ≤ 32712)
    (hRsp0 : c0.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d0)
    (hFile0 : word c0.args 7 = stdout) (hFs0 : word c0.args 53 = 0x418078)
    {off : Nat} (hoff : off ∈ ([8, 16] : List Nat)) :
    ∀ rr ∈ WriteRequest.preciseWrites c0, Apart c0.mem (stdout + BitVec.ofNat 64 off) 8 rr.1 rr.2 := by
  have hLow := p0.window.low; have hHi := p0.window.high; have hSb := p0.layout.stackBase
  have rsp0Nat : c0.rsp.toNat = (mainBase entry + 968).toNat - d0 := by
    rw [hRsp0]; exact p0.window.at_ (by omega)
  have w0 : Llama2c.Calls.Window c0.mem c0.rsp 144 8 :=
    hRsp0 ▸ subWindow_ps p0.window (k := d0) (b := 144) (a := 8) (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  have hCurLo : (stdout + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases hoff with rfl | rfl <;> decide
  have hCurULim : (stdout + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := Nat.le_trans hCurLo (by decide)
  intro rr hrr
  unfold WriteRequest.preciseWrites at hrr
  rcases List.mem_append.mp hrr with h1 | hFileW
  · rcases List.mem_append.mp h1 with hSpill | hErr
    · unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hSpill
      simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hSpill
      obtain ⟨⟨k, _⟩, hk, rfl⟩ := hSpill
      have hk1 : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
      have ilt := k.isLt; have sNat : (StackWords.slot c0 k).toNat = c0.rsp.toNat - 8 * k.val := w0.at_ (by omega)
      exact p0.window.injective.apart hCurULim (by dsimp only; omega) (.inl (by dsimp only; omega))
    · unfold WriteRequest.errnoRanges at hErr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hErr
      have a112 : (WriteRequest.linkSlot c0).toNat = c0.rsp.toNat - 112 := by
        have hEq : WriteRequest.linkSlot c0 = c0.rsp - BitVec.ofNat 64 112 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 112) (by decide)
      have a128 : (WriteRequest.linkSlot c0 - 16).toNat = c0.rsp.toNat - 128 := by
        have hEq : WriteRequest.linkSlot c0 - 16 = c0.rsp - BitVec.ofNat 64 128 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 128) (by decide)
      have a144 : (WriteRequest.linkSlot c0 - 32).toNat = c0.rsp.toNat - 144 := by
        have hEq : WriteRequest.linkSlot c0 - 32 = c0.rsp - BitVec.ofNat 64 144 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 144) (by decide)
      rcases hErr with rfl | rfl | rfl | rfl
      · exact p0.window.injective.apart hCurULim (by dsimp only; omega) (.inl (by dsimp only; omega))
      · exact p0.window.injective.apart hCurULim (by dsimp only; omega) (.inl (by dsimp only; omega))
      · exact p0.window.injective.apart hCurULim (by dsimp only; omega) (.inl (by dsimp only; omega))
      · have errnoEq : Musl.errnoSlot (WriteRequest.prepared c0) (word c0.args 53) = 0x4180ac := by
          have prepFr := WriteRequest.frame c0
          have selfEq : memLoad (WriteRequest.prepared c0) 0x418078 64 = 0x418078 := by
            have eqL : memLoad (WriteRequest.prepared c0) 0x418078 64 = memLoad c0.mem 0x418078 64 := by
              apply prepFr.load_disj p0.window.injective (by decide)
              intro u hu
              unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hu
              simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              obtain ⟨⟨k, _⟩, hk, rfl⟩ := hu
              have hk1 : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
              have ilt := k.isLt; have sNat : (StackWords.slot c0 k).toNat = c0.rsp.toNat - 8 * k.val := w0.at_ (by omega)
              have h8078 : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000 := by decide
              exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
            exact eqL.trans p0.errno.2.1
          unfold Musl.errnoSlot; rw [hFs0, selfEq]; decide
        rw [errnoEq]
        exact p0.window.injective.apart hCurULim (by decide) (.inl (by rcases hoff with rfl | rfl <;> decide))
  · unfold WriteRequest.fileWrites at hFileW
    rw [WriteRequest.file, hFile0] at hFileW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFileW
    rcases hFileW with rfl | rfl | rfl
    · exact p0.window.injective.apart hCurULim (by decide) (.inr (by rcases hoff with rfl | rfl <;> decide))
    · exact p0.window.injective.apart hCurULim (by decide) (.inl (by rcases hoff with rfl | rfl <;> decide))
    · exact p0.window.injective.apart hCurULim (by decide) (.inl (by rcases hoff with rfl | rfl <;> decide))


end ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
