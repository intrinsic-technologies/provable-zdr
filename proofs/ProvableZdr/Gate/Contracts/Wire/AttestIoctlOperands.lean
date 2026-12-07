import ProvableZdr.Gate.Contracts.Wire.AttestEncoderSpan
import ProvableZdr.Gate.Contracts.CallSetup.EffectRows

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs CryptoBridge X86 X86Proofs X86.UserProcess X86Proofs.Lift

local macro "effect_4000e0 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_4000e0.fn,Img.place_f_4000e0⟩,$blk,$idx,($body Img.place_f_4000e0)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

private noncomputable def row402eec : GateEffectSite :=
  phase_effect 0x402eec, [0x48,0x8d,0xb4,0x24,0x80,0x00,0x00,0x00], 8, 90, 1081, Img.Fn.f_4011a0.b90, 9,
    (fun t p => StepEffectAt.of_model (lea_r64_effect_step 0x402eec 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (lea_r64_effect_exact 0x402eec 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) t p)

private noncomputable def row402ef4 : GateEffectSite :=
  phase_effect 0x402ef4, [0x48,0x8b,0xbc,0x24,0xc8,0x00,0x00,0x00], 8, 90, 1082, Img.Fn.f_4011a0.b90, 11,
    (fun t p => StepEffectAt.of_models (fun _ => mov_r64_m64_effect_step_data 0x402ef4 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xc8)) (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => mov_r64_m64_effect_exact_data 0x402ef4 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xc8)) (by decide) (by decide) (by decide)) t p)

private noncomputable def row402efc : GateEffectSite :=
  phase_effect 0x402efc, [0xe8,0xdf,0xd1,0xff,0xff], 5, 90, 1083, Img.Fn.f_4011a0.b90, 13,
    (fun t p => StepEffectAt.of_models (fun eq => call_rel32_effect_step_data 0x402efc 0xffffd1df (eq ▸ (by decide +kernel))) t p),
    (fun t p => StepExactAt.of_models (fun eq => call_rel32_effect_exact_data 0x402efc 0xffffd1df (eq ▸ (by decide +kernel))) t p)

private noncomputable def row4000e0 : GateEffectSite :=
  effect_4000e0 0x4000e0, [0x48,0x89,0xf2], 3, 0, 0, Img.Fn.f_4000e0.b0, 1,
    (fun t p => StepEffectAt.of_model (mov_r64_r64_effect_step 0x4000e0 0x48 0xf2 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (mov_r64_r64_effect_exact 0x4000e0 0x48 0xf2 (by decide) (by decide)) t p)

private noncomputable def row4000e3 : GateEffectSite :=
  effect_4000e0 0x4000e3, [0xbe,0x00,0x0a,0x20,0xc0], 5, 0, 1, Img.Fn.f_4000e0.b0, 3,
    (fun t p => StepEffectAt.of_model (mov_r32_imm32_effect_step 0x4000e3 0xbe (by decide) 0xc0200a00) t p),
    (fun t p => StepExactAt.of_model (mov_r32_imm32_effect_exact 0x4000e3 0xbe (by decide) 0xc0200a00) t p)

private noncomputable def row4000e8 : GateEffectSite :=
  effect_4000e0 0x4000e8, [0x45,0x31,0xd2], 3, 0, 2, Img.Fn.f_4000e0.b0, 5,
    (fun t p => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x4000e8 0x45 0xd2 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x4000e8 0x45 0xd2 (by decide) (by decide)) t p)

private noncomputable def row4000eb : GateEffectSite :=
  effect_4000e0 0x4000eb, [0x45,0x31,0xc0], 3, 0, 3, Img.Fn.f_4000e0.b0, 7,
    (fun t p => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x4000eb 0x45 0xc0 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x4000eb 0x45 0xc0 (by decide) (by decide)) t p)

private noncomputable def row4000ee : GateEffectSite :=
  effect_4000e0 0x4000ee, [0x45,0x31,0xc9], 3, 0, 4, Img.Fn.f_4000e0.b0, 9,
    (fun t p => StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x4000ee 0x45 0xc9 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x4000ee 0x45 0xc9 (by decide) (by decide)) t p)

private noncomputable def row4000f1 : GateEffectSite :=
  effect_4000e0 0x4000f1, [0xb8,0x10,0x00,0x00,0x00], 5, 0, 5, Img.Fn.f_4000e0.b0, 11,
    (fun t p => StepEffectAt.of_model (mov_r32_imm32_effect_step 0x4000f1 0xb8 (by decide) 16) t p),
    (fun t p => StepExactAt.of_model (mov_r32_imm32_effect_exact 0x4000f1 0xb8 (by decide) 16) t p)

private noncomputable def row (n : Fin 9) : GateEffectSite :=
  match n with
  | 0 => row402eec
  | 1 => row402ef4
  | 2 => row402efc
  | 3 => row4000e0
  | 4 => row4000e3
  | 5 => row4000e8
  | 6 => row4000eb
  | 7 => row4000ee
  | 8 => row4000f1

private def pcAt : Nat → BitVec 64
  | 0 => 0x402eec
  | 1 => 0x402ef4
  | 2 => 0x402efc
  | 3 => 0x4000e0
  | 4 => 0x4000e3
  | 5 => 0x4000e8
  | 6 => 0x4000eb
  | 7 => 0x4000ee
  | 8 => 0x4000f1
  | _ => 0x4000f6

private def operands (fd : BitVec 64) : Nat → KernelState → Prop
  | 0, s => memLoad s.external 0x447a98 64 = fd
  | 1, s => memLoad s.external 0x447a98 64 = fd ∧ s.regValue .rsi = 0x447a50
  | 2, s | 3, s => s.regValue .rdi = fd ∧ s.regValue .rsi = 0x447a50
  | 4, s => s.regValue .rdi = fd ∧ s.regValue .rdx = 0x447a50
  | _, s => s.regValue .rdi = fd ∧ s.regValue .rdx = 0x447a50 ∧ s.regValue .rsi = 0xc0200a00

private theorem placed : ∀ n : Fin 9, (row n).pc = pcAt n.val ∧
    ∀ s, ((row n).effect s).rip = pcAt (n.val+1) := by
  repeat' (refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩; · exact ⟨rfl,fun _ => rfl⟩)
  exact fun n => Fin.elim0 n

private theorem transition : ∀ n : Fin 9, ∀ (fd : BitVec 64) (s u : KernelState) (i : StepInputs),
    ((row n).effect (attemptState s i.bits)).Holds s u →
    (n.val < 2 → s.regValue .rsp = 0x4479d0) → (n.val = 0 → u.external = s.external) →
    operands fd n.val s → operands fd (n.val+1) u := by
  refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
  · intro fd s u i holds sp ext old
    refine ⟨(congrArg (fun k : KernelData => memLoad k 0x447a98 64) (ext rfl)).trans old,?_⟩
    have pointer : u.regValue .rsi = s.regValue .rsp + 0x80 := holds.writes
    rw [pointer,sp (by decide)]; rfl
  refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
  · intro fd s u i holds sp ext old
    refine ⟨?_,(show u.regValue .rsi = s.regValue .rsi from holds.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans old.2⟩
    have load : u.regValue .rdi = memLoad s.external (s.regValue .rsp + 0xc8) 64 := holds.writes
    rw [load,sp (by decide)]; exact old.1
  refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
  · intro fd s u i holds sp ext old
    exact ⟨(show u.regValue .rdi = s.regValue .rdi from holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans old.1,(show u.regValue .rsi = s.regValue .rsi from holds.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans old.2⟩
  refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
  · intro fd s u i holds sp ext old
    exact ⟨(show u.regValue .rdi = s.regValue .rdi from holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans old.1, (show u.regValue .rdx = s.regValue .rsi from holds.writes).trans old.2⟩
  refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
  · intro fd s u i holds sp ext old
    exact ⟨(show u.regValue .rdi = s.regValue .rdi from holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans old.1,(show u.regValue .rdx = s.regValue .rdx from holds.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans old.2,holds.writes⟩
  refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
  · intro fd s u i holds sp ext old
    exact ⟨(show u.regValue .rdi = s.regValue .rdi from holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans old.1,(show u.regValue .rdx = s.regValue .rdx from holds.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans old.2.1,(show u.regValue .rsi = s.regValue .rsi from holds.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans old.2.2⟩
  refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
  · intro fd s u i holds sp ext old
    exact ⟨(show u.regValue .rdi = s.regValue .rdi from holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans old.1,(show u.regValue .rdx = s.regValue .rdx from holds.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans old.2.1,(show u.regValue .rsi = s.regValue .rsi from holds.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans old.2.2⟩
  refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
  · intro fd s u i holds sp ext old
    exact ⟨(show u.regValue .rdi = s.regValue .rdi from holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans old.1,(show u.regValue .rdx = s.regValue .rdx from holds.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans old.2.1,(show u.regValue .rsi = s.regValue .rsi from holds.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans old.2.2⟩
  refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
  · intro fd s u i holds sp ext old
    exact ⟨(show u.regValue .rdi = s.regValue .rdi from holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans old.1,(show u.regValue .rdx = s.regValue .rdx from holds.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans old.2.1,(show u.regValue .rsi = s.regValue .rsi from holds.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans old.2.2⟩
  exact fun n => Fin.elim0 n

private theorem external_load {s u : KernelState} (view : SameProcessView s u) :
    memLoad u.external 0x447a98 64 = memLoad s.external 0x447a98 64 := by
  have sameTask : u.external.task? = s.external.task? := by funext t; simp [KernelData.task?,view.tasks]
  have sameSpace : u.external.currentSpace? = s.external.currentSpace? := by
    simp only [KernelData.currentSpace?,KernelData.currentTask?,KernelData.space?,view.current,sameTask,view.spaces]
  apply memLoad_congr
  intro i hi
  simp only [memByte,X86.Machine.PhysicalMemory.read,Machine.Platform.readByte,sameSpace,view.backing]

private theorem nonrun_operands {s u} (view : SameProcessView s u) (fd : BitVec 64) :
    ∀ n : Fin 10, operands fd n.val s → operands fd n.val u := by
  have reg (r) : u.regValue r = s.regValue r := (congrArg (fun k : KernelState => k.regValue r) view.cpu).trans rfl
  repeat' (refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩; · simpa only [Fin.val_zero,Fin.val_succ,operands,external_load view,reg] using (fun h => h))
  exact fun n => Fin.elim0 n

private theorem wrapper_stores {h s i} (m : Control.MachineControl h s) (active : Control.selected s)
    (j : Fin 9) (pos : s.RIP = (row j).pc) (x : Nat × UInt8) (atStore : x ∈ pid1Stores s i) :
    x.1 < 0x4479d0 := by
  unfold pid1Stores at atStore
  rw [pos,(row j).placed] at atStore
  change x ∈ (writesAt (row j).pc (attemptState s i.bits) (row j).loc.body).flatMap writeBytes at atStore
  rw [(row j).emits] at atStore
  have writes : ∀ n : Fin 9, ∀ (t : KernelState), n.val ≠ 2 → ((row n).effect t).writes.flatMap writeBytes = [] := by
    repeat' (refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩; · first | exact fun _ _ => rfl | exact fun _ bad => (bad rfl).elim)
    exact fun n => Fin.elim0 n
  by_cases call : j.val = 2
  · obtain rfl : j = 2 := Fin.ext call
    have ip : s.RIP = 0x402efc := pos
    have stack := m.dispatcher.stack _ (Control.activeContext active.1 active.2)
      (.inl (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [ip]; decide))
    have sp : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp stack
    change x ∈ writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64),_⟩ at atStore
    simp only [writeBytes,List.mem_map,List.mem_range] at atStore
    obtain ⟨k,hk,rfl⟩ := atStore
    change (s.regValue .rsp - 8 + BitVec.ofNat 64 k).toNat < 0x4479d0
    rw [sp]
    exact (by decide : ∀ n : Fin 8, ((0x4479d0 : BitVec 64) - 8 + BitVec.ofNat 64 n.val).toNat < 0x4479d0) ⟨k,hk⟩
  · rw [writes j _ call] at atStore
    contradiction

private theorem follow {s steps t} (path : DispatcherPath s steps t) (solo : Solo pid1 s)
    (h : List Edge) {w} (inv : Invariant installed (h ++ steps) t w)
    {base count : Nat} (lower : 0x4479d0 ≤ base)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x4000f6)
    (fd : BitVec 64) (n : Nat) (bound : n ≤ 9) (site : s.RIP = pcAt n)
    (old : operands fd n s) (finish : t.RIP = 0x4000f6) :
    operands fd 9 t ∧ AttestUnwritten base count h s (h ++ steps) t := by
  induction path generalizing h n with
  | nil =>
    have last : ∀ k : Fin 10, pcAt k.val = 0x4000f6 → k.val = 9 := by decide +kernel
    exact ⟨last ⟨n,by omega⟩ (site.symm.trans finish) ▸ old,by simpa using (AttestUnwritten.nil (s := _) (h := h))⟩
  | @cons s d u es mid t run _ _ ih =>
    let e : Edge := ⟨s,d,u,es⟩
    have tailInv : Invariant installed ((h ++ [e]) ++ mid) t w := by simpa [e] using inv
    obtain ⟨_,src⟩ := inv.prefix h.length e (by simp [e])
    have m : Control.MachineControl h s := by simpa [e] using src.endpoint.refined.machine
    have ft := fun e (hm : e ∈ mid) => first e (List.mem_cons_of_mem _ hm)
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := ran
      obtain ⟨task,found,user⟩ := solo.user
      have active : Control.selected s := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
      have less : n < 9 := by
        have ne : n ≠ 9 := fun eq => first _ List.mem_cons_self i rfl (by simpa [eq,pcAt] using site)
        omega
      let j : Fin 9 := ⟨n,less⟩
      obtain ⟨loc,next⟩ := placed j
      have pos := site.trans loc.symm
      obtain ⟨holds,mem⟩ := (row j).step m active pos run
      have updated : operands fd (n+1) u := by
        apply transition j fd s u i holds _ _ old
        · intro early
          apply BitVec.toNat_inj.mp
          apply m.dispatcher.stack _ (Control.activeContext active.1 active.2)
          left; change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [site]
          exact (by decide : ∀ z : Fin 9, z.val < 2 → 0x4011b1 ≤ (pcAt z.val).toNat ∧ (pcAt z.val).toNat ≤ 0x4057e4) j early
        · intro zero
          obtain rfl : n = 0 := zero
          have empty : pid1Stores s i = [] := by unfold pid1Stores; rw [pos,(row j).placed]; rfl
          rw [mem,empty]; rfl
      obtain ⟨result,framed⟩ := ih (solo.of_tables (by unfold KernelTables; rw [mem])) (h ++ [e]) tailInv
        ft (n+1) (by omega) (holds.rip.trans (next _)) updated finish
      have one : AttestUnwritten base count h s (h ++ [e]) u :=
        .stores rfl rfl m active mem (fun x atX => .inl (Nat.lt_of_lt_of_le (wrapper_stores m active j pos x atX) lower))
      exact ⟨result,by simpa [e] using one.append framed⟩
    · obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (ran ⟨i,eq⟩).elim) run
      · obtain ⟨result,framed⟩ := ih (view.solo solo) (h ++ [e]) tailInv ft n bound
          (((congrArg (·.RIP) view.cpu).trans rfl).trans site) (nonrun_operands view fd ⟨n,by omega⟩ old) finish
        have one : AttestUnwritten base count h s (h ++ [e]) u :=
          .tables rfl (by change (u.external.task? pid1).map Task.space = _; simp [KernelData.task?,view.tasks])
            view.spaces view.backing
        exact ⟨result,by simpa [e] using one.append framed⟩
      · contradiction

/-- Between the raw-header setup and the ioctl issue, only the CALL writes
to memory. Its eight-byte return address lies below the dispatcher frame. -/
theorem ioctl_wrapper_frame {h s h' t base count}
    (span : AttestGateSpan 0x402eec [0x4000f6] h s h' t) (finish : t.RIP = 0x4000f6)
    (above : 0x4479d0 ≤ base) :
    (t.regValue .rdi = memLoad s.external 0x447a98 64 ∧ t.regValue .rdx = 0x447a50 ∧ t.regValue .rsi = 0xc0200a00) ∧
    AttestUnwritten base count h s h' t := by
  cases span with
  | @reached tail first _ w inv active begin guarded =>
    obtain ⟨_,src⟩ := inv.prefix h.length first (by simp)
    obtain ⟨step,path⟩ := last_segment (e := first) inv.reached
    have solo := dispatcher_solo src.endpoint active (by rw [begin]; decide)
    simp only [List.mem_singleton] at guarded
    exact follow (.cons step (fun _ => trivial) path) solo h inv above guarded _ 0 (by decide) begin rfl finish

/-- The descriptor is the word in the dispatcher configuration slot. The raw
header pointer and command are determined by the measured LEA and wrapper MOVs. -/
theorem ioctl_wrapper_operands {h s h' t}
    (span : AttestGateSpan 0x402eec [0x4000f6] h s h' t) (finish : t.RIP = 0x4000f6) :
    t.regValue .rdi = memLoad s.external 0x447a98 64 ∧ t.regValue .rdx = 0x447a50 ∧
      t.regValue .rsi = 0xc0200a00 := by
  exact (ioctl_wrapper_frame (base := 0x447a50) (count := 32) span finish (by decide)).1

end ProvableZdr.Gate.Contracts.Wire
