import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyControl
import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyBytes
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge

namespace Memcpy

inductive Instruction where
  | plain (op : MemcpyPlain)
  | moves (part : MemcpyPart)
  | ret

def Instruction.pc : Instruction → BitVec 64
  | .plain op => op.pc
  | .moves p => p.pc
  | .ret => 0x40681e

def afterPlain : MemcpyPlain → Instruction
  | .save => .plain .low
  | .low => .plain .neg
  | .neg => .plain .align
  | .align => .plain .cmp
  | .cmp => .plain .choose
  | .choose => .plain .leadCount
  | .leadCount => .moves .lead
  | .subtract => .plain .wordCount
  | .wordCount => .plain .divide
  | .divide => .moves .words
  | .remainder => .plain .tailCount
  | .tailCount => .moves .tail

def afterRepeat : MemcpyPart → Instruction
  | .lead => .plain .subtract
  | .words => .plain .remainder
  | .tail => .ret

/-- The CMP carry is live only at the CMOVB. -/
structure Row where
  op : Instruction
  regs : MemcpyRegs
  carry : Bool := false

def Row.next (r : Row) : Row :=
  match r.op with
  | .plain p => ⟨afterPlain p,p.update r.regs r.carry,decide (r.regs.dx.toNat < r.regs.r8.toNat)⟩
  | .moves p =>
    if r.regs.cx = 0 then ⟨afterRepeat p,r.regs,false⟩
    else ⟨if r.regs.cx - 1 = 0 then afterRepeat p else .moves p,
      {r.regs with
        cx := r.regs.cx-1
        si := r.regs.si+BitVec.ofNat 64 p.width
        di := r.regs.di+BitVec.ofNat 64 p.width},false⟩
  | .ret => r

def Row.Matches (r : Row) (s : KernelState) : Prop :=
  s.RIP = r.op.pc ∧ MemcpyRegs.read s = r.regs ∧ (r.op = .plain .choose → memcpyCarry s = r.carry)

/-- Trace a byte back through one instruction. A repeated move reads the
whole element in the pre-state, including on an unaligned word move. -/
def Row.prior (r : Row) (a : Nat) : Nat :=
  match r.op with
  | .moves p =>
    if r.regs.cx ≠ 0 ∧ r.regs.di.toNat ≤ a ∧ a < r.regs.di.toNat+p.width then
      (r.regs.si + BitVec.ofNat 64 (a-r.regs.di.toNat)).toNat else a
  | _ => a

def Row.safe (r : Row) : Bool :=
  match r.op with
  | .moves p => decide (r.regs.cx ≠ 0 →
      0x408000 ≤ r.regs.di.toNat ∧ r.regs.di.toNat+p.width ≤ 0x554728)
  | _ => true

def checked : Nat → Row → Bool
  | 0,r => match r.op with | .ret => true | _ => false
  | n+1,r => match r.op with | .ret => true | _ => r.safe && checked n r.next

def origin : Nat → Row → Nat → Nat
  | 0,_,a => a
  | n+1,r,a => match r.op with | .ret => a | _ => r.prior (origin n r.next a)

private theorem viewByte {s u} (v : SameProcessView s u) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  simp only [Control.gateByte,KernelData.task?,KernelData.space?,v.tasks,v.spaces,v.backing]

private theorem sameByte {s u : KernelState} (mem : u.external = s.external) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by simp only [Control.gateByte,mem]

private theorem repeatPrior {h s u es i} (m : Control.MachineControl h s) (active : Control.selected s)
    (p : MemcpyPart) (pc : s.RIP = p.pc) (step : Engine.step P s (.run i) = .next u es)
    (low : rcx.read s ≠ 0 → 0x408000 ≤ (rdi.read s).toNat ∧ (rdi.read s).toNat+p.width ≤ 0x554728)
    (a : Nat) {v : UInt8}
    (read : Control.gateByte s ((⟨.moves p,MemcpyRegs.read s,false⟩ : Row).prior a) = some v) :
    Control.gateByte u a = some v := by
  change Control.gateByte s (if rcx.read s ≠ 0 ∧ (rdi.read s).toNat ≤ a ∧ a < (rdi.read s).toNat+p.width
      then (rsi.read s + BitVec.ofNat 64 (a-(rdi.read s).toNat)).toNat else a) = some v at read
  split at read
  · next hit =>
      obtain ⟨nz,start,stop⟩ := hit
      have copied := memcpy_step_byte m active p pc i step nz (low nz).1 (low nz).2 (by omega) read
      rwa [show (rdi.read s).toNat + (a-(rdi.read s).toNat) = a by omega] at copied
  · next miss =>
      apply Eq.trans (memcpy_step_frame m active p pc i step ?_) read
      intro nz j bound same
      have ⟨_,high⟩ := low nz
      have addr : (rdi.read s + BitVec.ofNat 64 j).toNat = (rdi.read s).toNat+j := by
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [addr] at same
      exact miss ⟨nz,by omega,by omega⟩

/-- A measured non-returning instruction advances the modeled memcpy row and retains singleton execution. -/
theorem row_run {h s u es i} (m : Control.MachineControl h s) (solo : Solo pid1 s)
    (r : Row) (mat : r.Matches s) (notEnd : r.op ≠ .ret) (safe : r.safe = true)
    (step : Engine.step P s (.run i) = .next u es) :
    r.next.Matches u ∧ Solo pid1 u ∧ ∀ a v, Control.gateByte s (r.prior a) = some v →
      Control.gateByte u a = some v := by
  obtain ⟨task,found,user⟩ := solo.user
  have active : Control.selected s := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
  obtain ⟨op,regs,c⟩ := r
  obtain ⟨pc,rfl,cf⟩ := mat
  cases op with
  | ret => exact (notEnd rfl).elim
  | plain op =>
    obtain ⟨rip,mem,regs,flag⟩ := memcpy_plain_step m active op pc i step
    have updated : op.update (MemcpyRegs.read s) (memcpyCarry s) = op.update (MemcpyRegs.read s) c := by
      cases op <;> first | rfl | rw [cf rfl]
    have nextPC : op.pc + BitVec.ofNat 64 op.bytes.length = (afterPlain op).pc := by cases op <;> rfl
    refine ⟨⟨rip.trans nextPC,regs.trans updated,?_⟩,
      solo.of_tables (by unfold KernelTables; rw [mem]),fun a v read => (sameByte mem a).trans read⟩
    intro choose
    cases op <;> first | exact flag rfl | cases choose
  | moves p =>
    have ext := (memcpy_step_stores m active p pc i step).2
    have ⟨ax,dx,r8⟩ := memcpy_step_keeps m active p pc i step
    have fall : p.next = (afterRepeat p).pc := by cases p <;> rfl
    refine ⟨?_,solo.of_tables (by unfold KernelTables; rw [ext]),
      fun a v read => repeatPrior m active p pc step (of_decide_eq_true safe) a read⟩
    by_cases z : rcx.read s = 0
    · obtain ⟨si,di,cx,rip⟩ := memcpy_empty_registers m active p pc i step z
      have zero : (MemcpyRegs.read s).cx = 0 := z
      simp only [Row.next,zero,↓reduceIte,Row.Matches]
      refine ⟨rip.trans fall,?_,?_⟩
      · apply MemcpyRegs.ext <;> first | exact ax | exact dx | exact r8 | exact si | exact di | exact cx.trans z.symm
      · cases p <;> intro eq <;> cases eq
    · obtain ⟨si,di,cx,rip⟩ := memcpy_step_registers m active p pc i step z
      have nz : (MemcpyRegs.read s).cx ≠ 0 := z
      simp only [Row.next,nz,↓reduceIte,Row.Matches]
      refine ⟨?_,?_,?_⟩
      · split <;> rename_i test
        · change rcx.read s - 1 = 0 at test
          rw [ite_eq_left test] at rip
          exact rip.trans fall
        · change rcx.read s - 1 ≠ 0 at test
          rwa [ite_eq_right test] at rip
      · apply MemcpyRegs.ext <;> first | exact ax | exact dx | exact r8 | exact si | exact di | exact cx
      · split <;> cases p <;> intro eq <;> cases eq

private theorem ret_pc (r : Row) : r.op.pc = 0x40681e → r.op = .ret := by
  cases op : r.op with
  | ret => simp
  | plain p => cases p <;> intro bad <;> contradiction
  | moves p => cases p <;> intro bad <;> contradiction

private theorem checked_step {r : Row} {n} (other : r.op ≠ .ret) (ok : checked (n+1) r = true) :
    r.safe = true ∧ checked n r.next = true := by
  cases op : r.op <;> simp_all [checked]

private theorem origin_step (r : Row) (n a : Nat) (other : r.op ≠ .ret) :
    origin (n+1) r a = r.prior (origin n r.next a) := by
  cases op : r.op <;> simp_all [origin]

/-- Follow all instructions of memcpy up to its first RET. At each stage
a destination observation is reduced to a single readable byte of the
pre-state. This also gives the frame for bytes outside the copied range. -/
theorem history {steps s t} (path : DispatcherPath s steps t) (solo : Solo pid1 s)
    (machines : ∀ e ∈ steps, ∃ h, Control.MachineControl h e.before)
    (finish : t.RIP = 0x40681e)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x40681e)
    (r : Row) (matchStart : r.Matches s) (fuel : Nat) (ok : checked fuel r = true) :
    ∀ a v, Control.gateByte s (origin fuel r a) = some v → Control.gateByte t a = some v := by
  induction path generalizing r fuel with
  | nil =>
    have done := ret_pc r (matchStart.1.symm.trans finish)
    intro a v read
    cases fuel <;> simpa [origin,done] using read
  | @cons k d u es tail t step _ _ ih =>
    have ms := fun e (mem : e ∈ tail) => machines e (List.mem_cons_of_mem _ mem)
    have ft := fun e (mem : e ∈ tail) => first e (List.mem_cons_of_mem _ mem)
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := ran
      have other : r.op ≠ .ret := fun done => first _ List.mem_cons_self i rfl (by simpa [done,Instruction.pc] using matchStart.1)
      cases fuel with
      | zero => cases op : r.op <;> simp_all [checked]
      | succ n =>
        obtain ⟨safe,later⟩ := checked_step other ok
        obtain ⟨_,m⟩ := machines _ List.mem_cons_self
        obtain ⟨next,sol,keep⟩ := row_run m solo r matchStart other safe step
        intro a v read
        apply ih sol ms finish ft r.next next n later a v
        apply keep _ v
        rwa [← origin_step r n a other]
    · obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (ran ⟨i,eq⟩).elim) step
      · have cpu {α : Type} (f : KernelState → α) (stable : f {k with external := u.external} = f k) :
            f u = f k := (congrArg f view.cpu).trans stable
        have nextView : r.Matches u := ⟨(cpu (·.RIP) rfl).trans matchStart.1,
          (cpu MemcpyRegs.read rfl).trans matchStart.2.1,
          fun eq => (cpu memcpyCarry rfl).trans (matchStart.2.2 eq)⟩
        intro a v read
        exact ih (view.solo solo) ms finish ft r nextView fuel ok a v ((viewByte view _).trans read)
      · contradiction

/-- The measured memcpy leaves the caller's R12 intact on every plain,
REP, and interleaved edge up to the first RET. -/
theorem r12_history {steps s t} (path : DispatcherPath s steps t) (solo : Solo pid1 s)
    (machines : ∀ e ∈ steps, ∃ h, Control.MachineControl h e.before)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x40681e)
    (r : Row) (mat : r.Matches s) (fuel : Nat) (ok : checked fuel r = true) :
    t.regValue .r12 = s.regValue .r12 := by
  induction path generalizing r fuel with
  | nil => rfl
  | @cons k d u es tail t step _ _ ih =>
    have ms := fun e (mem : e ∈ tail) => machines e (List.mem_cons_of_mem _ mem)
    have ft := fun e (mem : e ∈ tail) => first e (List.mem_cons_of_mem _ mem)
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := ran
      have other : r.op ≠ .ret := fun done => first _ List.mem_cons_self i rfl (by simpa [done,Instruction.pc] using mat.1)
      cases fuel with
      | zero => cases op : r.op <;> simp_all [checked]
      | succ n =>
        obtain ⟨safe,later⟩ := checked_step other ok
        obtain ⟨_,m⟩ := machines _ List.mem_cons_self
        obtain ⟨next,sol,_⟩ := row_run m solo r mat other safe step
        apply (ih sol ms ft r.next next n later).trans
        obtain ⟨task,found,user⟩ := solo.user
        have active : Control.selected k := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
        have pc := mat.1
        cases op : r.op with
        | ret => exact (other op).elim
        | plain o => exact (memcpy_plain_step_with_r12 m active o (by simpa only [op,Instruction.pc] using pc) i step).1
        | moves part => exact memcpy_rep_r12 m active part (by simpa only [op,Instruction.pc] using pc) i step
    · obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (ran ⟨i,eq⟩).elim) step
      · have cpu {α : Type} (f : KernelState → α) := (congrArg f view.cpu)
        have still : r.Matches u := ⟨((cpu (·.RIP)).trans rfl).trans mat.1,
          ((cpu MemcpyRegs.read).trans rfl).trans mat.2.1,fun h => ((cpu memcpyCarry).trans rfl).trans (mat.2.2 h)⟩
        exact (ih (view.solo solo) ms ft r still fuel ok).trans ((cpu (fun x => x.regValue .r12)).trans rfl)
      · contradiction

/-- Up to its first RET, memcpy keeps the caller's RBX and RSP, retains a
singleton PID 1 and stays at a modeled memcpy instruction. -/
theorem frame_history {steps s t} (path : DispatcherPath s steps t) (solo : Solo pid1 s)
    (machines : ∀ e ∈ steps, ∃ h, Control.MachineControl h e.before)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x40681e)
    (r : Row) (mat : r.Matches s) (fuel : Nat) (ok : checked fuel r = true) :
    t.regValue .rbx = s.regValue .rbx ∧ t.regValue .rsp = s.regValue .rsp ∧ Solo pid1 t ∧
      ∃ q : Row, q.Matches t := by
  induction path generalizing r fuel with
  | nil => exact ⟨rfl,rfl,solo,r,mat⟩
  | @cons k d u es tail t step _ _ ih =>
    have ms := fun e (mem : e ∈ tail) => machines e (List.mem_cons_of_mem _ mem)
    have ft := fun e (mem : e ∈ tail) => first e (List.mem_cons_of_mem _ mem)
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := ran
      have other : r.op ≠ .ret := fun done => first _ List.mem_cons_self i rfl (by simpa [done,Instruction.pc] using mat.1)
      cases fuel with
      | zero => cases op : r.op <;> simp_all [checked]
      | succ n =>
        obtain ⟨safe,later⟩ := checked_step other ok
        obtain ⟨_,m⟩ := machines _ List.mem_cons_self
        obtain ⟨next,sol,_⟩ := row_run m solo r mat other safe step
        obtain ⟨bx,sp,last,q⟩ := ih sol ms ft r.next next n later
        obtain ⟨task,found,user⟩ := solo.user
        have active : Control.selected k := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
        have pc := mat.1
        have kept : u.regValue .rbx = k.regValue .rbx ∧ u.regValue .rsp = k.regValue .rsp := by
          cases op : r.op with
          | ret => exact (other op).elim
          | plain o => exact memcpy_plain_step_frame m active o (by simpa only [op,Instruction.pc] using pc) i step
          | moves part => exact memcpy_rep_frame m active part (by simpa only [op,Instruction.pc] using pc) i step
        exact ⟨bx.trans kept.1,sp.trans kept.2,last,q⟩
    · obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (ran ⟨i,eq⟩).elim) step
      · have cpu {α : Type} (f : KernelState → α) := (congrArg f view.cpu)
        have still : r.Matches u := ⟨((cpu (·.RIP)).trans rfl).trans mat.1,
          ((cpu MemcpyRegs.read).trans rfl).trans mat.2.1,fun h => ((cpu memcpyCarry).trans rfl).trans (mat.2.2 h)⟩
        obtain ⟨bx,sp,last,q⟩ := ih (view.solo solo) ms ft r still fuel ok
        exact ⟨bx.trans ((cpu (fun x => x.regValue .rbx)).trans rfl),sp.trans ((cpu (fun x => x.regValue .rsp)).trans rfl),last,q⟩
      · contradiction

/-- A modeled memcpy instruction is never a helper instruction outside memcpy. -/
theorem Instruction.pc_range (op : Instruction) : 0x4067f0 ≤ op.pc.toNat ∧ op.pc.toNat ≤ 0x40681e := by
  cases op with
  | plain o => cases o <;> decide
  | moves p => cases p <;> decide
  | ret => decide

end Memcpy
end ProvableZdr.Gate.Contracts.Wire
