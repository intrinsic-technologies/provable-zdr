import ProvableZdr.Gate.Contracts.CallSetup.MemcpyFrameInterval

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup CryptoBridge ProvableZdr.Gate.Contracts.Wire

/-- Number of invocation bytes still to be copied, including later REP phases. -/
private def copyRemaining (op : Memcpy.Instruction) (r : MemcpyRegs) : Nat :=
  match op with
  | .plain .subtract => r.dx.toNat - r.r8.toNat
  | .moves .lead => r.cx.toNat + (r.dx.toNat - r.r8.toNat)
  | .moves .words => 8 * r.cx.toNat + r.dx.toNat % 8
  | .plain .remainder => r.dx.toNat % 8
  | .moves .tail => r.cx.toNat
  | .ret => 0
  | _ => r.dx.toNat

private def copyCounters (row : Memcpy.Row) : Prop :=
  match row.op with
  | .plain .choose => row.carry = decide (row.regs.dx.toNat < row.regs.r8.toNat)
  | .plain .leadCount | .moves .lead | .plain .subtract => row.regs.r8.toNat ≤ row.regs.dx.toNat
  | .plain .divide => row.regs.cx = row.regs.dx
  | _ => True

private def copyExtent (lo hi : Nat) (row : Memcpy.Row) : Prop :=
  lo ≤ row.regs.di.toNat ∧ row.regs.di.toNat + copyRemaining row.op row.regs ≤ hi ∧ copyCounters row

private theorem lowThree (x : BitVec 64) : (((x.setWidth 32) &&& 7).setWidth 64).toNat = x.toNat % 8 := by
  simp only [BitVec.toNat_setWidth,BitVec.toNat_and]
  rw [show (7 : BitVec 32).toNat = 2^3 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem plainExtent {lo hi} (op : MemcpyPlain) (r : MemcpyRegs) (carry : Bool)
    (old : copyExtent lo hi ⟨.plain op,r,carry⟩) :
    copyExtent lo hi (⟨.plain op,r,carry⟩ : Memcpy.Row).next := by
  obtain ⟨lower,upper,counters⟩ := old
  cases op <;> simp only [Memcpy.Row.next,Memcpy.afterPlain,MemcpyPlain.update,copyExtent,
    copyRemaining,copyCounters] at counters upper ⊢ <;> try exact ⟨lower,upper,by trivial⟩
  all_goals try (rw [counters]; split <;> simp_all)
  all_goals try (rw [BitVec.toNat_sub_of_le counters]; exact ⟨lower,upper,by trivial⟩)
  all_goals try (rw [counters,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; refine ⟨lower,?_,by trivial⟩; omega)
  all_goals try (rw [lowThree]; exact ⟨lower,upper,by trivial⟩)
  all_goals first | exact ⟨lower,by omega,counters⟩ | exact ⟨lower,upper,rfl⟩

private theorem repeatExtent {lo hi} (p : MemcpyPart) (r : MemcpyRegs) (c : Bool) (fit : hi < 2^64)
    (old : copyExtent lo hi ⟨.moves p,r,c⟩) :
    copyExtent lo hi (⟨.moves p,r,c⟩ : Memcpy.Row).next := by
  obtain ⟨lower,upper,counters⟩ := old
  by_cases zero : r.cx = 0
  · cases p <;> simp_all [Memcpy.Row.next,Memcpy.afterRepeat,copyExtent,copyRemaining,copyCounters]
  have nz : 0 < r.cx.toNat := by bv_omega
  have dec : (r.cx - 1).toNat = r.cx.toNat - 1 := by rw [BitVec.toNat_sub_of_le (by change 1 ≤ r.cx.toNat; omega)]; rfl
  have room : r.di.toNat + p.width ≤ hi := by
    cases p <;> simp only [copyRemaining,MemcpyPart.width] at upper ⊢ <;> omega
  have inc : (r.di + BitVec.ofNat 64 p.width).toNat = r.di.toNat + p.width := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := p.width) (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [Memcpy.Row.next,zero,↓reduceIte]
  by_cases last : r.cx - 1 = 0
  · have one : r.cx.toNat = 1 := by bv_omega
    cases p <;> simp_all [copyExtent,copyRemaining,copyCounters,Memcpy.afterRepeat,MemcpyPart.width] <;> omega
  · cases p <;> simp_all [copyExtent,copyRemaining,copyCounters,MemcpyPart.width] <;> omega

private theorem extentNext {lo hi} {row : Memcpy.Row} (fit : hi < 2^64) (old : copyExtent lo hi row) :
    copyExtent lo hi row.next := by
  obtain ⟨op,regs,c⟩ := row
  cases op with
  | ret => exact old
  | moves p => exact repeatExtent p regs c fit old
  | plain p => exact plainExtent p regs c old

private def CopyState (lo hi : Nat) (s : KernelState) : Prop :=
  Solo pid1 s ∧ ∃ row : Memcpy.Row, row.Matches s ∧ copyExtent lo hi row

private theorem copyExtentStep {lo hi h w} {e : Edge}
    (low : 0x408000 ≤ lo) (high : hi ≤ 0x554728)
    (inv : Invariant installed h e.before w) (old : CopyState lo hi e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    (stackChange e = .keep ∧ CopyState lo hi e.after) ∨ stackChange e = .pop := by
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨solo,row,mat,extent⟩ := old
  by_cases own : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := own
    have machine := inv.endpoint.refined.machine
    by_cases ret : row.op = .ret
    · have ip : s.RIP = 0x40681e := mat.1.trans (ret ▸ rfl)
      exact .inr (gate_ret_execution machine (Receive.selected_of_solo solo) (by rw [ip]; decide)
        (by rw [ip]; decide) (by rw [ip]; decide +kernel) step).2.1
    · have safe : row.safe = true := by
        obtain ⟨lb,ub,_⟩ := extent
        cases op : row.op with
        | plain op => simp [Memcpy.Row.safe,op]
        | ret => exact (ret op).elim
        | moves p =>
          simp only [Memcpy.Row.safe,op,decide_eq_true_eq]
          intro nz
          have positive : 0 < row.regs.cx.toNat := by bv_omega
          rw [op] at ub
          cases p <;> simp only [copyRemaining,MemcpyPart.width] at ub ⊢ <;> omega
      obtain ⟨next,live,_⟩ := Memcpy.row_run machine solo row mat ret safe step
      have kept : gateKeepsFrames s.RIP.toNat = true := by
        rw [mat.1]
        cases op : row.op with
        | ret => exact (ret op).elim
        | plain p => cases p <;> decide +kernel
        | moves p => cases p <;> decide +kernel
      exact .inl ⟨stackChange_of_keepPC kept, live, row.next, next, extentNext (by omega) extent⟩
  · obtain view | impossible := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) step
    · have ip : u.RIP = s.RIP := (congrArg (fun t : KernelState => t.RIP) view.cpu).trans rfl
      have regs : MemcpyRegs.read u = MemcpyRegs.read s := (congrArg MemcpyRegs.read view.cpu).trans rfl
      have carry : memcpyCarry u = memcpyCarry s := (congrArg memcpyCarry view.cpu).trans rfl
      exact .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩),view.solo solo,row,
        ⟨ip.trans mat.1,regs.trans mat.2.1,fun eq => carry.trans (mat.2.2 eq)⟩,extent⟩
    · exact impossible.elim

private theorem copyStateInFrame {pre body : List Edge} {above : List CallFrame} {start s w}
    {lo hi : Nat} (low : 0x408000 ≤ lo) (high : hi ≤ 0x554728) (solo : Solo pid1 start)
    (entry : start.RIP = 0x4067f0) (lower : lo ≤ (start.regValue .rdi).toNat)
    (upper : (start.regValue .rdi).toNat + (start.regValue .rdx).toNat ≤ hi)
    (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) : CopyState lo hi s := by
  let initial : Memcpy.Row := ⟨.plain .save,MemcpyRegs.read start,false⟩
  have born : CopyState lo hi start := ⟨solo,initial,⟨entry,rfl,fun eq => by cases eq⟩,lower,upper,trivial⟩
  exact (field_in_leaf_frame (CopyState lo hi) (fun src => copyExtentStep low high src) born interval path inv).2

private theorem copyWindow {lo hi : Nat} {s : KernelState} (state : CopyState lo hi s)
    (p : MemcpyPart) (pc : s.RIP = p.pc) :
    lo ≤ (s.regValue .rdi).toNat ∧ (s.regValue .rdi).toNat + p.width * (s.regValue .rcx).toNat ≤ hi := by
  obtain ⟨_,row,mat,lb,ub,_⟩ := state
  have hit : row.op.pc = p.pc := mat.1.symm.trans pc
  have eq : row.op = .moves p := by
    cases op : row.op with
    | ret => rw [op] at hit; cases p <;> contradiction
    | plain q => rw [op] at hit; cases q <;> cases p <;> contradiction
    | moves q => rw [op] at hit; cases q <;> cases p <;> first | rfl | contradiction
  rw [eq,← mat.2.1] at ub
  rw [← mat.2.1] at lb
  refine ⟨lb,?_⟩
  cases p <;> simp only [copyRemaining,MemcpyPart.width,MemcpyRegs.read] at ub ⊢ <;> omega

/-- The invocation's initial pointer and byte count bound every partially executed
REP in its live frame, including visits before the first iteration. -/
theorem memcpyInvocationExtent {pre body : List Edge} {above : List CallFrame} {start s w}
    {lo hi : Nat} (low : 0x408000 ≤ lo) (high : hi ≤ 0x554728) (solo : Solo pid1 start)
    (entry : start.RIP = 0x4067f0) (lower : lo ≤ (start.regValue .rdi).toNat)
    (upper : (start.regValue .rdi).toNat + (start.regValue .rdx).toNat ≤ hi)
    (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) (p : MemcpyPart) (pc : s.RIP = p.pc) :
    lo ≤ (s.regValue .rdi).toNat ∧ (s.regValue .rdi).toNat + p.width * (s.regValue .rcx).toNat ≤ hi := by
  exact copyWindow (copyStateInFrame low high solo entry lower upper interval path inv) p pc

/-- The last edge can enter the REP instruction from one of the copy setup instructions. -/
theorem memcpyInvocationExtentAfter {pre body : List Edge} {above : List CallFrame} {start s w i u es}
    {lo hi : Nat} (low : 0x408000 ≤ lo) (high : hi ≤ 0x554728) (solo : Solo pid1 start)
    (entry : start.RIP = 0x4067f0) (lower : lo ≤ (start.regValue .rdi).toNat)
    (upper : (start.regValue .rdi).toNat + (start.regValue .rdx).toNat ≤ hi)
    (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w)
    (keep : gateKeepsFrames s.RIP.toNat = true) (run : Engine.step P s (.run i) = .next u es)
    (p : MemcpyPart) (pc : u.RIP = p.pc) :
    lo ≤ (u.regValue .rdi).toNat ∧ (u.regValue .rdi).toNat + p.width * (u.regValue .rcx).toNat ≤ hi := by
  have state := copyStateInFrame low high solo entry lower upper interval path inv
  rcases copyExtentStep (e := ⟨s,.run i,u,es⟩) low high inv state run with ⟨_,target⟩ | pop
  · exact copyWindow target p pc
  · rw [stackChange_of_keepPC (e := ⟨s,.run i,u,es⟩) keep] at pop
    cases pop

end ProvableZdr.Gate.Proof.Pid1Prov
