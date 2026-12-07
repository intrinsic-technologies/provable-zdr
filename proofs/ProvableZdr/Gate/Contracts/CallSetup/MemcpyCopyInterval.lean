import ProvableZdr.Gate.Contracts.CallSetup.MemcpyFrameInterval
import ProvableZdr.Gate.Contracts.Receive.LoadMemcpy

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge
open ProvableZdr.Gate.Contracts.Wire
open Receive (loadMemcpyEntry memcpyBounded)

private def CopyBytes (src dst : Nat) (start t : KernelState) : Prop :=
  Solo pid1 t ∧ ∃ (left : Nat) (row : Memcpy.Row), row.Matches t ∧ memcpyBounded dst 65 left row = true ∧
    ∀ j < 65, ∀ v, Control.gateByte start (src+j) = some v →
      Control.gateByte t (Memcpy.origin left row (dst+j)) = some v

private theorem copyStep {src dst start h w} {e : Edge}
    (inv : Invariant installed h e.before w) (old : CopyBytes src dst start e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    (stackChange e = .keep ∧ CopyBytes src dst start e.after) ∨ stackChange e = .pop := by
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨solo,k,row,mat,safe,bytes⟩ := old
  have m := inv.endpoint.refined.machine
  by_cases own : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := own
    have sel := Receive.selected_of_solo solo
    by_cases ret : row.op = .ret
    · have pc : s.RIP = 0x40681e := mat.1.trans (ret ▸ rfl)
      exact .inr (gate_ret_execution m sel (by rw [pc]; decide) (by rw [pc]; decide)
        (by rw [pc]; decide +kernel) step).2.1
    · cases k with
      | zero => cases op : row.op <;> simp_all [memcpyBounded]
      | succ k =>
        obtain ⟨_,soloU,next,bounded,_,_,_,transport⟩ := Receive.memcpy_row_step m solo mat ret safe step
        have kept : gateKeepsFrames s.RIP.toNat = true := by
          rw [mat.1]
          cases op : row.op with
          | ret => exact (ret op).elim
          | plain p => cases p <;> decide +kernel
          | moves p => cases p <;> decide +kernel
        exact .inl ⟨stackChange_of_keepPC kept,soloU,k,row.next,next,bounded,
          fun j hj v source => transport (dst+j) v (bytes j hj v source)⟩
  · obtain view | impossible := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) step
    · have seen : SameProcessView s u := view
      have same : u.GPR = s.GPR := (congrArg (fun t : KernelState => t.GPR) seen.cpu).trans rfl
      have ip : u.RIP = s.RIP := (congrArg (fun t : KernelState => t.RIP) seen.cpu).trans rfl
      have regs : MemcpyRegs.read u = MemcpyRegs.read s := by
        unfold MemcpyRegs.read
        simp only [State.regValue,same]
      have flags : u.RFLAGS = s.RFLAGS := (congrArg (fun t : KernelState => t.RFLAGS) seen.cpu).trans rfl
      have visible : ∀ a, Control.gateByte u a = Control.gateByte s a := by
        intro a
        unfold Control.gateByte
        simp only [KernelData.task?, KernelData.space?,seen.tasks,seen.spaces,seen.backing]
      exact .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩),view.solo solo,k,row,
        ⟨ip.trans mat.1,regs.trans mat.2.1,
          fun cond => by simpa only [memcpyCarry,flags] using mat.2.2 cond⟩,
        safe,fun j hj v source => (visible _).trans (bytes j hj v source)⟩
    · exact impossible.elim

set_option maxHeartbeats 1500000 in
/-- At the outstanding LOAD memcpy's RET, each of the 65 destination bytes
comes from the corresponding entry byte, including across REP interleavings. -/
theorem loadMemcpyCopyAtRet {pre body : List Edge} {above : List CallFrame} {start s w}
    {src dst : Nat} (site : (src,dst) ∈ Receive.loadMemcpySites)
    (solo : Solo pid1 start) (pc : start.RIP = 0x4067f0)
    (source : start.regValue .rsi = BitVec.ofNat 64 src)
    (dest : start.regValue .rdi = BitVec.ofNat 64 dst) (count : start.regValue .rdx = 65)
    (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) (done : s.RIP = 0x40681e) :
    ∀ j < 65, ∀ v, Control.gateByte start (src+j) = some v → Control.gateByte s (dst+j) = some v := by
  let row := loadMemcpyEntry src dst 65 (start.regValue .rax) (start.regValue .rcx) (start.regValue .r8)
  have mat : row.Matches start := by
    refine ⟨pc,?_,fun bad => by cases bad⟩
    unfold MemcpyRegs.read row loadMemcpyEntry
    dsimp only
    rw [source,dest,count]; rfl
  have safe : memcpyBounded dst 65 40 row = true := by
    change memcpyBounded dst 65 (33+7) (loadMemcpyEntry src dst 65 _ _ _) = true
    rw [Receive.memcpyBounded_indep]
    exact List.all_eq_true.mp Receive.loadMemcpySites_bounded (src,dst) site
  have initial : CopyBytes src dst start start := by
    refine ⟨solo,40,row,mat,safe,?_⟩
    intro j bound v byte
    have offsets := List.all_eq_true.mp Receive.loadMemcpySites_origin _ site
    have address := of_decide_eq_true (List.all_eq_true.mp offsets j (List.mem_range.mpr bound))
    change Control.gateByte start (Memcpy.origin (33+7) (loadMemcpyEntry src dst 65 _ _ _) (dst+j)) = some v
    rw [Receive.memcpyOrigin_indep dst 65 src, address]
    exact byte
  obtain ⟨_,_,k,r,last,_,bytes⟩ := field_in_leaf_frame (CopyBytes src dst start)
    (fun prior => copyStep prior) initial interval path inv
  have ret : r.op = .ret := by
    have ip : r.op.pc = 0x40681e := last.1.symm.trans done
    cases op : r.op with
    | ret => rfl
    | plain p => rw [op] at ip; cases p <;> contradiction
    | moves p => rw [op] at ip; cases p <;> contradiction
  intro j bound v byte
  have mapped := bytes j bound v byte
  cases k <;> simpa [Memcpy.origin,ret] using mapped

end ProvableZdr.Gate.Proof.CallSetup
