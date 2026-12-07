import ProvableZdr.Gate.Contracts.CallSetup.MemcpyCopyInterval

/-! # LOAD memcpy keeps bytes outside its destination

The 65-byte LOAD memcpy writes only `[dst, dst + 65)`. `keepAtRet` carries
every observed byte outside that window from the memcpy entry to its RET,
across REP interleavings. -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge CallSetup
open ProvableZdr.Gate.Contracts.Wire
open Receive (loadMemcpyEntry memcpyBounded)

/-- Solo memcpy progress with the bytes outside the destination unchanged. -/
def KeepBytes (dst : Nat) (start t : KernelState) : Prop :=
  Solo pid1 t ∧ ∃ (left : Nat) (row : Memcpy.Row), row.Matches t ∧ memcpyBounded dst 65 left row = true ∧
    ∀ a, (a < dst ∨ dst + 65 ≤ a) → ∀ v, Control.gateByte start a = some v → Control.gateByte t a = some v

theorem keepStep {dst start h w} {e : Edge}
    (inv : Invariant installed h e.before w) (old : KeepBytes dst start e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    (stackChange e = .keep ∧ KeepBytes dst start e.after) ∨ stackChange e = .pop := by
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
        refine .inl ⟨stackChange_of_keepPC kept,soloU,k,row.next,next,bounded,?_⟩
        intro a out v source
        have here := Receive.memcpy_origin_outside (k+1) row safe a out
        have there := Receive.memcpy_origin_outside k row.next bounded a out
        have moved := transport a v (by rw [here]; exact bytes a out v source)
        rwa [there] at moved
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
        safe,fun a out v source => (visible _).trans (bytes a out v source)⟩
    · exact impossible.elim

/-- At the RET of a LOAD memcpy, every byte outside its 65-byte destination
still holds its entry value. -/
theorem keepAtRet {pre body : List Edge} {above : List CallFrame} {start s w}
    {src dst : Nat} (site : (src,dst) ∈ Receive.loadMemcpySites)
    (solo : Solo pid1 start) (pc : start.RIP = 0x4067f0)
    (source : start.regValue .rsi = BitVec.ofNat 64 src)
    (dest : start.regValue .rdi = BitVec.ofNat 64 dst) (count : start.regValue .rdx = 65)
    (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) :
    ∀ a, (a < dst ∨ dst + 65 ≤ a) → ∀ v, Control.gateByte start a = some v → Control.gateByte s a = some v := by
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
  have initial : KeepBytes dst start start := ⟨solo,40,row,mat,safe,fun _ _ _ byte => byte⟩
  obtain ⟨_,_,_,_,_,_,keep⟩ := field_in_leaf_frame (KeepBytes dst start) (fun prior => keepStep prior)
    initial interval path inv
  exact keep

end ProvableZdr.Gate.Proof.Sub.CryptoLate
