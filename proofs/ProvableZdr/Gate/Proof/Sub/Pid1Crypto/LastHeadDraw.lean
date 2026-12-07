import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetryReply

/-! # The observed draw and the last executed head -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser CallSetup Receive Sub.Kept

/-- Record the instruction, so the witness can be identified with the budget row's anchor. -/
def LastHeadDraw (h : List Edge) (b : ByteArray) : Prop :=
  ∃ pre mov rest v, h = pre ++ mov :: rest ∧ Invariant installed pre mov.before v ∧
    parentInstruction mov = some 0x401450 ∧ (∀ x ∈ rest, parentInstruction x ≠ some 0x401450) ∧
    (∀ x ∈ mov :: rest, AttestDrawEdge x) ∧ (rxAt installed (mov :: rest)).draws = [b]

theorem LastHeadDraw.extend {h tail b} (old : LastHeadDraw h b)
    (quiet : (∀ e ∈ tail, AttestDrawEdge e) ∧ (rxAt installed tail).draws = [])
    (skip : ∀ x ∈ tail, parentInstruction x ≠ some 0x401450) : LastHeadDraw (h ++ tail) b := by
  obtain ⟨pre,mov,rest,v,eq,inv,head,last,edges,one⟩ := old
  refine ⟨pre,mov,rest ++ tail,v,by simp [eq],inv,head,?_,?_,?_⟩
  · intro x m; exact (List.mem_append.mp m).elim (last x) (skip x)
  · intro x m
    change x ∈ (mov :: rest) ++ tail at m
    exact (List.mem_append.mp m).elim (edges x) (quiet.1 x)
  · change (rxAt installed ((mov :: rest) ++ tail)).draws = [b]
    rw [draws_append,one,quiet.2,List.append_nil]

/-- The comparison follows precisely the head identified by the completion
proof. No later head occurs in the saved interval, the return, or either idle tail. -/
theorem last_head_at_comparison (handlers : Census.Pid1HandlerPremises) (machine : ReachedMachineInv)
    (cov : GateTransferCoverage) (visible : Pid1VisibleKept) (live : Coverage.Pid1LiveFramesOwn)
    (rets : Pid1RetAlignedOwn) (census : AttestSiteSteps MachineInv) (heads : LastDrawCompletionHead)
    (joined : GetrandomContinuation) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401458)
    (ax : s.regValue .rax = 32) : ∃ b, LastHeadDraw h b := by
  obtain ⟨pre,e,tail,c,eq,call,pid,nr,buf,result,quiet,empty,_,noMove,skip⟩ :=
    matched_reply_details cov joined inv sel pc
  have tab := inv.extra.pid1Frames.2.2.2.2.1 sel (Sub.Pid1Stack.row_of_reached (by
    change ReleasePC.reached s.RIP.toNat = true; rw [pc]; decide +kernel))
  have bp : s.regValue .rbp = 0x4479f0 := (Census.Prov.retryRegisters_of_table
    (by change s.RIP.toNat ∈ Census.Prov.retryBody; rw [pc]; decide +kernel) tab).2.1
  have ptr : c.args.arg1.toNat = 0x4479f0 := by rw [buf,bp]; rfl
  rw [ax] at result
  obtain ⟨_,post⟩ := attest_after_edge (e := e) (eq ▸ inv)
  obtain ⟨_,present,_⟩ := post.endpoint.pid1Process.task
  obtain ⟨b,_,bytes⟩ := attest_draw_returned_bytes post.endpoint.refined.machine present pid ptr result
  obtain ⟨_,invE⟩ := inv_split inv eq
  have st := (last_segment (e := e) (eq ▸ inv.reached)).1
  have seen : rxDraw e = some b := by simp [rxDraw,call,pid,nr,bytes,guard]
  obtain ⟨c',edge,nr'⟩ := observed_draw_return handlers machine cov visible live rets census invE st seen
  have draw : AttestDrawEdge e := ⟨by simp [edge.empty],draw_log census edge nr',
    .inr ⟨c,32,b,call,pid,nr,result,bytes⟩⟩
  obtain ⟨g,mov,rest,v,split,invM,mark,last,prior,noneSeen⟩ := heads edge nr'
  refine ⟨b,g,mov,rest ++ e :: tail,v,by simp [eq,split],invM,mark,?_,?_,?_⟩
  · intro x m
    rcases List.mem_append.mp m with early | late
    · exact last x early
    · rcases List.mem_cons.mp late with rfl | later
      · rw [noMove]; decide
      · exact skip _ later
  · intro x m
    change x ∈ (mov :: rest) ++ e :: tail at m
    exact (List.mem_append.mp m).elim (prior x) (fun mem => (List.mem_cons.mp mem).elim (fun p => p ▸ draw) (quiet x))
  · change (rxAt installed ((mov :: rest) ++ e :: tail)).draws = [b]
    rw [attest_draw_split call pid nr bytes,noneSeen,empty]
    rfl

/-- Two different splits around the last execution of the same instruction
identify the same edge, even if there were intervening scheduler steps. -/
theorem same_last_head {p q xs ys : List Edge} {a b : Edge}
    (eq : p ++ a :: xs = q ++ b :: ys) (ma : parentInstruction a = some 0x401450)
    (mb : parentInstruction b = some 0x401450)
    (la : ∀ x ∈ xs, parentInstruction x ≠ some 0x401450)
    (lb : ∀ x ∈ ys, parentInstruction x ≠ some 0x401450) : a = b := by
  rcases List.append_eq_append_iff.mp eq with ⟨z,_,hz⟩ | ⟨z,_,hz⟩
  · cases z with
    | nil => exact (List.cons.inj hz).1
    | cons x zs =>
      have mem : b ∈ xs := (List.cons.inj hz).2 ▸ List.mem_append_right _ List.mem_cons_self
      exact (la b mem mb).elim
  · cases z with
    | nil => exact (List.cons.inj hz).1.symm
    | cons x zs =>
      have mem : a ∈ ys := (List.cons.inj hz).2.symm ▸ List.mem_append_right _ List.mem_cons_self
      exact (lb a mem ma).elim

end ProvableZdr.Gate.Proof.Pid1Crypto
