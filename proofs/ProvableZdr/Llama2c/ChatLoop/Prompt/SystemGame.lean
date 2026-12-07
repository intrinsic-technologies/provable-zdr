import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadAccounting

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- The system read, terminating NUL store and block 5 test continue at the
    first user guide with the same stack, sampler and control registers.
    The system string is the one written by this fgets reply. -/
theorem systemToUser {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {a : Fgets.Prompt} {sys session H files old new v m} {readCost b : Nat}
    (read : CallsBudgetAt Img.image "fgets" (readerSpec true (Fgets.promptSpec sys) Fgets.Prompt.caller) 0 readCost)
    (args : ReadArgs .system v m a.caller) (g : Gateway a sys session H files old new)
    (room : Prompt.Room m (word v 4)) (whole : StackApart m files [(Prompt.base (word v 4),3648)])
    (cli : word v 12=0) (st : List (Frame KernelData)) (task : CallsTaskEntry a.caller.mem tid)
    (next : ∀ o rs w, let n := LineCall.finished .system o.values o.store (Fgets.dest a.caller) sys
      (Fgets.promptSpec sys).post a o rs → CString n (word w 4+144) sys → word w 3=word w 4+144 →
      word w 4=word v 4 → word w 13=word v 13 → savedControls w=savedControls v → w[22]=v[22] →
      outputUsed session n≤outputUsed session o.store → InputWindow session H files new n → CallsTaskEntry n tid →
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (start .first w n st)) :
    CallsSegment L tid obs Q (readCost+5*(sys.length+1)+34+b) acc (reading .system a.caller st) := by
  have fit : sys.length≤510 := by
    cases sys with
    | nil => decide
    | cons _ _ => exact g.ready.2.2.2.2.2.1.1
  have dst : Fgets.dest a.caller=word v 4+144 := args.buffer
  have pushAt : Prompt.base (word v 4)+BitVec.ofNat 64 1320=word v 4-8 := by unfold Prompt.base; bv_omega
  have push := pushAt ▸ room.sub 1320 8 (by decide) (by decide)
  have slot := Prompt.offset (word v 4) 16 ▸ room.sub (1328+16) 8 (by decide) (by decide)
  have apart := room.apartAt (1328+144) 512 1320 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Prompt.offset,pushAt] at apart
  have away := readWindowAt args room whole 144 dst (by decide) fit
  have game := readLine (L:=L) (obs:=obs) (Q:=Q) (base:=acc) (b:=2+b) read g args st task push slot
    (dst ▸ apart) (fun h => False.elim (h rfl)) away
    (fun o rs u post trim direction current => by
      have abi := (Fgets.prompt_bytes post).1
      have rsp : word u 4=word v 4 := by
        rw [trim.rsp,abi.2.1,args.rsp,BitVec.sub_add_cancel]
      have zero : word u 12=0 := trim.regs.r12.trans
        (abi.2.2.2.2.1.trans ((congrArg (Value.get 64) args.r12).trans cli))
      obtain ⟨w,⟨j,hj,hops⟩,kept,df⟩ := nextUser u _ st zero
      obtain ⟨bx,sp,_,_,sam,_,_,ctrl⟩ := kept
      have stack := (congrArg (Value.get 64) sp).trans rsp
      have ptr : word w 4+144=Fgets.dest a.caller := (congrArg (·+144) stack).trans dst.symm
      have system : word w 3=Fgets.dest a.caller :=
        (congrArg (Value.get 64) bx).trans trim.ptr
      have tail := next o rs w post (ptr ▸ trim.string) (system.trans ptr.symm) stack
        ((congrArg (Value.get 64) sam).trans (trim.regs.r13.trans (abi.2.2.2.2.2.1.trans (congrArg (Value.get 64) args.r13))))
        (ctrl.trans (trim.regs.controls.trans (abi.2.2.2.2.2.2.2.2.trans args.controls)))
        (df.trans (direction rfl)) (trimCharge args g post trim away) trim.streams current
      exact (CallsInvariant.steps (fun loc => loc "chat" _ 5 _ ForwardSite.lookup rfl) hops tail).mono (by omega))
  exact game.mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Guide
