import ProvableZdr.Llama2c.ChatLoop.Prompt.UserSlot

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio
open Fgets (promptSpec)
open LineCall (finished ResultRegs)

def lineBudget : List UInt8 → Nat | [] => 166 | _::_ => 6876

theorem publicLineBudget (body : List UInt8) : CallsBudgetAt Img.image "fgets" (readerSpec false (promptSpec body) Fgets.Prompt.caller) 0 (lineBudget body) := by
  cases body with
  | nil => exact Fgets.blank_budget 0
  | cons h tail =>
    intro a v m _ pre st
    exact Fgets.line_budget 0 ⟨a,h,tail⟩ v m (Nat.le_refl 0) pre st

/-- Caller state at the end of a real prompt read, after the machine stores
    the terminating NUL. The formatter and next prompt share this drained stdin. -/
structure Trimmed (s : Site) (o : Output Value KernelData Reg.count) (p : BitVec 64) (body : List UInt8)
    (w : Regs) (session : Session) (H : Mallocng.HeapState) (files : List OpenFileSlot) (phase : InputPhase) : Prop where
  string : CString (finished s o.values o.store p body) p body
  rsp : word w 4=word o.values 4
  df : w[22]=o.values[22]
  ptr : Strip.base s w=p
  regs : ResultRegs s o.values w p
  userPtr : s≠.system → memLoad (finished s o.values o.store p body) (word w 4+16) 64=p
  writes : KeptBytes o.store (finished s o.values o.store p body)
    [(word o.values 4-8,8),(p+BitVec.ofNat 64 body.length,1)]
  streams : InputWindow session H files phase (finished s o.values o.store p body)

/-- Compose the public fgets game for both gateway lines with the guarded
    return, real strlen and newline strip. The observed syscall list is B's
    exact list, and the caller continues in the final store. -/
theorem readLine {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base : List α}
    {a : Fgets.Prompt} {body session H files old new} {directed : Bool} {cost : Nat}
    (budget : CallsBudgetAt Img.image "fgets" (readerSpec directed (promptSpec body) Fgets.Prompt.caller) 0 cost) (g : Gateway a body session H files old new)
    {s v m} (args : ReadArgs s v m a.caller) (st : List (Frame KernelData)) (task : CallsTaskEntry a.caller.mem tid)
    (slot : Musl.Fmt.Region m (word v 4-8) 8) (userSlot : Musl.Fmt.Region m (word v 4+16) 8)
    (apart : Apart m (Fgets.dest a.caller) 512 (word v 4-8) 8)
    (savedSlot : s≠.system → Apart m (word v 4+16) 8 (word v 4-8) 8 ∧
      Apart m (word v 4+16) 8 (Fgets.dest a.caller) 512 ∧ KeepWord a body (word v 4+16))
    (away : StackApart a.caller.mem files [(word v 4-8,8),(Fgets.dest a.caller+BitVec.ofNat 64 body.length,1)])
    {b : Nat} (next : ∀ o rs w, (promptSpec body).post a o rs →
      Trimmed s o (Fgets.dest a.caller) body w session H files new → (directed=true → w[22]=v[22]) →
      CallsTaskEntry (finished s o.values o.store (Fgets.dest a.caller) body) tid →
      CallsSegment L tid obs Q b (base++callsObserved obs rs)
        (Strip.block s .next w (finished s o.values o.store (Fgets.dest a.caller) body) st)) :
    CallsSegment L tid obs Q (cost+(5*(body.length+1)+32)+b) base (reading s a.caller st) := by
  have size : (promptSpec body).size a≤0 := Nat.le_refl 0
  obtain ⟨t,entered,run⟩ := budget a a.caller.args a.caller.mem size g.ready (readFrames s st)
  obtain rfl := Option.some.inj (entered.symm.trans (readEntry s a.caller st))
  have game := run K L tid task.current task.alone α obs base
  have resumed := Calls.resumeOrStop (Q:=Q) (b:=5*(body.length+1)+31+b) game task (fun o rs output current => by
    obtain ⟨post,direction⟩ := readerPost output
    obtain ⟨abi,value,data,window⟩ := returnedLine g post
    have inSp : word o.values 4=word v 4 := by apply abi.2.1.trans; rw [args.rsp]; bv_omega
    have space := promptSpace g.ready post
    have underlying : Memory.space o.store=Memory.space m := space.trans (args.mem ▸ (readFrame s v m).space)
    have read : Readable o.store (word o.values 4+16) 8 := by
      rw [inSp]; exact ⟨userSlot.read.1,Accessible.of_space' underlying userSlot.read.2⟩
    have saved {user : s≠.system} : memLoad o.store (word v 4+16) 64=Fgets.dest a.caller :=
      (keptWord (savedSlot user).2.2 userSlot.read.1 g.ready post).trans (passedWord args user userSlot (savedSlot user).1)
    have ptr : LineCall.pointer s o.values o.store=Fgets.dest a.caller := by
      unfold LineCall.pointer
      split
      · rename_i system
        have bx := args.bx
        rw [ite_eq_left system] at bx
        exact abi.2.2.1.trans (bx.trans args.buffer.symm)
      · rename_i user
        rw [inSp]; exact saved (user:=user)
    obtain ⟨w,path,str,rsp,df,bank,regs,frame⟩ := LineCall.successful s o.values o.store st data
      (value ▸ g.room.nonnull) ptr (inSp ▸ slot.ofSpace underlying) read (inSp ▸ Apart.of_space' underlying apart)
    have sep : StackApart o.store files
        [(word o.values 4-8,8),(Fgets.dest a.caller+BitVec.ofNat 64 body.length,1)] := by
      rw [inSp]; exact away.restrict space (fun _ h => h)
    have userPtr (user : s≠.system) :
        memLoad (finished s o.values o.store (Fgets.dest a.caller) body) (word w 4+16) 64=Fgets.dest a.caller := by
      rw [rsp,inSp]
      apply (frame.load (n:=64) userSlot.read.1 ?_).trans (saved (user:=user))
      intro q member
      rcases List.mem_cons.mp member with rfl|member
      · rw [inSp]; exact Apart.of_space' underlying (savedSlot user).1
      · obtain rfl := List.mem_singleton.mp member
        have cap : body.length≤510 := data.ok.1
        exact data.room.apartOut (Apart.of_space' underlying (savedSlot user).2.1) body.length 1 (by omega) (by decide)
    have outcome : Trimmed s o (Fgets.dest a.caller) body w session H files new :=
      ⟨str,rsp,df,bank,regs,userPtr,frame,window.afterWrites frame sep⟩
    obtain ⟨back,mem⟩ := frame.eq
    have finalTask := current.of_tasks (m':=finished s o.values o.store (Fgets.dest a.caller) body) (by rw [mem]) (by rw [mem])
    obtain ⟨j,bound,hops⟩ := path
    have loc : ExpiryLocalImage Img.image → ExpiryLocal Img.code (LineCall.result s o.values o.store st).cursor.body :=
      fun site => site "chat" _ s.readBack _ ForwardSite.lookup (by cases s <;> rfl)
    exact ⟨_,LineCall.resume args abi st,(CallsInvariant.steps loc hops (next o rs w post outcome (fun h => df.trans ((direction h).trans args.df)) finalTask)).mono (by omega)⟩)
    (fun _ _ _ h => False.elim h) (fun _ _ _ h => False.elim h)
  exact resumed.mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Guide
