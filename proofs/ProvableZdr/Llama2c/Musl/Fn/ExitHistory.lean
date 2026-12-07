import ProvableZdr.Llama2c.Musl.Fn.Exit
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Exit.History
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img
open LinuxUserProofs.Musl.ExitProof (exitAt locked)

abbrev Replies := List (KernelState × Decision)
abbrev Invariant := Replies → Regs → KernelData → Prop
noncomputable abbrev pc (i : Nat) := place_exit.pc Fn.exit.code i
noncomputable abbrev push (v : Regs) (m : KernelData) (i : Nat) := memStore m (v[4].get 64-8) (pc i)

def record (s : KernelState) (d : Decision) : Replies := [(s,d)]

section
variable {K : Knows} (L : Lifting image K) (tid : Tid) {α : Type} (obs : KernelState → Decision → List α)

/-- A hook may append replies to the shutdown history. Its real hardware
    return and continuation carry the invariant for that extended history. -/
def HookTo (c : ExitCall) (I J : Invariant) (name : Sym) (i cont : Nat)
    (body : Body KernelData) (clobber : List Nat) (n : Nat) : Prop :=
  ∀ prior w m, AtHook c (I prior) w m → ∀ args, args[4]=⟨64,w[4].get 64-8⟩ →
    VM.RegistersKeptBut clobber w args → ∀ stack, ∃ t,
      Thread.enterFn image name args (push w m i) (.call "exit" cont (some ⟨64,pc i⟩)::stack)=some t ∧
      CallsSegment L tid record (fun a u => ∃ rs w' m',
        a=prior++rs ∧ u=exitAt cont body w' m' stack ∧
        J (prior++rs) w' m') n prior t

abbrev Hook (c : ExitCall) (I J : Invariant) := HookTo L tid c I (fun rs => AtHook c (J rs))

/-- The final hook only has to return the ABI value of RBX. The next
    instruction copies EBX to EDI, and the kernel observes its low byte. -/
structure AfterABI (c : ExitCall) (I : Regs → KernelData → Prop) (w : Regs) (m : KernelData) : Prop where
  inv : I w m
  status : word w 3=c.code.setWidth 64
  slot : Writable image.code m (word w 4-8) 8

/-- The last hook establishes task readiness at the final pushed call site. -/
def Ready (J : Invariant) : Invariant := fun rs w m =>
  J rs w m ∧ CallsTaskEntry (push w m 21) tid ∧ ExitReady (push w m 21) tid

/-- The chronological replies, final hook invariant and the unchanged kernel
    frame of the linked _Exit are available together at the syscall. -/
def Terminal (c : ExitCall) (J : Invariant) (rs : Replies) (u : Thread KernelData) : Prop :=
  ∃ w m, J rs w m ∧ ExpiryLocal image.code u.cursor.body ∧
    ExitThread image tid (fun k st => st=c.status ∧ CallsKeptApart (push w m 21) k tid id []) u

noncomputable def budget (weak fini stdio : Nat) :=
  8+(2+(1+(weak+(1+(fini+(2+(stdio+(2+callsBudget image "_Exit" (underscoreExitSpec image) 0))))))))

private theorem last {c J rs w m} (h : AfterABI c (Ready tid J rs) w m) (stack : List (Frame KernelData)) :
    CallsSegment L tid record (Terminal tid c J)
      (2+callsBudget image "_Exit" (underscoreExitSpec image) 0) rs
      (exitAt 10 (Fn.exit.b10 place_exit) w m stack) := by
  obtain ⟨args,call,_,arg7,_⟩ := exit_call10 (stack:=stack) h.slot
  obtain ⟨good,task,ready⟩ := h.inv
  have status : underscoreExitStatus args=c.status := by
    have rb : w[3].get 64=c.code.setWidth 64 := h.status
    unfold underscoreExitStatus
    rw [arg7,rb]
    change (((((c.code.setWidth 64).setWidth 32).setWidth 64).setWidth 32).setWidth 8).toNat=(c.code.setWidth 8).toNat
    congr 1
    ext i hi
    simp only [BitVec.getElem_setWidth,BitVec.getLsbD_setWidth]
    have h32 : i<32 := by omega
    have h64 : i<64 := by omega
    simp [h32,h64]
  have ex := _Exit_underscoreExit_satisfies.budget 0
  obtain ⟨t,enter,run⟩ := ex (args,push w m 21) args _ (Nat.le_refl 0)
    ⟨rfl,rfl,tid,task.current,ready⟩ (.call "exit" 11 (some ⟨64,pc 21⟩)::stack)
  rw [enter] at call
  apply CallsInvariant.steps (fun loc => loc "exit" _ 10 _ func_exit rfl) (StepsN.of_blockStep func_exit call)
  apply Calls.mapEnd (run K L tid task.current task.alone _ record rs)
  rintro a u (⟨_,_,_,_,_,_,_,absurd,_⟩ | ⟨_,_,⟨rfl,locality,site⟩,rfl⟩)
  · exact False.elim absurd
  · simp only [callsObserved,List.flatMap_nil,List.append_nil]
    exact ⟨w,m,good,locality,site.imp fun _ _ hst =>
      ⟨hst.1.trans status,hst.2⟩⟩

/-- Compose all three actual hook calls under their own frames and then the
    generated _Exit contract, retaining every hook's replies through expiry. -/
theorem gameABI {c : ExitCall} (entry : Entry c) {I J T U : Invariant} {a b d : Nat}
    (start : ∀ w, w[3]=⟨64,c.code.setWidth 64⟩ → w[4]=⟨64,c.rsp-8⟩ →
      VM.RegistersKeptBut [0,2,3,4,19] c.args w → I [] w (locked c (ExitSyms.of place_exit)))
    (weak : Hook L tid c I J "__funcs_on_exit" 16 8 (Fn.exit.b8 place_exit) [4] a)
    (fini : Hook L tid c J T "__libc_exit_fini" 17 9 (Fn.exit.b9 place_exit) [4] b)
    (stdio : HookTo L tid c T (fun rs => AfterABI c (Ready tid U rs)) "__stdio_exit" 19 10 (Fn.exit.b10 place_exit) [0,4] d)
    (stack : List (Frame KernelData)) :
    CallsSegment L tid record (Terminal tid c U) (budget a b d) []
      (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem stack) := by
  obtain ⟨v,one,z,s3,s4,first⟩ := exit_entry entry stack
  apply CallsInvariant.steps (fun loc => loc "exit" _ 0 _ func_exit rfl) (StepsN.of_blockStep func_exit one)
  obtain ⟨w,two,kept⟩ := exit_test (m:=locked c (ExitSyms.of place_exit)) (stack:=stack) z
  apply CallsInvariant.steps (fun loc => loc "exit" _ 1 _ func_exit rfl) (StepsN.of_blockStep func_exit two)
  have r3 := (kept.get 3 (by decide) (by decide)).trans s3
  have r4 := (kept.get 4 (by decide) (by decide)).trans s4
  have slot : w[4].get 64-8=c.rsp-16 := by rw [r4,Value.get_mk64]; bv_omega
  have same : VM.RegistersKeptBut [0,2,3,4,19] c.args w := fun i hi =>
    (kept i (by simp_all)).trans (first i hi)
  have hw : AtHook c (I []) w _ := ⟨start w r3 r4 same,r3,
    slot ▸ (ExitProof.locked_kept c _).writable (entry.push (c.rsp-16,8) (by simp)).2⟩
  obtain ⟨args,step,rsp,save⟩ := exit_call7 (stack:=stack) hw.slot
  obtain ⟨_,enter,run⟩ := weak [] w _ hw args rsp save stack
  rw [enter] at step
  apply CallsInvariant.steps (fun loc => loc "exit" _ 7 _ func_exit rfl) (StepsN.of_blockStep func_exit step)
  apply CallsInvariant.bind run
  rintro _ _ ⟨s₁,w,m,rfl,rfl,next⟩
  obtain ⟨args,step,rsp,save⟩ := exit_call8 (stack:=stack) next.slot
  obtain ⟨_,enter,run⟩ := fini _ w m next args rsp save stack
  rw [enter] at step
  apply CallsInvariant.steps (fun loc => loc "exit" _ 8 _ func_exit rfl) (StepsN.of_blockStep func_exit step)
  apply CallsInvariant.bind run
  rintro _ _ ⟨s₂,w,m,rfl,rfl,next⟩
  obtain ⟨args,step,rsp,save⟩ := exit_call9 (stack:=stack) next.slot
  obtain ⟨_,enter,run⟩ := stdio _ w m next args rsp save stack
  rw [enter] at step
  apply CallsInvariant.steps (fun loc => loc "exit" _ 9 _ func_exit rfl) (StepsN.of_blockStep func_exit step)
  apply CallsInvariant.bind run
  rintro _ _ ⟨s₃,w,m,rfl,rfl,next⟩
  exact last L tid next stack

/-- A hook preserving the raw register also meets the final ABI condition. -/
theorem game {c : ExitCall} (entry : Entry c) {I J T U : Invariant} {a b d : Nat}
    (start : ∀ w, w[3]=⟨64,c.code.setWidth 64⟩ → w[4]=⟨64,c.rsp-8⟩ →
      VM.RegistersKeptBut [0,2,3,4,19] c.args w → I [] w (locked c (ExitSyms.of place_exit)))
    (weak : Hook L tid c I J "__funcs_on_exit" 16 8 (Fn.exit.b8 place_exit) [4] a)
    (fini : Hook L tid c J T "__libc_exit_fini" 17 9 (Fn.exit.b9 place_exit) [4] b)
    (stdio : Hook L tid c T (Ready tid U) "__stdio_exit" 19 10 (Fn.exit.b10 place_exit) [0,4] d)
    (stack : List (Frame KernelData)) :
    CallsSegment L tid record (Terminal tid c U) (budget a b d) []
      (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem stack) := by
  apply gameABI L tid entry start weak fini (stack:=stack)
  intro rs w m h a sp kept frames
  obtain ⟨t,ent,run⟩ := stdio rs w m h a sp kept frames
  refine ⟨t,ent,Calls.mapEnd run ?_⟩
  rintro q u ⟨suffix,z,k,rfl,rfl,post⟩
  exact ⟨suffix,z,k,rfl,rfl,post.inv,by change z[3].get 64=_; rw [post.status]; rfl,post.slot⟩

/-- Project the raw game to any observation function, carrying its actual
    reply list existentially through all instruction, syscall and expiry steps. -/
theorem project {Q : Replies → Thread KernelData → Prop} {n raw t} (base : List α)
    (run : CallsSegment L tid record Q n raw t) :
    CallsSegment L tid obs (fun a u => ∃ rs, a=base++callsObserved obs rs ∧ Q rs u)
      n (base++callsObserved obs raw) t := by
  obtain ⟨I,progress,stable,init⟩ := run
  let P := fun j a u => ∃ rs, a=base++callsObserved obs rs ∧ I j rs u
  refine ⟨P,?_,?_,raw,rfl,init⟩
  · rintro j _ u ⟨rs,rfl,hi⟩
    rcases progress j rs u hi with done | ⟨j',v,hj,step,next⟩ |
      ⟨j',args,m,f,F,site,cont,frames,req,hj,keep,step,atSite,ready,every,tail⟩
    · exact .inl ⟨rs,rfl,done⟩
    · exact .inr (.inl ⟨j',v,hj,step,rs,rfl,next⟩)
    · refine .inr (.inr ⟨j',args,m,f,F,site,cont,frames,req,hj,keep,step,atSite,ready,every,?_⟩)
      intro y reg k rep z v atCall answer running
      refine ⟨rs++[(y.machine,.reply rep)],?_,tail y reg k rep z v atCall answer running⟩
      simp [callsObserved,List.append_assoc]
  · rintro loc j _ u file opened st deadline time ⟨rs,rfl,hi⟩ hf ht hs
    exact ⟨rs,rfl,stable loc j rs u file opened st deadline time hi hf ht hs⟩

end
end ProvableZdr.Llama2c.Exit.History
