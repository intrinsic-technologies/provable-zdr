import ProvableZdr.Llama2c.ChatLoop.Output.NewlineSites
import ProvableZdr.Llama2c.ChatLoop.Output.NewlineDirection
import ProvableZdr.Llama2c.ChatLoop.Output.NewlineFrame

namespace ProvableZdr.Llama2c.ChatLoop.Output.Newline
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio

/-- Physical call preconditions and the corresponding returned FILE evidence. -/
inductive Layout (c : Call) (session : Session) (files : List OpenFileSlot) : Prop
  | buffered (room : Putchar.BufferedRoom c) (apart : OutputRetained c.mem stdout files (Putchar.writes c))
  | slow (room : Putchar.SlowBuffer c) (geo : ∀ inner, Putchar.Tail c inner → Overflow.SetupRoom inner files ∧
      OutputRetained inner.mem (Overflow.fp inner) files (Overflow.putWrites inner))
  | writer (first : Bool) (room : Putchar.SlowWrite c first)
      (geo : ∀ inner, Putchar.Tail c inner → Overflow.WriterRoom inner first session files)

/-- Select the real putchar contract. Every return exposes the exact writer
    evidence and ordered history, including EOF after a partial write. -/
private theorem select {c s H files phase} (layout : Layout c s files) (quiet : NoArmedTimer c.mem)
    (inv : StdioInv s (FileHeap.owns H) files phase c.mem) (room : OutputRoom s c.mem 1) :
    ∃ (S : CallsSpec true) (key : S.Ctx) (n : Nat), S.size key≤0 ∧ n≤157 ∧ CallsBudgetAt Img.image "putchar" S 0 n ∧
      S.pre key c.args c.mem ∧ (∀ o rs, S.post key o rs → c.Returns o ∧ o.values[22]=c.args[22] ∧
        StdioInv s (FileHeap.owns H) files phase o.store ∧ outputUsed s o.store ≤ outputUsed s c.mem+1 ∧ Result c o rs) ∧
      (∀ tid u rs, ¬S.exit key tid u rs) ∧ (∀ K tid u rs, ¬S.fault K key tid u rs) := by
  cases layout with
  | buffered h geo =>
    refine ⟨bufferedCalls,c,13,Nat.le_refl _,by decide,bufferedBudget 0,⟨⟨⟨rfl,rfl⟩,h⟩,quiet⟩,?_,
      fun _ _ _ x => x.elim,fun _ _ _ _ x => x.elim⟩
    rintro o _ ⟨post,df,rfl⟩
    exact ⟨post.abi,df,post.preserve h inv geo room,bufferedNewlineCost post h geo,.buffered post⟩
  | slow h geo =>
    refine ⟨slowCalls,c,57,Nat.le_refl _,by decide,slowBudget 0,⟨⟨⟨rfl,rfl⟩,h⟩,quiet⟩,?_,
      fun _ _ _ x => x.elim,fun _ _ _ _ x => x.elim⟩
    rintro o _ ⟨post,df,rfl⟩
    exact ⟨post.1,df,Putchar.slowBufferPreserves post h geo inv room,slowBufferedNewlineCost post h geo inv,.slow post⟩
  | writer first h geo =>
    refine ⟨writerCalls,(c,first),157,Nat.le_refl _,Nat.le_refl _,writerBudget 0,⟨⟨rfl,rfl⟩,h⟩,?_,
      fun _ _ _ x => x.elim,fun _ _ _ _ x => x.elim⟩
    rintro o rs ⟨post,df⟩
    exact ⟨post.1,df,post.preserve h geo inv room,writerNewlineCost post h geo inv,.writer first post⟩

/-- From either EOS block or the trailing LF, return to chat's real caller
    block within 161 decisions. The reported byte count includes pending bytes. -/
theorem game {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {v m session H files phase} (r : Reason) (st : List (Frame KernelData))
    (slot : Musl.Fmt.Region m (word v 4-8) 8) (sep : StackApart m files [(word v 4-8,8)])
    (window : InputWindow session H files phase m) (room : OutputRoom session m 1)
    (quiet : NoArmedTimer m) (task : CallsTaskEntry m tid)
    (layout : ∀ c, Args r v m c → InputWindow session H files phase c.mem → Layout c session files ∧
      (∀ off ∈ [8,16], Protected c (stdin+off) 8))
    (b : Nat) (next : ∀ c o rs, Args r v m c → Result c o rs → c.Returns o →
      word o.values 4=word v 4 → word o.values 15=nextToken r v → o.values[22]=v[22] →
      InputWindow session H files phase o.store → outputUsed session o.store ≤ outputUsed session m+1 →
      CallsTaskEntry o.store tid → CallsSegment L tid obs Q b (acc++callsObserved obs rs) (after_ r o.values o.store st)) :
    CallsSegment L tid obs Q (161+b) acc (start r v m st) := by
  obtain ⟨c,⟨j,cap,path⟩,args⟩ := toCall r v m st slot
  have fr : KeptBytes m c.mem [(word v 4-8,8)] := args.mem ▸ KeptBytes.store _ _ _
  have win := window.afterWrites fr sep
  have cost := costOfRoom window.1.budget (fun _ => sep.outputRoom fr window.1)
  have atRoom := sep.outputRoom fr window.1 room
  obtain ⟨_,eq⟩ := fr.eq
  have current : CallsTaskEntry c.mem tid := task.of_tasks (by rw [eq]) (by rw [eq])
  obtain ⟨geometry,input⟩ := layout c args win
  obtain ⟨S,key,n,size,price,budget,pre,post,exit_,fault⟩ := select geometry (eq ▸ quiet) win.1 atRoom
  obtain ⟨t,entered,run⟩ := budget key _ _ size pre (frames r st)
  obtain rfl := Option.some.inj (entered.symm.trans (entry r c st))
  have tail_ := Calls.resumeOrStop (Q:=Q) (b:=b) (run K L tid current.current current.alone α obs acc) current
    (fun o rs out afterTask => by
      obtain ⟨abi,df,inv,charge,evidence⟩ := post o rs out
      have sp : word o.values 4=word v 4 := by rw [abi.2.1,args.rsp]; bv_omega
      exact ⟨_,resume args abi st,next c o rs args evidence abi sp (abi.2.2.2.2.2.2.2.1.trans args.token)
        (df.trans args.df) ⟨inv,(evidence.load (by decide) (input 8 (by simp))).trans
          (win.2.trans (evidence.load (by decide) (input 16 (by simp))).symm)⟩ (Nat.le_trans charge (Nat.add_le_add_right cost 1)) afterTask⟩)
    (fun u rs _ e => (exit_ _ u rs e).elim) (fun u rs _ e => (fault _ _ u rs e).elim)
  apply (CallsInvariant.steps (fun loc => ?_) path tail_).mono (by omega)
  cases r with
  | eos s => cases s with
    | initial => exact loc "chat" _ 21 _ ForwardSite.lookup rfl
    | subsequent => exact loc "chat" _ 44 _ ForwardSite.lookup rfl
  | trailing => exact loc "chat" _ 46 _ ForwardSite.lookup rfl

end ProvableZdr.Llama2c.ChatLoop.Output.Newline
