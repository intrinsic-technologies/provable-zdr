import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.ScannerBlocks

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c.Main.BuildTokenizerSampler Llama2c.ChatLoop Parts.Chat
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private structure SafeCursor (t : Thread KernelData) : Prop where
  body : BodyKeeps t.cursor.body
  callers : ChatFrames t.stack

private theorem pushed {st f} (s : ScanSymbol f) (h : ChatFrames st) (k pc) :
    ChatFrames (.call f k pc :: st) := by
  intro fr hit
  rcases List.mem_cons.mp hit with rfl | rest
  · exact ⟨_,_,_,rfl,s.member,s.reach _⟩
  · exact h fr rest

private theorem enterBlock {f k args m st u} (stOk : ChatFrames st)
    (h : Thread.enter scannerImage f k args m st = some u) :
    Thread.enter Img.image f k args m st = some u ∧ SafeCursor u := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enter_eq_some h
  obtain ⟨mem,full⟩ := scannerFunc found
  exact ⟨Thread.enter_of_blocks full block .., (ScanSymbols.get mem).writes full block,stOk⟩

private theorem enterFn {f args m st u} (stOk : ChatFrames st)
    (h : Thread.enterFn scannerImage f args m st = some u) :
    Thread.enterFn Img.image f args m st = some u ∧ SafeCursor u := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some h
  obtain ⟨mem,full⟩ := scannerFunc found
  rw [Thread.enterFn_of_func full]
  exact ⟨Thread.enter_of_blocks full block .., (ScanSymbols.get mem).writes full block,stOk⟩

private theorem enterAt {addr args m st u} (stOk : ChatFrames st)
    (h : Thread.enterAt scannerImage addr args m st = some u) :
    Thread.enterAt Img.image addr args m st = some u ∧ SafeCursor u := by
  unfold Thread.enterAt at h ⊢
  change (match Img.image.fnAt addr with | none => none | some f => _) = some u at h
  split at h
  · contradiction
  · next f eq => rw [eq]; exact enterFn stOk h

private theorem transfer {f b st u} (s : ScanSymbol f) (stOk : ChatFrames st)
    (tr : Transfer Value KernelData Target Target.sig Reg.count)
    (h : Thread.transfer scannerImage f b st tr = .next u) :
    Thread.transfer Img.image f b st tr = .next u ∧ SafeCursor u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases st with
    | nil => contradiction
    | cons fr rest =>
      obtain ⟨g,k,pc,rfl,_,_⟩ := stOk fr List.mem_cons_self
      simp only [Thread.transfer_returned,Thread.ret_call] at h ⊢
      split at h
      · rename_i accepted
        simp only [accepted,ite_true,Thread.Outcome.ofOption_eq_next] at h ⊢
        exact enterBlock (fun a ha => stOk a (List.mem_cons_of_mem _ ha)) h
      · contradiction
  | jump loc =>
    obtain ⟨target,args,m⟩ := loc
    cases target <;> try simp only [Thread.transfer_jump_local,Thread.transfer_jump_fn,Thread.transfer_jump_dyn,
      Thread.Outcome.ofOption_eq_next] at h ⊢
    all_goals first | exact enterBlock stOk h | exact enterFn stOk h | exact enterAt stOk h | contradiction | skip
    simp only [Thread.transfer_jump_sigreturn] at h
    split at h <;> contradiction
  | call loc ret =>
    obtain ⟨target,args,m⟩ := loc
    obtain @⟨_,dest,_,_,pc⟩ := ret
    cases dest with
    | «local» k =>
      have nextFrames := pushed s stOk k pc
      cases target <;> try simp only [Thread.transfer_call_local,Thread.transfer_call_fn,Thread.transfer_call_dyn,
        Thread.Outcome.ofOption_eq_next] at h ⊢
      all_goals first | exact enterBlock nextFrames h | exact enterFn nextFrames h | exact enterAt nextFrames h | contradiction
    | _ => cases target <;> contradiction

private theorem scanStep {a b : Thread KernelData} (safe : SafeCursor a)
    (apart : Basic.Space.FilesApart a.cursor.store) (go : a.step scannerImage = .next b) :
    a.step Img.image = .next b ∧ SafeCursor b := by
  obtain ⟨F,hit⟩ := Thread.step_func go (by simp)
  obtain ⟨member,full⟩ := scannerFunc hit
  by_cases inner : a.index + 1 < (F.counts a.label).length
  · rw [Thread.step_inside hit inner] at go
    rw [Thread.step_inside full inner]
    rw [show scannerImage.code = Img.image.code from rfl] at go
    split at go
    · rename_i c adv
      cases go
      exact ⟨rfl,(safe.body.advance adv (show Files a.cursor.store a.cursor.store from
        ⟨apart,rfl,fun _ _ _ _ => rfl⟩)).1,safe.callers⟩
    · contradiction
  · rw [Thread.step_last hit inner] at go
    rw [Thread.step_last full inner]
    exact transfer (ScanSymbols.get member) safe.callers _ go

private theorem scanWalk {n t u} (steps : StepsN scannerImage n t u) (safe : SafeCursor t)
    (apart : Basic.Space.FilesApart t.cursor.store) :
    Walk n (t.withStack (t.stack ++ mainCaller)) (u.withStack (u.stack ++ mainCaller)) := by
  induction steps with
  | zero => exact .done _
  | @succ n a b c go tail ih =>
    obtain ⟨step,next⟩ := scanStep safe apart go
    obtain ⟨_,hit⟩ := Thread.step_func go (by simp)
    have sym := ScanSymbols.get (scannerFunc hit).1
    refine .step ⟨sym.member,sym.reach _,⟨_,rfl,safe.callers⟩,sym.inner,?_⟩ safe.body
      (Thread.step_append_next step _) (ih next (safe.body.next (show Files a.cursor.store a.cursor.store from
        ⟨apart,rfl,fun _ _ _ _ => rfl⟩) step).1)
    intro base state pos
    obtain ⟨e,found,rip⟩ := pos.rip
    rw [rip]
    exact sym.pc found _

theorem walkFromFinish {s : Compute.Greedy.Site} {v m n u}
    (steps : StepsN scannerImage n ((s.atPhase .finish Img.place_chat v m).withStack []) u)
    (apart : Basic.Space.FilesApart m) :
    Walk n ((s.atPhase .finish Img.place_chat v m).withStack mainCaller) (u.withStack (u.stack ++ mainCaller)) := by
  apply scanWalk steps _ apart
  constructor
  · exact writes_chat (s.label .finish) _ (by cases s <;> rfl)
  · intro fr h; cases h

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
