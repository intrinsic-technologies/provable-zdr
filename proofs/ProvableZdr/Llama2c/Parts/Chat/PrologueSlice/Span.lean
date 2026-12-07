import ProvableZdr.Llama2c.Parts.Chat.PrologueSlice.Point
import ProvableZdr.Llama2c.Parts.Chat.PrologueSlice.Walk

namespace ProvableZdr.Llama2c.Parts.Chat.PrologueSlice
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

abbrev Handoff (l : Launch) (ds : List Decision) (H : HeapState) (p : List Decision) (x : State Img.image) :=
  NativeSlice l ds H p x ∨ ∃ s, StageAt l ds H s p x

theorem flatten {l ds H p x} (slice : ChatSlice l ds (ChatReachedPoint l ds H) (Handoff l ds H) p x) :
    NativeSlice l ds H p x := by
  obtain ⟨R,start,step⟩ := slice
  refine ⟨fun q z => R q z ∨ NativeSlice l ds H q z,Or.inl start,?_⟩
  rintro q z (h | ⟨S,h,turn⟩)
  · refine ⟨(step h).1,?_⟩
    intro d y before go effects
    rcases (step h).2 before go effects with a | (a | arrived)
    · exact .inl (.inl a)
    · exact .inl (.inr a)
    · exact .inr arrived
  · refine ⟨(turn h).1,?_⟩
    intro d y before go effects
    rcases (turn h).2 before go effects with a | arrived
    · exact .inl (.inr ⟨S,a,@turn⟩)
    · exact .inr arrived

structure Prefix (l : Launch) (ds base turns : List Decision) (x : State Img.image) : Prop where
  exhausted : (Ladder.trace P l.initial ((ds ++ base) ++ turns)).ending = .exhausted
  atX : atPrefix l ((ds ++ base) ++ turns) = x.machine
  phys : Llama2c.ChatLoop.ChatPhysInv l x.machine
  agrees : Agrees Img.instrs.lifting x
  ordinary : OrdinaryTravel.NoEntry l (ds ++ base) ((ds ++ base) ++ turns)

theorem Prefix.next {l ds base turns x y d} (h : Prefix l ds base turns x)
    (away : ¬publicAt l ((ds ++ base) ++ turns)) (phys : Llama2c.ChatLoop.ChatPhysInv l y.machine)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) :
    Prefix l ds base (turns ++ [d]) y := by
  have path := rowPrefixNext h.exhausted (h.atX.symm ▸ (step_next go).1)
  refine ⟨by simpa only [List.append_assoc] using path.1,
    by simpa only [List.append_assoc] using path.2,phys,h.agrees.of_step Img.instrs.runRule go,?_⟩
  rw [←List.append_assoc]
  intro e left right lt
  simp only [List.length_append,List.length_singleton] at lt
  have le := List.prefix_of_prefix_length_le right (List.prefix_append ((ds ++ base) ++ turns) [d])
    (by simp only [List.length_append]; omega)
  by_cases eq : e.length = ((ds ++ base) ++ turns).length
  · obtain rfl := le.eq_of_length_le (by omega)
    exact away
  · exact h.ordinary e left le (by have := le.length_le; omega)

theorem Prefix.start {l ds p x} (ex : (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted)
    (atX : atPrefix l (ds ++ p) = x.machine) (phys : Llama2c.ChatLoop.ChatPhysInv l x.machine)
    (ag : Agrees Img.instrs.lifting x) : Prefix l ds p [] x :=
  by
    refine ⟨by simpa using ex,by simpa using atX,phys,ag,?_⟩
    simp only [List.append_nil]
    intro _ left _ lt
    exact (Nat.not_lt_of_ge left.length_le lt).elim

/-- Follow the remaining instructions across schedules and expiries. The final instruction hands its
    actual running thread and retimed store to the continuation. -/
theorem leg {l ds H base x start target J fixed visits rs} (cut : CutState l .chat ds H)
    (locality : ChatPureLocal) (root : Prefix l ds base [] x) (run : Running x l.tid start)
    (walk : Walk start target) (different : start ≠ target)
    (paid : ChatPaid l ds (ds ++ base) J fixed visits)
    (cap : paidPageCap fixed visits ≤ chatPageCap 512)
    (history : NativeReplies l ds (ds ++ base) rs)
    (finish : ∀ {turns y m}, Prefix l ds base turns y → Running y l.tid (target.withStore m) →
      TimersExpired target.cursor.store m → NativeReplies l ds ((ds ++ base) ++ turns) rs →
      Handoff l ds H (base ++ turns) y) : NativeSlice l ds H base x := by
  apply flatten
  let R : ChatPred := fun q z => ∃ turns u v m, q = base ++ turns ∧ Prefix l ds base turns z ∧
    NativeReplies l ds ((ds ++ base) ++ turns) rs ∧ Running z l.tid u ∧
    TimersExpired target.cursor.store m ∧ u.fn = "chat" ∧ u.stack = mainCaller ∧
    Img.Fn.chat.code.firsts.get u.label + u.index < 22 ∧
    BodyKeeps u.cursor.body ∧ ExpiryLocal Img.code u.cursor.body ∧ u.step Img.image = .next v ∧
    Walk v (target.withStore m)
  refine ⟨R,?_,?_⟩
  · cases walk with
    | done => exact (different rfl).elim
    | step fn stack pc keeps loc go rest =>
      exact ⟨[],_,_,_,(List.append_nil _).symm,root,by simpa using history,run,.refl _,fn,stack,pc,keeps,loc,go,
        (LinuxUserProofs.VM.Thread.withStore_eq_self rfl).symm ▸ rest⟩
  rintro q z ⟨turns,u,v,m,rfl,h,hist,ru,times,fn,stack,pc,keeps,loc,step,rest⟩
  have rel := running_relation h.agrees ru
  have away := chatNonpublic (h.atX ▸ rel) fn
  have nogap := OrdinaryTravel.noReturn h.ordinary (OrdinaryTravel.OutsideHeap.noCrossing (paid.closed.receipts.closed cut.closed))
  have closed := paid.closed.gap (List.prefix_append ..) h.ordinary
  have writes : ChatWrites l z := by
    intro y i w w' rw_ move go
    cases rw_.thread_eq ru
    obtain ⟨_,go',after,_⟩ := Img.instrs.run_step move h.agrees ru i
    rw [go] at go'
    cases go'
    have m' := (running_relation (h.agrees.of_step Img.instrs.runRule go) after).store
    have files : Files z.machine.external u.cursor.store := by
      rw [rel.store]
      exact And.intro h.phys.kernel.filesApart (And.intro rfl (fun _ _ _ _ => rfl))
    unfold Ladder.FileSystemUnchanged
    rw [←m']
    exact (keeps.next files move).2
  refine ⟨ordinaryPoint h.agrees ru (by simpa only [List.append_assoc] using h.atX) fn
    (by simpa only [List.append_assoc] using closed) rfl paid nogap cap
    (walkDecode h.agrees ru fn pc) writes stack locality,?_⟩
  intro d y _ go _
  rcases h.agrees.lone_running Img.instrs ru h.phys.only step d with reject|⟨rfl,sched⟩|
    ⟨i,y',rfl,actual,rv,ag,_,_⟩|⟨file,answers,rfl,_⟩|⟨pid,rfl,_⟩|⟨id,event,rfl,_⟩|⟨_,rfl,_⟩
  · rw [reject] at go; cases go
  · rw [sched] at go; cases go
    exact .inl ⟨turns ++ [_],u,v,m,List.append_assoc ..,h.next away h.phys sched,
      by simpa only [List.append_assoc,replyAfter] using hist.step (.schedule _),
      ru,times,fn,stack,pc,keeps,loc,step,rest⟩
  · rw [go] at actual; cases actual
    have mem := thread_step_store step
    have pages := threadNextPage step
    rw [rel.store,(running_relation ag rv).store] at mem pages
    have next := h.next away (h.phys.of_userStep mem pages (writes ru step go)) go
    have after : NativeReplies l ds ((ds ++ base) ++ (turns ++ [.run i])) rs := by
      simpa only [List.append_assoc,replyAfter] using hist.step (.run i)
    cases rest with
    | done =>
      exact .inr (by simpa only [List.append_assoc] using finish next rv times after)
    | step newFn newStack newPC body local_ newStep tail =>
      exact .inl ⟨turns ++ [_],_,_,m,List.append_assoc ..,next,after,rv,times,
        newFn,newStack,newPC,body,local_,newStep,tail⟩
  · rcases h.agrees.trigger_every file answers with reject|⟨opened,st,dl,tm,found,type_,armed,fired,_⟩
    · rw [reject] at go; cases go
    rw [fired] at go; cases go
    have openFiles : v.cursor.store.openFiles = u.cursor.store.openFiles := by rw [thread_step_store step]
    have same : m.openFiles = z.machine.external.openFiles := rest.files.trans (openFiles.trans (congrArg KernelData.openFiles rel.store))
    have moved := stepExpiredOfLocal loc step file st dl tm
    have run' := ru.expired file st dl tm
    rw [←rel.store] at run'
    exact .inl ⟨turns ++ [_],_,_,expiredKernel m file st dl tm,List.append_assoc ..,
      h.next away (h.phys.of_expiry h.agrees fired) fired,
      by simpa only [List.append_assoc,replyAfter] using hist.step (.trigger file answers),
      run',times.appendExpiry tm (same ▸ found) type_ armed,fn,stack,pc,keeps,loc,moved,
      rest.expire file st dl tm⟩
  · have bad := engine_reap_noExternalZombie (p := P) pid h.phys.noExternalZombie
    rw [(step_next go).1] at bad; cases bad
  · have bad := engine_network_absent (p := P) id event (h.phys.kernel.socketAbsent id)
    rw [(step_next go).1] at bad; cases bad
  · exact (externalPipeEnd_ne_next go).elim

end ProvableZdr.Llama2c.Parts.Chat.PrologueSlice
