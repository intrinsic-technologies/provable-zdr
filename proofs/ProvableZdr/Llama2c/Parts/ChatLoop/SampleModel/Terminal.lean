import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Path
import ProvableZdr.Llama2c.Parts.Chat.WalkExternalStep.Fault
import ProvableZdr.Llama2c.Certificates.ChatCode.ReplayLocality

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

set_option maxRecDepth 20000

private theorem appendGap {l base front tail} (left : NoReturn l base front)
    (right : NoReturn l (base ++ front) tail) : NoReturn l base (front ++ tail) := by
  intro entry stop rest eq later n
  rw [←List.append_assoc] at eq
  by_cases old : stop.length ≤ (base ++ front).length
  · have sub := List.prefix_of_prefix_length_le (show stop <+: (base ++ front) ++ tail from ⟨rest,eq.symm⟩)
      (List.prefix_append (base ++ front) tail) old
    obtain ⟨extra,split⟩ := sub
    exact left entry stop extra split.symm later n
  · exact right entry stop rest eq (by omega) n

private theorem idle {l ds H J visits p x y d} (cut : CutState l .chat ds H)
    (c : Cursor l ds J visits p x) (pc : MallocReach.ordinaryPC x.machine.RIP = true)
    (phys : Llama2c.ChatLoop.ChatPhysInv l y.machine) (idle : ∀ a, d ≠ .reply a)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) :
    Cursor l ds J visits (p ++ [d]) y := by
  have away := MallocReach.noPublic (l := l) (now := ds ++ p) (c.machine ▸ pc)
  have ordinary : OrdinaryTravel.NoEntry l (ds ++ p) ((ds ++ p) ++ [d]) := by
    intro q lo hi len
    obtain rfl := lo.eq_of_length_le (by simp only [List.length_append,List.length_singleton] at len ⊢; omega)
    exact away
  have gap := OrdinaryTravel.noReturn ordinary (OrdinaryTravel.OutsideHeap.noCrossing (c.closed.receipts.closed cut.closed))
  have walked := rowPrefixNext c.exhausted (c.machine.symm ▸ (step_next go).1)
  obtain ⟨rs,hist,valid⟩ := c.history
  have after := hist.step d
  have same : replyAfter rs (atPrefix l (ds ++ p)) d = rs := by cases d <;> first | rfl | exact (idle _ rfl).elim
  obtain ⟨a,turns,split,paid,prev⟩ := c.anchor
  refine ⟨by simpa only [List.append_assoc] using walked.1,by simpa only [List.append_assoc] using walked.2,
    c.agrees.of_step Img.instrs.runRule go,phys,⟨rs,?_,valid⟩,
    ⟨a,turns ++ [d],by rw [split,List.append_assoc],paid,?_⟩,?_,?_⟩
  · simpa only [same,List.append_assoc] using after
  · apply appendGap prev
    simpa only [List.append_assoc,← split] using gap
  · intro K fixed k log
    exact c.pages K fixed k (receiptsBeforeGap (by simpa only [List.append_assoc] using log) gap)
  · simpa only [List.append_assoc] using c.closed.gap (List.prefix_append ..) ordinary

theorem Ordinary.store {u} (labels : Ordinary u) (m : KernelData) : Ordinary (u.withStore m) :=
  ⟨labels.member,labels.reach,labels.stack,labels.inner,fun h => labels.pc ((ThreadAt.withStore _).mp h)⟩

private theorem localBody {u root s} (labels : Ordinary u) (rel : ThreadAt Img.instrs root u s) :
    ExpiryLocal Img.code u.cursor.body := by
  obtain ⟨e,found,⟨body,block⟩,is,_,pos,bodyEq,_⟩ := rel
  have loc := Certificates.ChatCode.ReplayLocality.chatBlockLocal labels.member found labels.reach block
  rw [←((Img.instrs.fn _ _ found).block _ _ block).block] at loc
  have tail := residual_local loc u.index
  rw [pos] at tail
  exact bodyEq.symm ▸ tail

theorem terminal {l ds H J visits p x dest u rs} (cut : CutState l .chat ds H)
    (expiry : FaultExpiry l) (c : Cursor l ds J visits p x) (run : Running x l.tid u)
    (f : ChatFault l Img.instrs.knows l.tid u rs) (labels : Ordinary u) :
    Chunk .pure l ds J visits dest p x := by
  let live : ChatPred := fun p x => Cursor l ds J visits p x ∧
    ∃ u, Running x l.tid u ∧ ChatFault l Img.instrs.knows l.tid u rs ∧ Ordinary u
  refine ⟨live,⟨c,u,run,f,labels⟩,?_⟩
  rintro q z ⟨cur,v,rv,fault,known⟩
  have rel := running_relation cur.agrees rv
  have pc := known.pc rel.boundary
  have loc := localBody known rel.boundary
  have state : Chat.WalkExternalStep.ChatFaultState l z :=
    ⟨cur.phys.safe,cur.phys.pipe,cur.agrees,cur.phys.only,cur.phys.kernel.quiet,cur.phys.kernel.taskProcess,
     cur.phys.kernel.socketAbsent,cur.phys.kernel.low,cur.phys.kernel.armedBound,v,rs,rv,fault,loc⟩
  have noSys {e} (pend : ∃ tk, z.machine.external.task? l.tid = some tk ∧ tk.phase = .syscall e) : False := by
    obtain ⟨a,found,user⟩ := rv.user
    obtain ⟨b,hit,sys⟩ := pend
    cases Option.some.inj (found.symm.trans hit)
    rw [user] at sys
    cases sys
  have gstuck : v.step Img.image = .stuck := (Classical.choice fault.2.1).site.stuck
  have noRun {i y} (go : (linuxUserVM Img.image Img.instrs.knows).step z (.run i) = .next y []) : False := by
    cases state.run i with
    | exited actual done_ _ _ _ => rw [go] at actual; cases actual; cases done_
    | staged actual _ _ _ _ nonempty => rw [go] at actual; cases actual; exact nonempty rfl
  refine ⟨⟨cur,⟨⟨?_,pc,?_⟩,fun _ pp => (noSys pp.2.1).elim,fun _ _ _ pp => (noSys pp).elim,
    fun {_ i _} _ _ => state.observed i,?_,.inl ⟨v,rv⟩,fun _ go => (noRun go).elim⟩⟩,?_⟩
  · intro k actual
    cases rv.thread_eq actual
    exact ⟨known.member,known.reach,known.stack⟩
  · intro out back
    exact known.inner (congrArg Thread.fn (rv.thread_eq back))
  · intro y i a b actual go _
    cases rv.thread_eq actual
    rw [gstuck] at go
    cases go
  · intro d y _ go _
    by_cases timer : ∃ file ans, d = .trigger file ans
    · obtain ⟨file,ans,rfl⟩ := timer
      rcases cur.agrees.trigger_every file ans with reject | ⟨opened,st,dl,tm,found,kind,armed,fired,_⟩
      · rw [reject] at go; cases go
      rw [fired] at go; cases go
      have moved := expiry loc (rel.store ▸ rv.current) (rel.store ▸ cur.phys.kernel.low) fault file st dl tm
      exact .inl ⟨idle cut cur pc (cur.phys.of_expiry cur.agrees fired) (by intro a h; cases h) fired,
        _,rv.expired file st dl tm,by simpa only [rel.store] using moved,known.store _⟩
    by_cases running : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := running
      exact (noRun go).elim
    rcases state.other (fun f a h => timer ⟨f,a,h⟩) (fun i h => running ⟨i,h⟩)
        (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact externalPipeEnd_ne_next go) with reject | ⟨tid,rfl,_⟩
    · rw [(step_next go).1] at reject; cases reject
    obtain ⟨task,hit,user⟩ := rv.user
    by_cases eq : tid = l.tid
    · subst tid
      have same := cur.agrees.schedule_current rv.current hit (.inl user)
      rw [same] at go; cases go
      exact .inl ⟨idle cut cur pc cur.phys (by intro a h; cases h) same,v,rv,fault,known⟩
    · have absent : z.machine.external.task? tid = none := by
        cases hit' : z.machine.external.task? tid with
        | none => rfl
        | some tk => exact (eq (cur.phys.only _ _ hit')).elim
      have bad := engine_schedule_absent (p := P) absent
      rw [(step_next go).1] at bad; cases bad

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
