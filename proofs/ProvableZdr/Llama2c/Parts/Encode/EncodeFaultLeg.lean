import ProvableZdr.Llama2c.Parts.Encode.EncodeTransport.Account

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

namespace EncodeFaultLeg

open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

private theorem timersTrans {a b c : KernelData} (ab : TimersExpired a b) (bc : TimersExpired b c) :
    TimersExpired a c := by
  induction ab with
  | refl => exact bc
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih bc)

private theorem nullAfter {l u m} (h : NullEnd l u) (t : TimersExpired u.cursor.store m) :
    NullEnd l (u.withStore m) :=
  ⟨h.1, h.2.1, fun k since task => h.2.2 k (timersTrans t since) task⟩

/-- The run decision at a certified store fault always emits its trap. -/
private theorem noQuietRun {x : State Img.image} {tid u y i}
    (ag : Agrees Img.instrs.lifting x) (ru : Running x tid u)
    (f : StoreFaultThread Img.instrs.knows Img.image tid u) :
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) ≠ .next y [] := by
  intro go
  by_cases clear : f.task.clearChildTid = 0
  · obtain ⟨_, go', _⟩ := f.retired ag ru clear i
    have h := go.symm.trans go'
    cases h
  · obtain ⟨_, go', _⟩ := f.staged ag ru clear i
    have h := go.symm.trans go'
    cases h

/-- The fault cursor is at one of the three ordinary encode store sites. -/
private theorem faultPC {u : Thread KernelData} {rip : BitVec 64}
    (pcAt : Thread.pc Img.image u = some rip)
    (sites : Llama2c.BuildTokenizer.Encode.FaultAt 0x404a04 2 u ∨
      Llama2c.BuildTokenizer.Encode.FaultAt 0x404817 5 u ∨ Llama2c.BuildTokenizer.Encode.FaultAt 0x4048fe 2 u) :
    MallocReach.ordinaryPC rip = true := by
  rcases sites with h | h | h <;>
    · rw [← Option.some.inj (h.pcAt.symm.trans pcAt)]
      decide

end EncodeFaultLeg

/-- Retain the exact fault cursor and account under scheduling and timer decisions. -/
theorem encodeFaultLeg {l ds H} (cut : CutState l .chat ds H)
    (pureLocal : ChatPureLocal) (expiry : FaultExpiry l) : FaultLeg l ds H := by
  rintro p x ⟨J, fixed, visits, u, acct, cap, run, null⟩
  refine ⟨FaultPoint l ds, ⟨J, fixed, visits, u, acct, cap, run, null⟩, ?_⟩
  rintro q z ⟨J, fixed, visits, u, acct, cap, ru, null⟩
  obtain ⟨store, -, -, pcAt⟩ := acct.agrees.running ru
  have task : CallsTaskEntry u.cursor.store l.tid := store ▸ ⟨ru.current, acct.phys.only⟩
  have same : u.withStore u.cursor.store = u := Thread.withStore_eq_self rfl
  obtain ⟨⟨f⟩, sites⟩ := null.2.2 u.cursor.store (.refl _) task
  rw [same] at f sites
  have noRun : ∀ {i y}, (linuxUserVM Img.image Img.instrs.knows).step z (.run i) ≠ .next y [] :=
    EncodeFaultLeg.noQuietRun acct.agrees ru f
  have pc : Llama2c.Main.BuildTokenizerSampler.MallocReach.ordinaryPC z.machine.RIP = true :=
    EncodeFaultLeg.faultPC pcAt sites
  have away : ¬ Llama2c.Main.BuildTokenizerSampler.publicAt l (ds ++ q) :=
    Llama2c.Main.BuildTokenizerSampler.MallocReach.noPublic (acct.machine ▸ pc)
  have member : Certificates.ChatCode.RegisteredExt.chatAllocMember u.fn := by
    rw [null.1]; exact Or.inl (by decide)
  have reach : Certificates.ChatCode.ReachExt.chatReach u.fn u.label := by
    rw [null.1, Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore (by decide)]
    trivial
  have inside : u.fn ≠ "main" := by rw [null.1]; decide
  have decode : ChatDecode l z := fun _ go => (noRun go).elim
  have writes : ChatWrites l z := fun _ _ go => (noRun go).elim
  refine ⟨EncodeTransport.reachedPointOf acct cap ru member reach null.2.1 inside pc decode writes pureLocal, ?_⟩
  intro d y _ go _
  obtain ⟨tk, found, user⟩ := ru.user
  cases d with
  | run i => exact (noRun go).elim
  | schedule t =>
    by_cases ht : t = l.tid
    · subst ht
      have sched := acct.agrees.schedule_current ru.current found (.inl user)
      have nextAcct := EncodeTransport.accountNext cut acct away acct.phys sched (fun _ => rfl)
      rw [sched] at go
      cases go
      exact .inl ⟨J, fixed, visits, u, nextAcct, cap, ru, null⟩
    · cases other : z.machine.external.task? t with
      | none => rw [vm_reject (engine_schedule_absent other)] at go; cases go
      | some tk' => exact (ht (acct.phys.only t tk' other)).elim
  | reply answers =>
    rw [vm_reject (engine_reply_user answers ru.current found user)] at go; cases go
  | resume t answers =>
    have rejected : (linuxUserVM Img.image Img.instrs.knows).step z (.resume t answers) = .reject := by
      refine vm_reject (engine_resume_notBlocked t answers ?_)
      intro task' found' entry wait blocked
      obtain rfl := acct.phys.only t task' found'
      rw [found] at found'
      cases found'
      rw [user] at blocked
      exact nomatch blocked
    rw [rejected] at go; cases go
  | trigger file answers =>
    rcases acct.agrees.trigger_every file answers with reject |
      ⟨opened, st, dl, tm, opens, type_, armed, fired, _⟩
    · rw [reject] at go; cases go
    have nextAcct := EncodeTransport.accountNext cut acct away
      (acct.phys.of_expiry acct.agrees fired) fired (fun _ => rfl)
    rw [fired] at go; cases go
    have run' := ru.expired file st dl tm
    rw [← store] at run'
    have elapsed : TimersExpired u.cursor.store (expiredKernel u.cursor.store file st dl tm) :=
      (TimersExpired.refl _).appendExpiry tm (store ▸ opens) type_ armed
    exact .inl ⟨J, fixed, visits, _, nextAcct, cap, run', EncodeFaultLeg.nullAfter null elapsed⟩
  | reapExternal pid =>
    have bad := engine_reap_noExternalZombie (p := P) pid acct.phys.noExternalZombie
    rw [(step_next go).1] at bad; cases bad
  | network id event =>
    have bad := engine_network_absent (p := P) id event (acct.phys.kernel.socketAbsent id)
    rw [(step_next go).1] at bad; cases bad
  | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim

end ProvableZdr.Llama2c.Parts.Encode
