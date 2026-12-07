import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeRead
import ProvableZdr.Gate.Contracts.Wire.AttestCopyAnswers

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire

private def decodeByte (a : Answer) : SysM UInt8 := do
  let .value x := a | throw (.input .invalid)
  if x ≥ 256 then throw (.input .invalid)
  return UInt8.ofNat x

private theorem decoded_bytes (items : List Answer) (ctx : Context) :
    AttestPacketResult (fun bs c => c = ctx ∧ bs.length = items.length)
      ((items.mapM decodeByte).run ctx) := by
  induction items with
  | nil => exact .accepted _ _ ⟨rfl,rfl⟩
  | cons a xs ih =>
    rw [List.mapM_cons,StateT.run_bind]
    have item : AttestPacketResult (fun _ c => c = ctx) ((decodeByte a).run ctx) := by
      cases a <;> try exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
      rename_i x
      by_cases large : x ≥ 256
      · simp only [decodeByte,ite_eq_left large]
        exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
      · simp [decodeByte,large]
        exact .accepted _ _ rfl
    apply item.bind
    rintro b c rfl
    rw [StateT.run_bind]
    apply ih.bind
    rintro bs c ⟨rfl,len⟩
    exact .accepted _ _ ⟨rfl,by simpa using len⟩

local macro "readDraw" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Getrandom `LinuxUser.Syscalls.Getrandom.readBytes)

/-- The chosen entropy byte list has exactly the requested count; malformed
or truncated packets cannot request a stack-growth retry. -/
private theorem read_draw (count : Nat) (ctx : Context) :
    AttestPacketResult (fun bs c => bs.length = count ∧ c = {ctx with answers := ctx.answers.drop count})
      ((readDraw count).run ctx) := by
  -- lean-x86: `readBytes` takes the answers with `readAnswers`, then decodes them.
  change AttestPacketResult _ ((do
    let items ← (do
      let c ← get
      let items := c.answers.take count
      if items.length != count then throw (.input .missing)
      set {c with answers := c.answers.drop count}
      return items : SysM (List Answer))
    let bytes ← items.mapM decodeByte
    return bytes : SysM (List UInt8)).run ctx)
  rw [StateT.run_bind]
  apply AttestPacketResult.bind
    (p := fun items c => items.length = count ∧ c = {ctx with answers := ctx.answers.drop count})
  · change AttestPacketResult _ ((do
      if (ctx.answers.take count).length != count then throw (.input .missing)
      set {ctx with answers := ctx.answers.drop count}
      return ctx.answers.take count : SysM (List Answer)).run ctx)
    by_cases enough : (ctx.answers.take count).length = count
    · simp only [enough,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
      exact .accepted _ _ ⟨enough,rfl⟩
    · simp only [bne_iff_ne.mpr enough,↓reduceIte]
      exact .refused .missing (by intro _ _ _ _ eq; cases eq)
  · rintro items c ⟨len,rfl⟩
    try dsimp only
    have decoded := decoded_bytes items {ctx with answers := ctx.answers.drop count}
    revert decoded
    generalize (items.mapM decodeByte).run {ctx with answers := ctx.answers.drop count} = r
    rintro (⟨e,stable⟩ | ⟨bs,c,⟨rfl,blen⟩⟩)
    · exact .refused e stable
    · exact .accepted _ _ ⟨blen.trans len,rfl⟩

private theorem checked_short (ctx : Context) (n : Nat) :
    AttestPacketResult (fun _ c => ∃ rest, c = {ctx with answers := rest})
      ((checkShortCopyFault 0 n).run ctx) := by
  unfold checkShortCopyFault
  split
  · cases ctx with
    | mk k answers evs g cpu =>
      cases answers with
      | nil => exact .refused .missing (by intro _ _ _ _ eq; cases eq)
      | cons a rest =>
        cases a <;> try exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
        rename_i error
        change AttestPacketResult _ ((if error != Errno.EFAULT then throw (.input .invalid) else pure () : SysM Unit).run _)
        split
        · exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
        · exact .accepted _ _ ⟨_,rfl⟩
  · exact .accepted _ _ ⟨_,rfl⟩

/-- A draw may set readiness and write a prefix of the user buffer. For an
accepted packet these are the complete visible effects of the handler. -/
def AttestDrawPacketState (k : KernelData) (cpu : CpuInfo) (c : Context) : Prop :=
  ∃ ready b rest, c = ⟨{k with randomReady := ready,backing := b},rest,[],some [],cpu⟩

/-- An accepted draw either leaves memory untouched or copies at most the
requested count at the caller's address in PID 1's space. -/
def AttestDrawWrite (k : KernelData) (args : Getrandom.Arguments) (b : BackingStore) : Prop :=
  b = k.backing ∨ ∃ sp bytes, k.space? ⟨0⟩ = some sp ∧ bytes.length ≤ args.count ∧
    sp.writeBytes k.backing args.address.toNat bytes = some b

/-- The bounded output copy into resident PID 1 BSS has no stack-growth
retry, including an empty read that requires an explicit EFAULT answer. -/
theorem attest_draw_packets_result {h s w} (inv : Invariant installed h s w)
    (selected : s.external.current = some pid1) (args : Getrandom.Arguments) (answers : List Answer)
    (low : 0x408000 ≤ args.address.toNat) (high : args.address.toNat + args.count ≤ 0x554728) :
    AttestPacketResult (fun v c => Errno.restartCode? v = none ∧ AttestDrawPacketState s.external (Engine.cpuInfo P) c ∧
      AttestDrawWrite s.external args c.kernel.backing)
      ((Getrandom.execute args).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩) := by
  let k := s.external
  let cpu := Engine.cpuInfo P
  let ctx (rest : List Answer) : Context := ⟨k,rest,[],some [],cpu⟩
  have old (rest : List Answer) : AttestDrawPacketState k cpu (ctx rest) ∧ AttestDrawWrite k args (ctx rest).kernel.backing :=
    ⟨⟨k.randomReady,k.backing,rest,rfl⟩,.inl rfl⟩
  obtain ⟨t,found,_⟩ := inv.endpoint.pid1Process.task
  obtain ⟨_,_,_,_,sp,_,base,_⟩ := inv.endpoint.refined.machine.images
  have vm : k.space? t.space = some sp := (inv.endpoint.refined.machine.images.taskSpace t found) ▸ base
  have current : k.currentTask? = some t := by simp [k,KernelData.currentTask?,selected,found]
  have space : k.currentSpace? = some sp := by simp [KernelData.currentSpace?,current,vm]
  have full : sp.accessiblePrefix k.backing .write args.address.toNat args.count = args.count := by
    obtain ⟨_,_,_,all⟩ :=
      (privconst% ProvableZdr.Gate.Contracts.Wire.AttestOutputCopy ProvableZdr.Gate.Contracts.Wire.bss_copy_witness)
        inv current vm base rfl args.address (List.replicate args.count 0) low (by simpa)
    simpa using all
  have range : AddressSpace.isUserRange args.address.toNat args.count = true := by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true (by change _ ≤ 2^47-4096; omega),decide_eq_true (by change _ ≤ (2^47-4096)-_; omega)⟩
  have finish (bs : List UInt8) (rest : List Answer) (bound : bs.length ≤ args.count) :
      ∃ effect, Getrandom.complete k args bs = some effect ∧ Errno.restartCode? effect.value = none ∧ AttestDrawPacketState k cpu
        {ctx rest with kernel := effect.kernel} ∧ AttestDrawWrite k args effect.kernel.backing := by
    let k' := if !args.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k
    have task' : k'.currentTask? = some t := by dsimp only [k']; split <;> exact current
    have vm' : k'.space? t.space = some sp := by dsimp only [k']; split <;> exact vm
    obtain ⟨b,_,copy,_,write⟩ := bss_copy_with_write
        inv task' vm' base (by dsimp only [k']; split <;> rfl) args.address bs low (by omega)
    have eq : Getrandom.complete k args bs = some (.returning
        (if args.count != 0 && bs.isEmpty then Errno.EFAULT.result else BitVec.ofNat 64 bs.length)
        {k' with backing := b}) := by
      simp [Getrandom.complete,bound,range,guard,k'] at copy ⊢
      rw [copy]; rfl
    have backing : k'.backing = k.backing := by dsimp only [k']; split <;> rfl
    refine ⟨_,eq,?_,⟨k'.randomReady,b,rest,?_⟩,.inr ⟨sp,bs,base,bound,backing ▸ write⟩⟩
    · change Errno.restartCode? (if args.count != 0 && bs.isEmpty then Errno.EFAULT.result else BitVec.ofNat 64 bs.length) = none
      split
      · decide
      · exact Sub.KfFields.SinkResumeRead.restart_none (by omega)
    change (⟨{k' with backing := b},rest,[],some [],cpu⟩ : Context) = _
    by_cases flag : (!args.has Getrandom.GRND_INSECURE) = true <;> simp only [k',flag,ite_true] <;> rfl
  unfold Getrandom.execute
  split
  · exact .accepted _ _ ⟨by decide, old _⟩
  cases answers with
  | nil => exact .refused .missing (by intro _ _ _ _ eq; cases eq)
  | cons a rest =>
    have ans : readAnswer.run (ctx (a :: rest)) = .ok (a,ctx rest) := rfl
    simp only [StateT.run_bind,StateT.run_get,pure_bind]
    -- lean-x86: the first answer is read by `Getrandom.Choice.read`.
    unfold Getrandom.Choice.read
    simp only [StateT.run_bind]
    rw [ans]
    have okBind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
    rw [okBind]
    cases a <;> try exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
    case error err =>
      dsimp only
      split
      · rename_i accepted
        have which : err = .EAGAIN ∨ err = .EINTR := by
          unfold Getrandom.waitFails at accepted
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at accepted
          rcases accepted.2 with first | second
          · exact .inl first.1
          · exact .inr second.1
        exact .accepted _ _ ⟨by rcases which with rfl | rfl <;> decide, old _⟩
      · exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
    case value n =>
      dsimp only
      split
      case' isFalse => exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
      simp only [StateT.run_pure, pure_bind]
      try dsimp only
      have access : (checkUserAccess .write args.address.toNat args.count).run (ctx rest) = .ok ((),ctx rest) :=
        VM.checkUserAccess_run k sp .write args.address.toNat args.count rest space full
      simp only [range,StateT.run_bind]
      rw [access]
      change AttestPacketResult _ ((readDraw n).run (ctx rest) >>= _)
      apply (read_draw n (ctx rest)).bind
      rintro bs mid ⟨len,rfl⟩
      let next := ctx (rest.drop n)
      have active : getAddressSpace.run next = .ok (sp,next) := by
        simp [getAddressSpace,next,ctx,space,StateT.run_bind]; rfl
      rw [active]
      simp only [okBind,Bool.and_true]
      have complete (tail : List Answer) : AttestPacketResult (fun v c => Errno.restartCode? v = none ∧ AttestDrawPacketState k cpu c ∧ AttestDrawWrite k args c.kernel.backing)
          ((do
              let some result := Getrandom.complete k args bs | throw (.input .invalid)
              applyEffect result : SysM (BitVec 64)).run (ctx tail)) := by
        obtain ⟨effect,ok,post⟩ := finish bs tail (by omega)
        rw [ok]
        exact .accepted _ _ post
      split
      · rw [StateT.run_bind]
        apply (checked_short next _).bind
        rintro _ c ⟨tail,rfl⟩
        exact complete tail
      · exact complete _

/-- The bounded output copy into resident PID 1 BSS has no stack-growth
retry, including an empty read that requires an explicit EFAULT answer. -/
theorem attest_draw_packets_with_write {h s w} (inv : Invariant installed h s w)
    (selected : s.external.current = some pid1) (args : Getrandom.Arguments) (answers : List Answer)
    (low : 0x408000 ≤ args.address.toNat) (high : args.address.toNat + args.count ≤ 0x554728) :
    AttestPacketResult (fun _ c => AttestDrawPacketState s.external (Engine.cpuInfo P) c ∧
      AttestDrawWrite s.external args c.kernel.backing)
      ((Getrandom.execute args).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩) := by
  have result := attest_draw_packets_result inv selected args answers low high
  generalize (Getrandom.execute args).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = attempt at result ⊢
  cases result with
  | refused e stable => exact .refused e stable
  | accepted v c post => exact .accepted v c post.2

end ProvableZdr.Gate.Proof.Receive
