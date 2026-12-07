import ProvableZdr.Mallocng.ScratchDepth.Interior.RestartRun
import ProvableZdr.Mallocng.Public.Contract
import ProvableZdr.Mallocng.Calloc.Contract
import ProvableZdr.Mallocng.Free.Public

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

/-- A property of the particular admitted invocation, retaining its typed
    caller context for the return post and the native cursor. -/
def AdmittedReturn (f : Sym) (S : CallsSpec false)
    (R : Launch → List Decision → State image → List (Frame KernelData) → (S.Ctx → Prop)) : Prop :=
  ∀ (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (c : S.Ctx) (args : Values Value Reg.count) (t : Thread KernelData),
    S.pre c args start.machine.external →
    Thread.enterFn image f args start.machine.external stack = some t →
    Agrees instrs.lifting start → Running start l.tid t → OnlyTask start.machine l.tid →
    0x401100 ≤ (reg start.machine .rsp).toNat →
    (∀ id, start.machine.external.socket? id = none) → NoExternalZombie start.machine.external →
    R l entry start stack c

structure NativeReturn (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (S : CallsSpec false) (c : S.Ctx) : Prop where
  post : FirstRetPost l entry start stack S c
  expiry : RestartsCursor l entry start stack S c

structure RankedReturn (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (S : CallsSpec false) (c : S.Ctx) : Prop where
  native : NativeReturn l entry start stack S c
  running : RestartsRunning l entry start stack S c

private theorem forgetRank {f S}
    (ranked : AdmittedReturn f S (fun l e s st => RankedReturn l e s st S)) :
    AdmittedReturn f S (fun l e s st => NativeReturn l e s st S) :=
  fun l e s st c a t pre enter ag run only floor sockets zombies =>
    (ranked l e s st c a t pre enter ag run only floor sockets zombies).native

theorem rankedReturn_of_contract {f : Sym} {S : CallsSpec false}
    (contract : SatisfiesCalls image f S) (member : f ∈ allocatorNames)
    (environment : ∀ c args k, S.pre c args k → CurrentQuiet k ∧ NoKvm k)
    (trace : ∀ c, ∃ selected rule, (∀ o rs, S.post c o rs → HeapTrace selected rule rs) ∧
      (∀ o rs seen, S.post c o rs → HeapTrace selected rule seen → S.post c o seen))
    (noExit : ∀ c tid u rs, ¬ S.exit c tid u rs)
    (stable : ∀ c (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c {o with store := k} rs)) :
    AdmittedReturn f S (fun l entry start stack => RankedReturn l entry start stack S) := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  have walk := admitted_walk contract member environment (fun c => by
    obtain ⟨selected,rule,h,_⟩ := trace c
    exact ⟨selected,rule,h⟩) noExit l entry start stack c args t pre enter ag run only floor sockets zombies
  obtain ⟨selected,rule,post,reindex⟩ := trace c
  have firstPost : FirstRetPost l entry start stack S c := firstRet_of_walk contract pre enter run only walk post (noExit c l.tid) (stable c)
  have restart : RestartsRunning l entry start stack S c :=
    restartRunning_of_firstRet walk firstPost post (noExit c l.tid) (stable c) reindex
  exact ⟨⟨firstPost,RestartsRunning.cursor restart⟩,restart⟩

theorem nativeReturn_of_contract {f : Sym} {S : CallsSpec false}
    (contract : SatisfiesCalls image f S) (member : f ∈ allocatorNames)
    (environment : ∀ c args k, S.pre c args k → CurrentQuiet k ∧ NoKvm k)
    (trace : ∀ c, ∃ selected rule, (∀ o rs, S.post c o rs → HeapTrace selected rule rs) ∧
      (∀ o rs seen, S.post c o rs → HeapTrace selected rule seen → S.post c o seen))
    (noExit : ∀ c tid u rs, ¬ S.exit c tid u rs)
    (stable : ∀ c (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c {o with store := k} rs)) :
    AdmittedReturn f S (fun l entry start stack => NativeReturn l entry start stack S) :=
  forgetRank (rankedReturn_of_contract contract member environment trace noExit stable)

/-- Every accepted expiry restarts malloc at the expired cursor, and its first
    matching RET carries the exact native reply log and malloc post. -/
theorem malloc_rankedReturn (rule : KernelState × Decision → Prop) :
    AdmittedReturn "malloc" (mallocSpec rule) (fun l e s st => RankedReturn l e s st (mallocSpec rule)) :=
  rankedReturn_of_contract (public_malloc_of_impl (Malloc.Public.malloc_satisfies rule)) (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet,h.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1,fun _ _ _ p seen => ⟨seen,p.2⟩⟩)
    (fun _ _ _ _ h => h.elim) (fun c o rs => Malloc.post_expiry rule c rs o)

theorem malloc_nativeReturn (rule : KernelState × Decision → Prop) :
    AdmittedReturn "malloc" (mallocSpec rule) (fun l e s st => NativeReturn l e s st (mallocSpec rule)) :=
  forgetRank (malloc_rankedReturn rule)

/-- The same two guarantees at the exported calloc, including its inner malloc. -/
theorem calloc_rankedReturn (rule : KernelState × Decision → Prop) :
    AdmittedReturn "calloc" (callocSpec rule) (fun l e s st => RankedReturn l e s st (callocSpec rule)) :=
  rankedReturn_of_contract (Calloc.calloc_satisfies (Malloc.Public.malloc_satisfies rule)) (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet,h.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1,fun _ _ _ p seen => ⟨seen,p.2⟩⟩)
    (fun _ _ _ _ h => h.elim) (fun c o rs => Calloc.post_expiry rule c rs o)

theorem calloc_nativeReturn (rule : KernelState × Decision → Prop) :
    AdmittedReturn "calloc" (callocSpec rule) (fun l e s st => NativeReturn l e s st (callocSpec rule)) :=
  forgetRank (calloc_rankedReturn rule)

/-- The exported free's actual first RET and restart at every accepted expiry. -/
theorem free_rankedReturn (rule : KernelState × Decision → Prop) :
    AdmittedReturn "free" (freeSpec rule) (fun l e s st => RankedReturn l e s st (freeSpec rule)) :=
  rankedReturn_of_contract (public_free_satisfies rule) (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet,h.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1,fun _ _ _ p seen => ⟨seen,p.2⟩⟩)
    (fun _ _ _ _ h => h.elim) (fun c o rs => Free.post_expiry rule c rs o)

theorem free_nativeReturn (rule : KernelState × Decision → Prop) :
    AdmittedReturn "free" (freeSpec rule) (fun l e s st => NativeReturn l e s st (freeSpec rule)) :=
  forgetRank (free_rankedReturn rule)

/-- The concrete first-pop boundary used by the free rows. -/
theorem free_firstRetPost (rule : KernelState × Decision → Prop) :
    AdmittedReturn "free" (freeSpec rule) (fun l e s st => FirstRetPost l e s st (freeSpec rule)) :=
  fun l e s st c a t pre enter ag run only floor sockets zombies =>
    (free_nativeReturn rule l e s st c a t pre enter ag run only floor sockets zombies).post

end ProvableZdr.Mallocng.ScratchDepth.Interior
