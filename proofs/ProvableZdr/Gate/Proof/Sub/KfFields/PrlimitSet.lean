import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecWalk

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk

private def Installs (k : KernelData) (op : SysM (BitVec 64)) : Prop :=
  ∀ {ctx last}, op.run ctx = .ok (0,last) → last.kernel = k

private theorem Installs.afterRead {k α} {act : SysM α} {next : α → SysM (BitVec 64)}
    (all : ∀ x, Installs k (next x)) : Installs k (act >>= next) := by
  intro ctx last ran
  obtain ⟨v,_,_,rest⟩ := run_bind_ok ran
  exact all v rest

private theorem Installs.err {k} (err : Errno) : Installs k (pure err.result) :=
  fun ran => (ForkHistory.errno_result_ne_zero err (Prod.mk.inj (Except.ok.inj ran)).1).elim

private theorem Installs.effect (k : KernelData) : Installs k (applyEffect (.returning 0 k)) := by
  intro ctx last run
  cases run
  rfl

/-- A successful self prlimit with a non-null input and no output installs
the decoded pair in the caller's process. An input-copy fault is an errno. -/
theorem prlimit_zero {ctx last : Context} {args : Prlimit64.Arguments} {t sp lim}
    (caller : ctx.kernel.currentTask? = some t) (space : ctx.kernel.currentSpace? = some sp)
    (self : args.pid = 0) (input : args.newLimit ≠ 0) (output : args.oldLimit = 0)
    (range : AddressSpace.isUserRange args.newLimit.toNat Prlimit64.pairSize = true)
    (pair : (sp.readBytes ctx.kernel.backing args.newLimit.toNat Prlimit64.pairSize).map Prlimit64.decode = some lim)
    (ran : (Prlimit64.execute args).run ctx = .ok (0,last)) :
    last.kernel = ctx.kernel.modifyProcess t.process fun p =>
      {p with limits := p.limits.insert args.resource.toNat lim} := by
  unfold Prlimit64.execute at ran
  simp only [bne_iff_ne,ite_eq_left input] at ran
  obtain ⟨_,c,access,ran⟩ := run_bind_ok ran
  have same : c.kernel = ctx.kernel := Walk.Reads.access _ _ _ access
  have ran := Transfers.run_get_bind ran
  obtain ⟨task,c1,got,ran⟩ := run_bind_ok ran
  obtain ⟨rfl,hit⟩ := run_getCurrentTask got
  cases Option.some.inj (hit.symm.trans (same ▸ caller))
  obtain ⟨vm,c2,gotSpace,ran⟩ := run_bind_ok ran
  obtain ⟨rfl,vmHit⟩ := ExecIsolation.run_getAddressSpace gotSpace
  cases Option.some.inj (vmHit.symm.trans (same ▸ space))
  obtain ⟨tid,c3,gotTid,ran⟩ := run_bind_ok ran
  obtain ⟨rfl,_⟩ := run_getCurrent gotTid
  obtain ⟨choice,c4,_,ran⟩ := run_bind_ok ran
  obtain ⟨bytes,br,decoded⟩ := Option.map_eq_some_iff.mp pair
  have zero : (args.newLimit == 0) = false := beq_false_of_ne input
  have selfInt : args.pid.toInt = 0 := by rw [self]; rfl
  have noOther : ¬args.pid ≠ 0 := fun bad => bad self
  have outBool : (args.oldLimit == 0) = true := beq_iff_eq.mpr output
  cases choice <;>
    simp only [same,zero,Bool.false_eq_true,↓reduceIte,range,br,Option.map_some,
      Function.comp_apply,decoded,selfInt,Int.lt_irrefl,ite_eq_right noOther,Option.isNone_some,
      outBool,Bool.false_and] at ran <;>
    apply (show Installs _ _ from ?_) ran
  all_goals repeat' first
    | with_reducible exact Installs.effect _
    | with_reducible exact Installs.err _
    | with_reducible refine Installs.afterRead (fun _ => ?_)
    | split

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
