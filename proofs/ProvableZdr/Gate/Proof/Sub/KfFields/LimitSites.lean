import ProvableZdr.Spec.Gate.Trace

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserPrelude

def isSetter (tid : Tid) (e : Edge) : Bool :=
  e.call.any fun c => c.tid == tid && c.nr == 302

/-- Decode the pair at the source of the actual call. -/
def setting (tid : Tid) (e : Edge) : Option (Nat × ResourceLimit) := do
  guard (isSetter tid e)
  let .reply _ := e.decision | none
  let c ← e.call
  let args := Syscalls.Prlimit64.Arguments.decode c.args
  guard (c.result == some 0 && args.pid == 0 && args.newLimit != 0 && args.oldLimit == 0)
  let pair ← memory e.before tid args.newLimit.toNat Syscalls.Prlimit64.pairSize
  return (args.resource.toNat, Syscalls.Prlimit64.decode pair.data.toList)

def insertSetting (limits : ResourceLimits) (p : Nat × ResourceLimit) : ResourceLimits :=
  limits.insert p.1 p.2

def deployedSettings : List (Nat × ResourceLimit) :=
  [(RLIMIT_STACK,fixedLimit deployStackLimit), (RLIMIT_CORE,fixedLimit 0),
    (RLIMIT_NOFILE,fixedLimit Llama2c.nofileLimit), (RLIMIT_AS,fixedLimit Llama2c.asLimit),
    (RLIMIT_DATA,fixedLimit Llama2c.dataLimit)]

theorem fold_deployed (inherited : ResourceLimits) :
    deployedSettings.foldl insertSetting inherited = Llama2c.limits inherited := rfl


def siteValues : List (Nat × Nat) :=
  [(RLIMIT_STACK,deployStackLimit),(RLIMIT_CORE,0),(RLIMIT_NOFILE,Llama2c.nofileLimit),
   (RLIMIT_AS,Llama2c.asLimit),(RLIMIT_DATA,Llama2c.dataLimit)]

/-- The source packet and result of an edge selected by the child-TID and syscall filter. -/
def Site (tid : Tid) (e : Edge) (p : Nat × Nat) : Prop :=
  ∃ answers c, e.decision = .reply answers ∧ e.call = some c ∧ c.result = some 0 ∧
    c.args.arg1 = 0 ∧ c.args.arg2.toNat = p.1 ∧ c.args.arg3 ≠ 0 ∧ c.args.arg4 = 0 ∧
    memory e.before tid c.args.arg3.toNat 16 = some (octets (Syscalls.Prlimit64.encode (fixedLimit p.2)))

/-- Pairwise correspondence of the child’s archived setter edges with the five deployment sites. -/
inductive SiteRows (tid : Tid) : List Edge → List (Nat × Nat) → Prop where
  | nil : SiteRows tid [] []
  | cons {e p rest values} : Site tid e p → SiteRows tid rest values →
      SiteRows tid (e :: rest) (p :: values)

private def decoded (p : Nat × Nat) : Nat × ResourceLimit :=
  ((BitVec.ofNat 32 p.1).toNat,Syscalls.Prlimit64.decode (Syscalls.Prlimit64.encode (fixedLimit p.2)))

private theorem of_site {tid e p} (measured : Site tid e p) (selected : isSetter tid e = true) :
    setting tid e = some (decoded p) := by
  obtain ⟨answers,c,decision,call,ret,self,res,nonzero,noOut,bytes⟩ := measured
  have nz : c.args.arg3 ≠ 0#64 := nonzero
  simp [setting,Syscalls.Prlimit64.Arguments.decode,selected,decision,call,ret,self,nz,noOut,Syscalls.Prlimit64.pairSize,bytes,
    res,octets,decoded,guard]

private theorem of_rows {tid xs ps} (measured : SiteRows tid xs ps)
    (selected : ∀ e ∈ xs, isSetter tid e = true) :
    xs.filterMap (setting tid) = ps.map decoded := by
  induction measured with
  | nil => rfl
  | cons row tail ih =>
    simp [of_site row (selected _ (by simp)),
      ih (fun _ he => selected _ (List.mem_cons_of_mem _ he))]

private theorem filtered (tid : Tid) (xs : List Edge) :
    xs.filterMap (setting tid) = (xs.filter (isSetter tid)).filterMap (setting tid) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases seen : isSetter tid e
    · have absent : setting tid e = none := by simp [setting,seen,guard,failure,Alternative.failure]
      simp [seen,absent,ih]
    · simp [seen,List.filterMap_cons,ih]

theorem five_of_rows {tid : Tid} {xs : List Edge} (measured : SiteRows tid (xs.filter (isSetter tid)) siteValues) :
    xs.filterMap (setting tid) = deployedSettings := by
  rw [filtered,of_rows measured (fun _ he => (List.mem_filter.mp he).2)]
  rfl

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
