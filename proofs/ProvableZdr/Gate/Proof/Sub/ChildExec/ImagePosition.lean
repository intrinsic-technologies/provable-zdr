import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageDrops
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReturnSigns
import ProvableZdr.Gate.Proof.Sub.ChildExec.SetupPending

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86Proofs

/-- The eight post-dup CALLs, including the final exec. -/
abbrev Index := Fin 8

def callPc (k : Index) : Nat :=
  #[0x4044cd,0x4044ed,0x404520,0x404553,0x404586,0x4045bb,0x4045f0,0x4046ae][k.val]

def service (k : Index) : ChildService :=
  #[ChildService.gid,.uid,.limit,.limit,.limit,.limit,.limit,.exec][k.val]

inductive Place
  | before (n : Nat)
  | test (n : Nat)
  | branch (n : Nat)
  | wrapper (svc : ChildService)
  | past
  deriving DecidableEq

/-- Number of successful replies required on entry to each main-body block.
The TEST and JS sites delay the extra requirement until the sign check passes. -/
def place (pc : Nat) : Place :=
  match [ChildService.gid,.uid,.limit,.exec].find? (fun svc => svc.wrapper.pcs.contains pc) with
  | some svc => .wrapper svc
  | none =>
    match pc with
    | 0x4044d2 => .test 1 | 0x4044d5 => .branch 1
    | 0x4044f2 => .test 2 | 0x4044f5 => .branch 2
    | 0x404525 => .test 3 | 0x404528 => .branch 3
    | 0x404558 => .test 4 | 0x40455b => .branch 4
    | 0x40458b => .test 5 | 0x40458e => .branch 5
    | 0x4045c0 => .test 6 | 0x4045c3 => .branch 6
    | 0x4045f5 => .test 7 | 0x4045f8 => .branch 7
    | _ =>
      if pc ≥ 0x4046b3 then .past else if pc ≥ 0x4045fe then .before 7
      else if pc ≥ 0x4045c9 then .before 6 else if pc ≥ 0x404594 then .before 5
      else if pc ≥ 0x404561 then .before 4 else if pc ≥ 0x40452e then .before 3
      else if pc ≥ 0x4044fb then .before 2 else if pc ≥ 0x4044db then .before 1 else .before 0

abbrev Good (tid : Tid) (xs : List Edge) (n : Nat) := Seen tid xs (setters.take n)

def After (tid : Tid) (xs : List Edge) (k : Index) (r : Resume) : Prop :=
  k.val < 7 → (r.ctx.get .rax).msb = false → Good tid xs (k.val + 1)

def Word (s : KernelState) (tid : Tid) (k : Index) :=
  taskBytes s tid 0x4479c8 (leBytes 8 (callPc k + 5))

def At (s : KernelState) (tid : Tid) (xs : List Edge) (r : Resume) : Place → Prop
  | .before n => Good tid xs n
  | .test n => (r.ctx.get .rax).msb = false → Good tid xs n
  | .branch n => (StatusFlags.ofRFLAGS r.ctx.RFLAGS).SF = false → Good tid xs n
  | .past => True
  | .wrapper svc => ∃ k, service k = svc ∧ Word s tid k ∧
      (if r.pc = svc.wrapper.sys + 2 ∧ r.pending = false then After tid xs k r else Good tid xs k.val)

def Positions (s : KernelState) (tid : Tid) (xs : List Edge) :=
  ∀ r, taskResume? s tid = some r → At s tid xs r (place r.pc)

theorem At.quiet {s tid xs r pos e} (before : At s tid xs r pos) (q : Quiet tid e) :
    At s tid (xs ++ [e]) r pos := by
  cases pos with
  | before => exact Seen.quiet before q
  | test | branch => exact fun h => Seen.quiet (before h) q
  | past => trivial
  | wrapper svc =>
    obtain ⟨k,svcEq,word,record⟩ := before
    refine ⟨k,svcEq,word,?_⟩
    by_cases phase : r.pc = svc.wrapper.sys + 2 ∧ r.pending = false
    · rw [if_pos phase] at record ⊢
      exact fun lt sign => Seen.quiet (record lt sign) q
    · rw [if_neg phase] at record ⊢
      exact Seen.quiet record q

theorem At.reads {s u tid xs r pos} (old : At s tid xs r pos) (same : ∀ a, taskByte u tid a = taskByte s tid a) :
    At u tid xs r pos := by
  cases pos with
  | before | test | branch | past => exact old
  | wrapper svc => obtain ⟨k,kind,word,log⟩ := old; exact ⟨k,kind,LimitWords.bytes_transfer same word,log⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
