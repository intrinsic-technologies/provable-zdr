import ProvableZdr.Gate.Census.Rows.F4011a0P01
import ProvableZdr.Gate.Contracts.CallSetup.PeerContinuation
import ProvableZdr.Gate.Contracts.CallSetup.ScalarSource
import ProvableZdr.Gate.Contracts.Receive.LoadSym
import ProvableZdr.Gate.Contracts.CallSetup.ForwardField
import ProvableZdr.Gate.Contracts.CallSetup.LateFacts

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Receive Census

private def copyRows : List (Nat × LoadOp) := [
  (0x401561,.movR64M64 0x49 1 (.base 13 (.d8 0x18))),
  (0x401565,.movM64R64 0x48 1 (.sib 4 none 0 (.d32 0x98))),
  (0x40156d,.movR64M64 0x49 1 (.base 13 (.d8 0x10))),
  (0x401571,.movM64R64 0x48 1 (.sib 4 none 0 (.d32 0x90))),
  (0x401579,.movR64M64 0x49 1 (.base 13 (.d8 0))),
  (0x40157d,.movR64M64 0x49 2 (.base 13 (.d8 8))),
  (0x401581,.movM64R64 0x48 2 (.sib 4 none 0 (.d32 0x88))),
  (0x401589,.movM64R64 0x48 1 (.sib 4 none 0 (.d32 0x80)))]

private def rowAt (n : Nat) := copyRows.getD n (0,.movR64M64 0x49 1 (.base 13 (.d8 0)))
private def copiedPath : InstructionPath := ⟨fun n => BitVec.ofNat 64 (rowAt n).1,7⟩

private def initSt : SymState :=
  ⟨{r4 := .const64 0x4479d0, r13 := .const64 0x447bb8},symRange 0x447bb8 .key 0 32,none⟩

private def stAt : Nat → SymState
  | 0 => initSt
  | n+1 => (((stAt n).step (rowAt n).1 (rowAt n).2 true).map Prod.fst).getD initSt

private def scalarEnv (key : ByteArray) : LoadEnv := ⟨key,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅⟩

private def CopyState (n : Nat) (h : List Edge) (s : KernelState) : Prop :=
  ∃ pre suffix t, h = pre ++ suffix ∧ CopiedScalar pre t 0x447bb8 ∧
    ∀ b : ByteArray, b.size = 32 → bytesAt t 0x447bb8 b → (stAt n).Holds (scalarEnv b) s

private theorem copyStart {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x401561) (r13 : s.regValue .r13 = 0x447bb8) (origin : CopiedScalar h s 0x447bb8) :
    CopyState 0 h s := by
  have rsp := inv.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext active.1 active.2)
    (.inl (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [pc]; decide))
  have sp : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp rsp
  refine ⟨h,[],s,(List.append_nil _).symm,origin,?_⟩
  intro b size read
  refine ⟨?_,symRange_holds (fun k hk => ?_),fun _ no => by contradiction⟩
  · intro r
    have which : ∀ k : Fin 16, k.val = 4 ∨ k.val = 13 ∨ initSt.regs.get k.val = .unk := by decide
    rcases which r with eq | eq | unknown
    · obtain rfl : r = ⟨4,by decide⟩ := Fin.ext eq
      exact sp
    · obtain rfl : r = ⟨13,by decide⟩ := Fin.ext eq
      exact r13
    · change (initSt.regs.get r.val).Holds (scalarEnv b) _; rw [unknown]; trivial
  · simpa only [Nat.zero_add] using symMem_buf_of_bytesAt (env := scalarEnv b) (id := .key) read k (by change k < b.size; omega)

open Census.F4011a0P01 in
private noncomputable def sites : List FastEffectSite :=
  [row401561,row401565,row40156d,row401571,row401579,row40157d,row401581,row401589]

private theorem nextCopy (j : Fin 8) {h s i u es} (m : Control.MachineControl h s)
    (act : Control.selected s) (pc : s.RIP = copiedPath.pc j.val) (step : Engine.step P s (.run i) = .next u es)
    (old : CopyState j.val h s) : KernelTables s u ∧ CopyState (j.val+1) (h ++ [⟨s,.run i,u,es⟩]) u := by
  let row := sites[j.val]'j.isLt
  have placed : ∀ k : Fin 8, copiedPath.pc k.val = (sites[k.val]'k.isLt).pc := by decide +kernel
  obtain ⟨_,_,ext⟩ := row.step m act (pc.trans (placed j)) step
  obtain ⟨pre,suffix,t,split,origin,data⟩ := old
  refine ⟨by unfold KernelTables; rw [ext],pre,suffix ++ [⟨s,.run i,u,es⟩],t,by simp [split,List.append_assoc],origin,?_⟩
  intro b len read
  have encoded : ∀ k : Fin 8, checkLoadInsn (rowAt k.val).1 (rowAt k.val).2 = true := by decide +kernel
  have works : ∀ k : Fin 8, ((stAt k.val).step (rowAt k.val).1 (rowAt k.val).2 true).isSome = true := by
    decide +kernel
  obtain ⟨⟨st,wr⟩,advance⟩ := Option.isSome_iff_exists.mp (works j)
  have good := (SymState.step_sound m act (encoded j) pc (data b len read) advance step).2.2.2.2.1
  simpa only [stAt,advance,Option.map_some,Option.getD_some] using good

private theorem copyQuiet {n h} (e : Edge) (view : SameProcessView e.before e.after) (src : CopyState n h e.before) :
    CopyState n (h ++ [e]) e.after := by
  obtain ⟨pre,suffix,t,split,origin,data⟩ := src
  refine ⟨pre,suffix ++ [e],t,by simp [split,List.append_assoc],origin,?_⟩
  intro b len read
  obtain ⟨regs,mem,flags⟩ := data b len read
  have gpr : e.after.GPR = e.before.GPR := (congrArg (fun t : KernelState => t.GPR) view.cpu).trans rfl
  have fl : e.after.RFLAGS = e.before.RFLAGS := (congrArg (fun t : KernelState => t.RFLAGS) view.cpu).trans rfl
  refine ⟨fun r => by simpa only [gpr] using regs r,fun p hp => (mem p hp).of_gateByte_eq ?_,?_⟩
  · simp only [Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing]
  · intro v eq; rw [fl]; exact flags v eq

/-- The four qword moves copy all 32 validated bytes before the clear at 0x401591.
The other incoming branch to that clear skips the copies and is handled by its guard. -/
theorem scalarWordsAfterStore (cover : GateTransferCoverage) {h s w i u es v} (frames : FramesAt h)
    (source : ∀ {pre rest t c}, h = pre ++ rest → FramesAt pre → Invariant installed pre t c →
      Control.selected t → t.RIP = 0x401561 → t.regValue .r13 = 0x447bb8 ∧ CopiedScalar pre t 0x447bb8)
    (inv : Invariant installed h s w) (act : Control.selected s) (pc : s.RIP = 0x401589)
    (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) :
    CopiedScalar (h ++ [⟨s,.run i,u,es⟩]) u 0x447a50 := by
  let Q (pre : List Edge) := FramesAt pre ∧ ∃ rest, h = pre ++ rest
  have incoming : NoExceptionalIncoming copiedPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cover
  have before : CopyState 7 h s := by
    refine (historyField_of_path_steps_when (b := copiedPath) Q ?_ (fun _ => incoming)
      0 CopyState (by decide +kernel) (fun e view old => copyQuiet e view old) ?_
      ⟨frames,[],(List.append_nil _).symm⟩ inv (k := 7) (by decide) (by decide)
      ⟨_,Control.activeContext act.1 act.2,pc⟩).2
    · rintro hist e ⟨fr,rest,split⟩
      exact ⟨fr.prefix,e :: rest,by simpa [List.append_assoc] using split⟩
    · intro j _ hist t c i u es v q prior sel ip prev run _ _
      apply nextCopy ⟨j.val,by have := j.isLt; change j.val < 7 at this; omega⟩ prior.endpoint.refined.machine sel ip run
      by_cases first : j.val = 0
      · rw [first] at ip ⊢
        obtain ⟨rest,split⟩ := q.2
        obtain ⟨ptr,bytes⟩ := source split q.1 prior sel ip
        exact copyStart prior sel ip ptr bytes
      · exact prev (by omega)
  obtain ⟨tables,pre,suffix,t,split,origin,data⟩ := nextCopy ⟨7,by decide⟩ inv.endpoint.refined.machine act pc step before
  have selU : Control.selected u := by unfold Control.selected; rw [tables]; exact act
  rw [split]
  apply ValidatorSite.Copied.append (k := .scalar) origin
  intro b len read
  have obs := data b len read
  apply bytesAt_of_symBuf_full (env := scalarEnv b) (id := .key) after.endpoint.refined.machine selU
  intro k hk
  have checked : ∀ n : Fin 32, (0x447a50+n.val,SymByte.buf .key n.val) ∈ (stAt 8).mem := by decide +kernel
  exact obs.2.1 _ (checked ⟨k,by change k < b.size at hk; change b.size = 32 at len; omega⟩)


theorem scalarWordsAfterStore_on {Q : List Edge → Prop} (L : LateFacts Q) {h s w i u es v} (qh : Q h) (frames : FramesAt h)
    (source : ∀ {pre rest t c}, h = pre ++ rest → Q pre → FramesAt pre → Invariant installed pre t c →
      Control.selected t → t.RIP = 0x401561 → t.regValue .r13 = 0x447bb8 ∧ CopiedScalar pre t 0x447bb8)
    (inv : Invariant installed h s w) (act : Control.selected s) (pc : s.RIP = 0x401589)
    (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) :
    CopiedScalar (h ++ [⟨s,.run i,u,es⟩]) u 0x447a50 := by
  let W (pre : List Edge) := FramesAt pre ∧ ∃ rest, h = pre ++ rest
  have incoming : ∀ {pre t c}, W pre → Invariant installed pre t c → ¬ ExceptionalIncoming pre copiedPath := by
    rintro pre t c ⟨_,rest,split⟩ prior
    exact (L.past (L.within qh split)).incoming prior (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)
  have before : CopyState 7 h s := by
    refine (historyField_of_path_steps_when (b := copiedPath) W ?_ incoming
      0 CopyState (by decide +kernel) (fun e view old => copyQuiet e view old) ?_
      ⟨frames,[],(List.append_nil _).symm⟩ inv (k := 7) (by decide) (by decide)
      ⟨_,Control.activeContext act.1 act.2,pc⟩).2
    · rintro hist e ⟨fr,rest,split⟩
      exact ⟨fr.prefix,e :: rest,by simpa [List.append_assoc] using split⟩
    · intro j _ hist t c i u es v q prior sel ip prev run _ _
      apply nextCopy ⟨j.val,by have := j.isLt; change j.val < 7 at this; omega⟩ prior.endpoint.refined.machine sel ip run
      by_cases first : j.val = 0
      · rw [first] at ip ⊢
        obtain ⟨rest,split⟩ := q.2
        obtain ⟨ptr,bytes⟩ := source split (L.within qh split) q.1 prior sel ip
        exact copyStart prior sel ip ptr bytes
      · exact prev (by omega)
  obtain ⟨tables,pre,suffix,t,split,origin,data⟩ := nextCopy ⟨7,by decide⟩ inv.endpoint.refined.machine act pc step before
  have selU : Control.selected u := by unfold Control.selected; rw [tables]; exact act
  rw [split]
  apply ValidatorSite.Copied.append (k := .scalar) origin
  intro b len read
  have obs := data b len read
  apply bytesAt_of_symBuf_full (env := scalarEnv b) (id := .key) after.endpoint.refined.machine selU
  intro k hk
  have checked : ∀ n : Fin 32, (0x447a50+n.val,SymByte.buf .key n.val) ∈ (stAt 8).mem := by decide +kernel
  exact obs.2.1 _ (checked ⟨k,by change k < b.size at hk; change b.size = 32 at len; omega⟩)

end ProvableZdr.Gate.Proof.CallSetup
