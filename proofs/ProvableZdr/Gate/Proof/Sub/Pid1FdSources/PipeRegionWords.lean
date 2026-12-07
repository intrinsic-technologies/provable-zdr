import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeRegions
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanReset
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadWords

/-! # Preserving the outstanding pipe word before its own clear -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeLifetime
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept PipeSlots

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

theorem start {h s w a u es w' fd which writer} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after : Invariant installed (h ++ [⟨s,.reply a,u,es⟩]) u w') (afterFacts : MachineInv u)
    (step : Engine.step P s (.reply a) = .next u es) (first : Installed fd which writer h ⟨s,.reply a,u,es⟩) :
    (region which writer).State (h ++ [⟨s,.reply a,u,es⟩]) u ∧ Activated h := by
  obtain ⟨_,call,_,pending,nr,buf,chain,_,_⟩ := first
  obtain ⟨ip,actual,prefix_,prep,_⟩ := pending_allocation inv src call nr
  obtain ⟨c,hit,_,where_,_⟩ := prep.call
  have sameCall : c = call := Option.some.inj (hit.symm.trans pending)
  subst c
  have eq : actual = which := by
    have addr := where_.symm.trans buf
    cases actual <;> cases which <;> first | rfl | contradiction
  subst actual
  obtain ⟨solo,rip,_,_,_,_,keep,_⟩ := Launch.pipe2_reply_step inv src.machine after afterFacts which.fildes_cases prep step
  have selected := Launch.selected_of_solo_prep solo
  have same : callSites (h ++ [⟨s,.reply a,u,es⟩]) = callSites h := by
    apply callSites_of; rw [callStack_snoc,keep]; rfl
  refine ⟨?_,activated_on_arm inv src (here_pending call) ?_⟩
  · intro ctx here
    obtain rfl := here_selected selected here
    have entry : covers (region which writer).spans 0x400117 [pipeCaller which] = true := by
      cases which <;> cases writer <;> decide +kernel
    apply covers_sound (k := [pipeCaller which])
    · change covers _ u.RIP.toNat _ = true
      rw [rip]; exact entry
    · exact same ▸ chain
  · exact ⟨⟨0x4000e0,0x400117,[]⟩,by decide +kernel,
      by change 0x4000e0 ≤ (Pid1Prov.savedIssueContext call.entry).RIP.toNat; omega,
      by change (Pid1Prov.savedIssueContext call.entry).RIP.toNat ≤ 0x400117; omega,List.nil_prefix⟩

abbrev wordAddr (which : Launch.Pipe2Which) (writer : Bool) :=
  which.fildes.toNat + if writer then 4 else 0

theorem wordAddr_index (which : Launch.Pipe2Which) (writer : Bool) :
    wordAddr which writer = 0x451080 + 4 * wordIndex which writer := by
  cases which <;> cases writer <;> decide

inductive Fixed where
  | inputReader | inputWriter | outputWriter | statusWriter
  deriving DecidableEq

def Fixed.all : List Fixed := [.inputReader,.inputWriter,.outputWriter,.statusWriter]

def Fixed.close : Fixed → WordClose
  | .inputReader => .inputRead | .inputWriter => .inputWrite
  | .outputWriter => .outputWrite | .statusWriter => .markerWrite

def Fixed.index : Fixed → Nat
  | .inputReader => 0 | .inputWriter => 1 | .outputWriter => 3 | .statusWriter => 5

theorem Fixed.at_reset (f : Fixed) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = f.close.reset) :
    (f.close.address s).toNat = 0x451080+4*f.index := by
  have addr := (f.close.at_reset inv src on pc).1
  cases f <;> exact congrArg BitVec.toNat addr

private theorem writers (which : Launch.Pipe2Which) (writer : Bool) :
    (region which writer).spans.all (fun p => bssFdWriterPCs.all (fun a =>
      !p.has a.toNat || a == 0x4000a7 || Fixed.all.any (fun f =>
        a.toNat == f.close.reset && wordIndex which writer != f.index))) = true := by
  cases which <;> cases writer <;> decide +kernel

private def later : Launch.Pipe2Which → List (List Nat)
  | .first => [[0x402c2e],[0x402c3f]]
  | .second => [[0x402c3f]]
  | .third => []

private theorem allocations (which : Launch.Pipe2Which) (writer : Bool) :
    (region which writer).spans.all (fun p => !p.has 0x400115 || (later which).contains p.chain) = true := by
  cases which <;> cases writer <;> decide +kernel

private theorem later_address {which actual : Launch.Pipe2Which} {chain : List Nat} {calls : List Nat}
    (ok : chain ∈ later which) (earlier : chain <+: calls) (next : [pipeCaller actual] <+: calls) :
    which.fildes.toNat+8 ≤ actual.fildes.toNat := by
  obtain ⟨xs,hx⟩ := earlier
  obtain ⟨ys,hy⟩ := next
  have eq := hx.trans hy.symm
  cases which <;> simp only [later,List.mem_cons,List.not_mem_nil,or_false] at ok
  · rcases ok with rfl | rfl <;> cases actual <;> first | decide | cases eq
  · subst chain
    cases actual <;> first | decide | cases eq

theorem word_keep (bss : BssFdStepSrc) {which writer h s w d u es g fd}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (path : (region which writer).State h s)
    (step : Engine.step P s d = .next u es) (after : Control.MachineControl g u)
    (unwiped : ∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x4000a7)
    (word : WordAt s (wordAddr which writer) fd) : WordAt u (wordAddr which writer) fd := by
  have k := wordAddr_index which writer
  have small : wordIndex which writer < 6 := by cases which <;> cases writer <;> decide
  have address := fd_pipes (a := wordAddr which writer) (by omega) (by omega)
  by_cases own : ∃ i, d = .run i ∧ Control.selected s ∧ s.RIP ∈ bssFdWriterPCs
  · obtain ⟨i,rfl,on,writerPC⟩ := own
    obtain ⟨p,mem,span⟩ := path _ (here_capture on)
    have checks := List.all_eq_true.mp (List.all_eq_true.mp (writers which writer) _ mem) _ writerPC
    have has := has_of_on span
    change p.has s.RIP.toNat = true at has
    simp only [has,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at checks
    rcases checks with wipe | ⟨f,_,hit⟩
    · exact (unwiped i rfl on wipe).elim
    · obtain ⟨loc,ne⟩ := Bool.and_eq_true_iff.mp hit
      have pc := beq_iff_eq.mp loc
      have diff := bne_iff_ne.mp ne
      have target := f.at_reset inv src on pc
      have keep := (f.close.reset_bytes inv src on pc step after).2.1
      rw [k] at word ⊢
      exact fun j lt => (keep _ small (by omega) j lt).trans (word j lt)
  · by_cases alloc : ∃ a, ∃ c : KernelData.PendingSyscall s.external pid1,
        d = .reply a ∧ s.external.pendingSyscall? pid1 = some c ∧ Engine.syscallNumber c.entry.context = 293
    · obtain ⟨a,c,rfl,pending,nr⟩ := alloc
      obtain ⟨ip,actual,caller,body,_⟩ := pending_allocation inv src c nr
      obtain ⟨ref,found,_,buf,_⟩ := body.call
      have sameCall : ref = c := Option.some.inj (found.symm.trans pending)
      subst ref
      obtain ⟨p,mem,span⟩ := path _ (here_pending c)
      have has := has_of_on span
      rw [ip] at has
      have checked := List.all_eq_true.mp (allocations which writer) _ mem
      simp only [has,Bool.not_true,Bool.false_or,List.contains_iff_mem] at checked
      have ordered := later_address checked span.2.2 caller
      have bound : wordAddr which writer + 4 ≤ (Engine.syscallArguments c.entry.context).arg1.toNat := by
        rw [buf]; cases writer <;> simp [wordAddr] <;> omega
      intro j lt
      change j < 4 at lt
      exact (pipe2_keeps src step pending nr _ (address j lt) (.inl (by omega))).trans (word j lt)
    · exact fun j lt => (bss inv src step (fun i dec sel wr => own ⟨i,dec,sel,wr⟩)
        (fun a c dec pending nr => alloc ⟨a,c,dec,pending,nr⟩) _ (address j lt)).trans (word j lt)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeLifetime
