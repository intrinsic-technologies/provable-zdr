import ProvableZdr.Gate.Proof.Machine.Quiet.RestChildWire

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.ChildReadEnds

private def keyEntryPCs := ReleasePC.failHeaders ++ [ReleasePC.attest, ReleasePC.document, ReleasePC.readFrame]

def outsideWire (n : Nat) : Bool :=
  !Successor.wirePCs.contains n && !(ReleasePC.recordScrub ≤ n && n ≤ ReleasePC.recordBack) &&
    !keyEntryPCs.contains n

/-- All wire cuts and key entries occur in the measured gate text. -/
theorem outsideWire_of_outside {pc : Nat} (outside : pc < 0x400000 ∨ 0x407000 ≤ pc) :
    outsideWire pc = true := by
  have clear (pcs : List Nat) (bounds : ∀ n ∈ pcs, 0x400000 ≤ n ∧ n < 0x407000) :
      pc ∉ pcs := fun mem => by
    obtain ⟨lo, hi⟩ := bounds pc mem
    omega
  have wire := clear Successor.wirePCs (by decide +kernel)
  have key := clear keyEntryPCs (by decide +kernel)
  have record : ¬(ReleasePC.recordScrub ≤ pc ∧ pc ≤ ReleasePC.recordBack) := by
    simp only [ReleasePC.recordScrub, ReleasePC.recordBack]
    omega
  simpa only [outsideWire, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, Bool.and_eq_false_imp, decide_eq_true_eq] using
    And.intro (And.intro wire (fun lo hi => record ⟨lo, hi⟩)) key

private theorem region_outside {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (kind : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a)
    (peer : PeerDecision s d) (sel : Control.selected u) : outsideWire u.RIP.toNat := by
  obtain ⟨tid,child,t,live⟩ : ∃ tid, tid ≠ pid1 ∧ ∃ t, s.external.task? tid = some t := by
    rcases kind with ⟨a,rfl⟩ | ⟨tid,a,rfl⟩
    · cases cur : s.external.current with
      | none =>
        obtain ⟨_, facts⟩ := src.machine.procs
        exact (reply_without_current cur facts.noNotification step).elim
      | some t => exact ⟨t,fun eq => peer (eq ▸ cur),current_task src.machine cur⟩
    · obtain ⟨t,_,_,live,_⟩ := Timerfd.resume_source step
      exact ⟨tid,peer,t,live⟩
  have tracked : outstandingChild h = some tid := by
    rcases inv.endpoint.refined.lifetime.domain.task tid
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some live)) with init | seen
    · exact (child init).elim
    · exact seen.symm
  have old := ForkSlot.region inv src tracked live
  rcases forkWait_step inv src old step (Sub.Kept.here_capture sel) with
    ⟨p, mem, lo, hi, _⟩ | ⟨pc, mem, _⟩
  · change p.lo ≤ u.RIP.toNat at lo
    change u.RIP.toNat ≤ p.hi at hi
    have table : ∀ p ∈ forkWaitSpans, (List.range (p.hi-p.lo+1)).all (fun j => outsideWire (p.lo+j)) := by decide +kernel
    have valid := List.all_eq_true.mp (table p mem) (u.RIP.toNat-p.lo) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le lo] using valid
  · exact (show ∀ p ∈ forkWaitExits, outsideWire p.2 by decide) _ mem

/-- PID 1's loaded BSS contains all 32 bytes of the retained attestation scalar. -/
theorem scalar_bytes {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∃ b : ByteArray, b.size = 32 ∧ bytesAt s 0x451040 b := by
  let b := octets ((List.range 32).map (fun j => (Control.gateByte s (0x451040+j)).getD 0))
  have size : b.size = 32 := by simp [b,octets,ByteArray.size]
  obtain ⟨t,found,_⟩ := src.machine.pid1.pid1Process.task
  obtain ⟨_,_,_,space,_,vm,_⟩ := inv.endpoint.refined.machine.images.source
  have spaceAt : s.external.space? t.space = some space := by
    rw [inv.endpoint.refined.machine.images.taskSpace t found]; exact vm
  have old : bytesAt s 0x451040 b := by
    apply Receive.bytesAt_of_observed_bytes found spaceAt
    intro i
    have bound : i.val < 32 := by simpa [b,octets] using i.isLt
    obtain ⟨v, read⟩ := Option.isSome_iff_exists.mp
      (inv.endpoint.refined.machine.images.gateBssReadable found (addr := 0x451040+i.val) (by omega) (by omega))
    rw [read]
    congr 1
    change v = ((List.range 32).map (fun j => (Control.gateByte s (0x451040+j)).getD 0))[i.val]'(by simp only [List.length_map,List.length_range]; exact bound)
    rw [List.getElem_map, List.getElem_range, read]
    rfl
  exact ⟨b, size, old⟩

/-- A child response preserves the exact 32 bytes of the attestation scalar.
The image layout makes the entire range readable at its source. -/
private theorem scalar_peer_response {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (kind : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a) (peer : PeerDecision s d) :
    memory u pid1 0x451040 32 = memory s pid1 0x451040 32 := by
  obtain ⟨b, size, old⟩ := scalar_bytes inv src
  have next := bytes_peer_response inv src step kind peer old
  simpa only [bytesAt,size] using next.trans old.symm

private theorem key_entry {s : KernelState} (outside : s.RIP.toNat ∉ keyEntryPCs) {site}
    (entered : enterSite s = some site) : site ∉ Successor.keySites := by
  have fail : s.RIP.toNat ∉ ReleasePC.failHeaders := fun mem => outside (List.mem_append_left _ mem)
  have rest : s.RIP.toNat ∉ [ReleasePC.attest, ReleasePC.document, ReleasePC.readFrame] :=
    fun mem => outside (List.mem_append_right _ mem)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at rest
  simp only [enterSite, fail, ite_false] at entered
  split at entered
  · cases entered
  · split at entered <;>
      first | contradiction | (cases entered <;> decide) |
        (split at entered <;> cases entered <;> decide) |
        (simp_all [ReleasePC.attest,ReleasePC.document,ReleasePC.readFrame])

/-- Away from the wire, record, and key-entry addresses, a selected task needs only
the retained scalar bytes to carry its wire refinement over a quiet edge. -/
theorem wire_selected_away {h s w d u es} (inv : Invariant installed h s w)
    (hist : h ≠ []) (quiet : NoEmission h s d u es) (sel : Control.selected u)
    (outside : outsideWire u.RIP.toNat) (scalar : memory u pid1 0x451040 32 = memory s pid1 0x451040 32) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  simp only [outsideWire,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,
    decide_eq_false_iff_not, Bool.and_eq_false_imp, decide_eq_true_eq] at outside
  apply Successor.wire_away (e := ⟨s,d,u,es⟩) (inv.endpoint.refined.wire hist) sel outside.1.1 _ _
    (by rw [quiet.2.2.2.2]) quiet.2.2.1 scalar
  · intro ⟨lo,hi⟩; exact outside.1.2 lo hi
  · intro mem
    simp only [siteAt,List.foldl_append,List.foldl_cons,List.foldl_nil] at mem
    cases entered : enterSite u with
    | none => simpa only [entered,Option.getD_none,siteAt] using mem
    | some site =>
      exact (key_entry outside.2 entered (by simpa only [entered,Option.getD_some] using mem)).elim

theorem wire_peer_response_selected {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (kind : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a)
    (peer : PeerDecision s d) (sel : Control.selected u) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  exact wire_selected_away inv hist quiet sel (region_outside inv src step kind peer sel)
    (scalar_peer_response inv src step kind peer)

/-- A response addressed to another task preserves the quiet wire both while
PID 1 is parked and while its user context is selected. -/
theorem wire_peer_response {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (kpc : CurrentKernelPc s) (hist : h ≠ [])
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (kind : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a) (peer : PeerDecision s d) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  by_cases cur : u.external.current = some pid1
  · apply wire_peer_response_selected inv src hist step quiet kind peer
    rcases kind with ⟨a,rfl⟩ | ⟨tid,a,rfl⟩
    · exact KernelPc.reply_current inv src.machine step cur
    · obtain ⟨r,ran,result⟩ := Resume.resume_cases step
      have chosen : r.kernel.current = some pid1 := by simpa only [result] using cur
      have before := (Pid1Phase.resume_kept inv src.machine ran).1.selected chosen
      rcases kpc before with sel | ⟨_,_,row,phase,_⟩
      · have same := Sub.PhaseWindows.childRetryPhase inv src.machine peer step
        change (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase at same
        have kept := congrArg (fun o : Option Task.Phase => o.any Task.Phase.isUser) same
        refine ⟨cur, ?_⟩
        rw [← sel.2]
        simpa only [Option.any_map, Function.comp_def] using kept
      · rw [VM.engine_resume_pending tid a before row phase] at step
        contradiction
  · exact wire_peer_response_deselected inv src hist step quiet kind peer cur

end ProvableZdr.Gate.Proof.QuietRest
