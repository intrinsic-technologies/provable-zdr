import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadOpenOnly
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadScrubPhase
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendScrub

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census Sub.Kept Pid1Entries

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- No LOAD instruction emits another output frame before the model-file create.
The only possible syscall in the interval to the scrub is the creating open. -/
theorem scrub_cursor {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401000) : w.ready = false ∧ w.next = 0 := by
  obtain ⟨kw,keys,_,_,_,_,weights⟩ := scrub_phase inv src sel pc
  obtain ⟨pre,e,_,tail,i,cut,prior,dec,on,anchor,_,_,stay,_⟩ := Row.holds_regs_src Chunk.scrubRow Chunk.scrubRow_closed
    (by simp [Chunk.scrubRow,Chunk.loadCreateRow]) rfl (by simp [Chunk.scrubRow,Chunk.loadCreateRow])
    inv src _ (here_capture sel) ⟨⟨0x400fe7,0x401000,[]⟩,by decide,
      by change 0x400fe7 ≤ s.RIP.toNat; rw [pc]; decide,by change s.RIP.toNat ≤ 0x401000; rw [pc]; decide,List.nil_prefix⟩
  have ip : e.before.RIP.toNat = 0x400fb8 := by
    rcases anchor with ⟨_,a,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact Nat.le_antisymm hi lo
    · simp [Chunk.scrubRow,Chunk.loadCreateRow] at bad
  have vis := (read_trace prior (src_prefix src cut)).2.1.visible _ (Control.activeContext on.1 on.2)
  change Vis e.before.RIP.toNat pre e.before _ at vis
  rw [ip] at vis
  change ArrivalAt 4 1 _ _ _ ∧ _ at vis
  obtain ⟨base,s0,w0,body,since,_,_,_,_,state⟩ := vis.1
  obtain ⟨_,_,_,_,_,ready,_⟩ := record_load since.record ((since.static _ (.inr ⟨by decide,by decide⟩)).symm.trans state)
  obtain ⟨readTail,split,readQuiet⟩ := since.tail
  have complete : h = base ++ (readTail ++ e :: tail) := by simp [cut,split]
  apply Receive.cursor_zero_of_quiet_suffix since.inv0 (complete ▸ inv) ready
  intro x mem
  rcases List.mem_append.mp mem with read | rest
  · exact readQuiet x read
  rcases List.mem_cons.mp rest with rfl | inside
  · obtain ⟨b,d,u,es⟩ := x
    cases dec
    exact (Launch.pid1_run_noEmission (h := pre) (src_prefix src cut).machine on.1 (PhaseSrc.anchor_step inv cut rfl)).1
  obtain ⟨visited,post,whole⟩ := List.append_of_mem inside
  let front := pre ++ e :: visited
  have eq : h = front ++ x :: post := by simp [cut,whole,front]
  obtain ⟨_,arch⟩ := Sub.Pid1FdSources.inv_at inv eq
  have sf := src_prefix src eq
  have st := Sub.Pid1FdSources.step_at inv eq
  have child : outstandingChild front = none := by
    cases hchild : outstandingChild front with
    | none => rfl
    | some tid =>
      have bad := Files.post_launch_append installed front (x :: post) (Files.outstanding_post arch hchild)
      rw [← eq,weights] at bad; exact bad.elim
  obtain ⟨b,d,u,es⟩ := x
  by_cases own : ∃ j, d = .run j ∧ Control.selected b
  · obtain ⟨j,rfl,active⟩ := own
    exact (Launch.pid1_run_noEmission (h := front) sf.machine active.1 st).1
  cases call : (Edge.mk b d u es).call with
  | none =>
    exact (idleFrame arch sf.machine child st (fun j dj active => own ⟨j,dj,active⟩) call).quiet
  | some c =>
    obtain ⟨_,_,empty,_⟩ := reply arch sf st (call_pid1 arch child call) call (by
      intro task entry found held
      have rows : Coverage.syscallRows.all (fun row => ReleasePC.reached row.1) = true := by decide +kernel
      obtain ⟨p,member,live⟩ := stay visited ⟨b,d,u,es⟩ post whole (Pid1Prov.savedIssueContext entry)
        (.inr ⟨_,_,found,held,rfl⟩) (List.all_eq_true.mp rows
          ((Pid1Prov.savedIssueContext entry).RIP.toNat,(Engine.syscallNumber entry.context).toNat)
          (PhaseSrc.saved_row sf.machine found held))
      exact Chunk.only_create arch sf found held member live)
    change es = [] at empty
    change es.filterMap _ = []
    rw [empty]; rfl

/-- The only remaining LOAD-machine input at the scrub is the crypto output in memory
at the creating CALL. -/
def KeyStores : Prop :=
  ∀ {h s w kw keys}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP = 0x400fdc →
    (monAt installed h).session.phase = .creating kw keys → keysAt s keys ∧ bytesAt s 0x4510a0 kw

theorem load_scrub_at_stores {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s) (pc : s.RIP = 0x401000)
    (run : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (target : u.RIP = 0x40108a) :
    (∀ {pre e tail v kw keys}, h = pre ++ e :: tail → Invariant installed pre e.before v →
      SourceFacts pre e.before → Control.selected e.before → e.before.RIP = 0x400fdc →
      (monAt installed pre).session.phase = .creating kw keys → keysAt e.before keys ∧ bytesAt e.before 0x4510a0 kw) →
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  intro stores
  obtain ⟨pre,e,tail,v,kw,keys,rest,cut,prior,active,call,creating,weights,size,input,index,keep⟩ :=
    scrub_keys inv src sel pc
  obtain ⟨ks,wrap⟩ := stores cut prior (src_prefix src cut) active call creating
  obtain ⟨keysNow,wrapNow⟩ := keep ks wrap
  obtain ⟨_,ext,_,_⟩ := Receive.jumpForm_step_exact (.jmp32 0x85) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run
  apply scrub_of_record inv hist quiet on target ext
  rw [weights]
  exact ⟨create_state inv src sel pc,⟨rest,input⟩,keysNow,wrapNow,size,by decide,Chunk.scrub_index inv src sel pc,
    (scrub_cursor inv src sel pc).1,index⟩

theorem load_scrub_of_stores (stores : KeyStores) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s) (pc : s.RIP = 0x401000)
    (run : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (target : u.RIP = 0x40108a) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w :=
  load_scrub_at_stores inv src hist sel pc run quiet on target (fun _ => stores)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
