import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendHistory
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteCall
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplyIndex
import ProvableZdr.Gate.Contracts.Wire.CheckedWrite

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude Pid1Entries Pid1Entries.Reply Contracts.Wire

/-- A register-only edge into the first scrub instruction carries its source record. -/
theorem scrub_of_record {h s w i u es} (inv : Invariant installed h s w) (hist : h ≠ [])
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP = 0x40108a)
    (ext : u.external = s.external)
    (rec : RecordMemory s (rxAt installed h) (monAt installed h).session.phase w.ready w.next) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have owner := siteAt_snoc_none (h := h) (e := ⟨s,.run i,u,es⟩)
    (enterSite_none_of_quiet (show quietPC u.RIP.toNat = true by rw [pc]; decide))
  constructor
  · intro header _ hit; cases header <;> rw [pc] at hit <;> exact absurd hit (by decide)
  · intro d v ev c _ _ called pid; exact (Successor.user_no_call on called pid).elim
  · intro _ hit; rw [pc] at hit; exact absurd hit (by decide)
  · intro d v ev c _ _ called pid; exact (Successor.user_no_call on called pid).elim
  · intro _ _ hit; rw [pc] at hit; exact absurd hit (by decide)
  · intro _ _ hit; rw [pc] at hit; exact absurd hit (by decide)
  · intro _ _ hit; rw [pc] at hit; exact absurd hit (by decide)
  · intro _ _ hit; rw [pc] at hit; exact absurd hit (by decide)
  · intro _ _ _
    rw [quiet.2.2.1,quiet.2.2.2.2]
    exact record_keep (fun _ => by simp only [bytesAt,memory,ext,imp_self]) rec
  · exact fun _ => attested_of_run inv hist quiet (owner ▸ id) (by simp only [memory,ext])

private theorem public_cursors {rx a i f b j} (reserve : Reserve rx a i f b j) :
    (f.kind = 0x81 → a = false ∧ i = 0 ∧ b = false ∧ j = 0) ∧
    (f.kind = 0x85 → b = true ∧ j = 0) := by
  cases reserve with
  | fail => simp [Spec.Gate.fail]
  | doc data => obtain ⟨_,_,_,_,rfl⟩ := data; simp
  | ready _ sealedAt => rw [sealReady_kind sealedAt]; decide
  | reply _ sealedAt => rw [Contracts.Attempt.sealRep_kind sealedAt]; simp

private theorem public_record {rx : Received} {w : Cursor} {h s c f next old b j} {ch : SessionFd} {pre atReturn issued finish}
    (send : PendingSend installed pre finish c atReturn h issued old ch f next b j)
    (kind : f.kind = 0x81 ∨ f.kind = 0x85) (ready : w.ready = b) (index : w.next = j)
    (oldRec : SendRecord s rx f next old) :
    next ≠ .paused ∧ RecordMemory s rx next w.ready w.next := by
  have prov := prov_monAt pre
  rw [send.phase] at prov
  have cursors := public_cursors send.prepared.authorized
  rcases prov with ⟨rfl,_⟩ | ⟨doc,key,rfl⟩ | ⟨keys,sealedAt,rfl⟩ | ⟨keys,n,plain,sealedAt,_⟩
  · rcases kind with bad | bad <;> contradiction
  · obtain ⟨a,i,b,j⟩ := cursors.1 doc
    change RecordMemory s rx (.load key) old.ready old.next at oldRec
    exact ⟨by simp,by simpa only [ready,index,b,j,a,i] using oldRec⟩
  · have tag := sealReady_kind sealedAt
    obtain ⟨b,j⟩ := cursors.2 tag
    refine ⟨by simp,?_⟩
    simpa [SendRecord,tag,ready,index,b,j] using oldRec
  · rw [Contracts.Attempt.sealRep_kind sealedAt] at kind
    rcases kind with bad | bad <;> contradiction

/-- The DOC or READY write jumps to the scrub only after accepting the whole frame.
Its reservation and its saved record then agree with the current cursor. -/
theorem public_send_scrub {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP = 0x40108a)
    (jump : s.RIP = 0x400d93 ∨ s.RIP = 0x400e6f) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  obtain ⟨k,q,ip,zone,tag,miss⟩ : ∃ (k : Fin 4) (q : Fin 5), s.RIP = writeJump k ∧
      ((sendLeg q).2.1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ (sendLeg q).2.2) ∧
      (writeKind (sendLeg q).1 = some 0x81 ∨ writeKind (sendLeg q).1 = some 0x85) ∧
      failedNext k ≠ 0x40108a := by
    rcases jump with doc | ready
    · exact ⟨0,0,doc,by rw [doc]; decide,by decide,by decide⟩
    · exact ⟨1,1,ready,by rw [ready]; decide,by decide,by decide⟩
  obtain ⟨owner,origin⟩ := send_history q inv src sel zone
  obtain ⟨finish,ret,f,next,v,returned,actual,ext,dest⟩ := checked_write_run inv hist sel owner k ip i
  rw [run] at actual
  cases actual
  have full : ret = Int.ofNat f.encode.size := by
    apply Classical.byContradiction
    intro short
    rw [ite_eq_right short,pc] at dest
    exact miss dest.symm
  obtain ⟨pre,callPre,issued,post,old,atReturn,ch,b,j,c,_,last,_,_,_,_,pending,finished⟩ := returned.completed
  have which := pending.prepared.kindAtCall pending.pc
  rw [origin last] at which
  have kind := tag.imp (fun eq => Option.some.inj (which.symm.trans eq)) (fun eq => Option.some.inj (which.symm.trans eq))
  obtain ⟨_,ready,index,phase,record⟩ := finished full
  have ne : s.RIP.toNat ≠ ReleasePC.repCommitted := by rcases jump with x | x <;> rw [x] <;> decide
  rw [ite_eq_right ne] at record
  obtain ⟨normal,nextRecord⟩ := public_record (s := s) (w := w) pending kind ready index record
  apply scrub_of_record inv hist quiet on pc ext
  rw [phase normal]
  exact nextRecord

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
