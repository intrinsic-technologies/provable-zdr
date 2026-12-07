import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
import ProvableZdr.Gate.Proof.Files.GoodCreatePresent

/-! # Origin of PID 1's model descriptor

A model file in slot 2 requires a successful model open returning descriptor 2.
The boot opens allocate slot zero. Neither a close, socket nor pipe allocation
can introduce a model-file target at another slot.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.Pid1OpenSites ForkHistory

def SlotModel (L : Ledger) : Prop := ∃ f, L 2 = some f ∧ f.target = .file 7

/-- An open of the model in the observed history allocated descriptor 2. -/
def ModelOpenTwo (e : Edge) : Prop := ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧
  c.args.arg2.toNat ∈ [0x800c1,0x80201] ∧ c.result = some 2

private theorem old_model {a b : OpenTarget} (kept : TargetKept a b) (model : b = .file 7) :
    a = .file 7 := by
  subst b
  rcases kept with same | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩
  · exact same.symm
  all_goals cases bad

private theorem kept_model {L L' : Ledger} (keep : SlotKept (L 2) (L' 2)) :
    SlotModel L' → SlotModel L := by
  rintro ⟨f,found,model⟩
  rw [found] at keep
  cases was : L 2 with
  | none => rw [was] at keep; contradiction
  | some g =>
    rw [was] at keep
    exact ⟨g,was,old_model keep.2 model⟩

private theorem model_reply_of_agreement (agree : SourceAgreement) {h s w answers u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,41,293])
    (model : SlotModel (pid1FdLedger (h ++ [⟨s,.reply answers,u,es⟩]))) :
    SlotModel (pid1FdLedger h) ∨ ModelOpenTwo ⟨s,.reply answers,u,es⟩ := by
  have agrees := agree inv src
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with nr | nr | nr | nr
  · have number : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq nr
    obtain ⟨r,v,ran,out,⟨_,keep⟩ | ⟨fd,f,value,low,_,keep⟩⟩ :=
      ledger_open inv src.machine step pending number agrees
    · exact .inl (kept_model (keep 2) model)
    · by_cases eq : 2 = fd
      · subst fd
        have flags : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1,0x80201] := by
          apply Classical.byContradiction
          intro boot
          have free := (pid1BootOpenSite_of_agreement agree inv src call number boot).1
          have empty := ledgerNone_of_descriptor agrees (free_descriptor_none free)
          have held := low.2 0 (by decide)
          rw [empty] at held
          contradiction
        obtain ⟨c,seen,pid,num,args⟩ : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧
            c.tid = pid1 ∧ c.nr = 2 ∧ c.args = Engine.syscallArguments call.entry.context := by
          simp [Edge.call,call.selected,pending,nr]
        obtain ⟨r',dispatch,finish⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
        rw [num,args] at dispatch
        obtain rfl := Except.ok.inj (dispatch.symm.trans ran)
        obtain ⟨tasks,_⟩ := Files.open_dispatch_tables ran
        have result := Files.quiet_reply_result seen pid out
          (fun _ got => inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using got)) finish
        exact .inr ⟨c,seen,pid,num,args ▸ flags,by simpa [value] using result⟩
      · exact .inl (kept_model (keep 2 eq) model)
  · obtain ⟨_,_,_,_,failed | freed⟩ := ledger_close inv src.machine step pending (BitVec.eq_of_toNat_eq nr) agrees
    · exact .inl (kept_model (failed.2.2 2) model)
    · by_cases same : 2 = ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
      · obtain ⟨f,got,_⟩ := model
        rw [same,freed.2.2.1] at got
        contradiction
      · exact .inl (kept_model (freed.2.2.2 2 same) model)
  · obtain ⟨_,_,_,_,failed | ⟨fd,g,id,_,_,slot,socket,keep⟩⟩ :=
      ledger_socket inv src.machine step pending (BitVec.eq_of_toNat_eq nr) agrees
    · exact .inl (kept_model (failed.2 2) model)
    · by_cases same : 2 = fd
      · obtain ⟨f,found,kind⟩ := model
        rw [same,slot] at found
        cases found
        rw [kind] at socket
        contradiction
      · exact .inl (kept_model (keep 2 same) model)
  · obtain ⟨_,_,_,_,failed | ⟨_,rd,wr,id,fr,fw,_,_,_,_,hr,tr,_,hw,tw,_,keep⟩⟩ :=
      ledger_pipe2 inv src.machine step pending (BitVec.eq_of_toNat_eq nr) agrees
    · exact .inl (kept_model (failed.2 2) model)
    · have skip {fd g} (slot : pid1FdLedger (h ++ [⟨s,.reply answers,u,es⟩]) fd = some g)
          (pipe : g.target = .pipe id) : 2 ≠ fd := by
        rintro rfl
        obtain ⟨f,found,kind⟩ := model
        cases Option.some.inj (slot.symm.trans found)
        rw [kind] at pipe
        contradiction
      exact .inl (kept_model (keep 2 (skip hr tr) (skip hw tw)) model)

/-- A live model slot at the end of an edge was already live at its source,
or this edge opened the model and returned descriptor 2. -/
theorem slotModel_step_of_agreement (agree : SourceAgreement) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es)
    (model : SlotModel (pid1FdLedger (h ++ [⟨s,d,u,es⟩]))) :
    SlotModel (pid1FdLedger h) ∨ ModelOpenTwo ⟨s,d,u,es⟩ := by
  cases hit : fdReply ⟨s,d,u,es⟩ with
  | none => exact .inl (pid1FdLedger_snoc_other hit ▸ model)
  | some pair =>
    obtain ⟨⟨a,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
    simp only [fdReply] at hit
    split at hit <;> try contradiction
    obtain ⟨call,pending,known⟩ := Option.bind_eq_some_iff.mp hit
    split at known <;> try contradiction
    exact model_reply_of_agreement agree inv src step pending (by assumption) model

theorem slotModel_step (frame : Pid1FdsFrame) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es)
    (model : SlotModel (pid1FdLedger (h ++ [⟨s,d,u,es⟩]))) :
    SlotModel (pid1FdLedger h) ∨ ModelOpenTwo ⟨s,d,u,es⟩ :=
  slotModel_step_of_agreement (agreesAt frame) inv src step model

/-- A file-7 target in slot 2 at a source has a completed model-open reply in its history. -/
theorem modelSlot_origin_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {f} (slot : descriptorFile? s pid1 2 = some f) (kind : f.target = .file 7) :
    ∃ e ∈ h, ModelOpenTwo e := by
  have history : SlotModel (pid1FdLedger h) → ∃ e ∈ h, ModelOpenTwo e := by
    apply SourceFacts.carried (X := fun g _ => SlotModel (pid1FdLedger g) → ∃ e ∈ g, ModelOpenTwo e) _ _ inv src
    · rintro _ _ _ _ ⟨_,found,_⟩
      cases found
    · intro g t c d u es prior facts ih step model
      let e : Edge := ⟨t,d,u,es⟩
      have lift (old : SlotModel (pid1FdLedger g)) : ∃ x ∈ g ++ [e], ModelOpenTwo x := by
        obtain ⟨x,mem,opened⟩ := ih old
        exact ⟨x,List.mem_append_left _ mem,opened⟩
      rcases slotModel_step_of_agreement agree prior facts step model with old | new
      · exact lift old
      · exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),new⟩
  have agrees := agree inv src
  cases was : pid1FdLedger h 2 with
  | none => rw [free_descriptor_none (agrees.free _ was)] at slot; contradiction
  | some g =>
    obtain ⟨q,got,_,kept⟩ := agrees.held 2 g was
    cases Option.some.inj (got.symm.trans slot)
    exact history ⟨g,was,old_model kept kind⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
