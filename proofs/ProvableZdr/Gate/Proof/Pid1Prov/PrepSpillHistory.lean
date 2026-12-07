import ProvableZdr.Gate.Proof.Pid1Prov.PrepRegion
import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Launch X86 X86Proofs X86.UserProcess

def requestPointerSpill (e : Edge) : Prop :=
  ∃ i, e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = 0x402bdf

private theorem offset_at_spill {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x402bdf) (step : Engine.step P s (.run i) = .next u es)
    (control : Control.MachineControl (h ++ [⟨s,.run i,u,es⟩]) u) (after_ : Control.selected u) :
    memLoad u.external 0x44e038 64 = memLoad s.external 0x44e038 64 := by
  apply Receive.memLoad_of_gateByte_eq inv.endpoint.refined.machine sel control after_ (by decide) (by decide) (by decide)
  intro j small
  apply (WriteCensus.W4011a0P06.write402bdf inv sel pc step).1
  rintro ⟨k,lt,eq⟩
  change j < 8 at small
  change k < 8 at lt
  change 0x44e038+j = ((0x447a98 : BitVec 64) + BitVec.ofNat 64 k).toNat at eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64)] at eq
  change 0x44e038+j = (0x447a98+k) % 2^64 at eq
  rw [Nat.mod_eq_of_lt (by omega)] at eq
  omega

/-- One executed pointer store and the bytes it left in this preparation. -/
private def SpillOrigin (h : List Edge) (s : KernelState) : Prop :=
  ∃ pre e rest i v, h = pre ++ e :: rest ∧ Control.selected e.before ∧ e.before.RIP = 0x402bdf ∧
    e.decision = .run i ∧ Control.selected e.after ∧ Invariant installed (pre ++ [e]) e.after v ∧
    memLoad e.after.external 0x44e038 64 = memLoad e.before.external 0x44e038 64 ∧
    (∀ x ∈ rest, ¬ requestPointerSpill x) ∧ configPointer e.after = 0x44e008 ∧ ∀ a, configByte a → Control.gateByte s a = Control.gateByte e.after a

private theorem spillOrigin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) (inside : AfterPrepSpill h s) : SpillOrigin h s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ load =>
    rcases inside with ⟨_,member,_⟩ | ⟨pc,⟨ctx,found,ip⟩,site,_⟩
    · simp [callStack] at member
    · have bootIP := Control.bootContext (boot_machine (img := Img.image) rfl load).entry (boot_pid1_process load).2 ctx found
      have eq := ip.symm.trans bootIP
      rw [eq] at site; exact ((by decide +kernel : (0x400000 : Nat) ∉ prepPCs) site).elim
  | @snoc pre t d u es _ step ih =>
    let e : Edge := ⟨t,d,u,es⟩
    obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [e])
    have prior : Invariant installed pre t v := by simpa using archive
    obtain ⟨⟨mi,extra⟩,_⟩ := src.past (pre := pre) (x := e) (tail := []) rfl
    have older : SourceFacts pre t := ⟨mi,extra,fun {p x tail} cut =>
      src.past (pre := p) (tail := tail ++ [e]) (by simp [cut,e])⟩
    have history : PreparationHistory pre := fun {p x tail} cut =>
      stages (pre := p) (tail := tail ++ [e]) (by simp [cut,e])
    by_cases store : ∃ i, d = .run i ∧ Control.selected t ∧ t.RIP = 0x402bdf
    · obtain ⟨i,rfl,on,pc⟩ := store
      have row := (F4011a0P06.step402bdf prior on pc step).1
      have after_ : Control.selected u := ⟨row.current.trans on.1,row.task ▸ on.2⟩
      exact ⟨pre,_,[],i,w,rfl,on,pc,rfl,after_,inv,offset_at_spill prior on pc step inv.endpoint.refined.machine after_,by simp,
        configPointer_after_requestStore prior extra.transfers older.prefixMachine on pc step,fun _ _ => rfl⟩
    · have region := (beforePrepSpillRegion prior older step inside).resolve_right store
      obtain ⟨front,x,body,j,w0,cut,on,pc,choice,atU,past,offset,last,lit,kept⟩ := ih prior older history region
      have st := stage_afterPrepSpill (stages (pre := pre) (e := e) (tail := []) rfl) region
      have last' : ∀ y ∈ body ++ [e], ¬ requestPointerSpill y := by
        intro y mem
        rcases List.mem_append.mp mem with inBody | atEdge
        · exact last y inBody
        · obtain rfl := List.mem_singleton.mp atEdge
          exact store
      refine ⟨front,x,body ++ [e],j,w0,by simp [e,cut],on,pc,choice,atU,past,offset,last',lit,?_⟩
      intro a watched
      have frame := prepStage_configByte_of_table prior older st
        (fun i eq sel ip => store ⟨i,eq,sel,BitVec.toNat_inj.mp ip⟩) step watched
      exact frame.trans (kept a watched)

/-- At any selected CONFIG read the pointer is the one saved by this very
request. The configured deadline offset is the word at the source of that store. -/
theorem configWords_at_read_of_table {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) (on : Control.selected s) (pc : s.RIP = 0x4036ab) :
    configPointer s = 0x44e008 ∧ ∃ pre e rest i, h = pre ++ e :: rest ∧ Control.selected e.before ∧
      e.before.RIP = 0x402bdf ∧ e.decision = .run i ∧ Control.selected e.after ∧
      (∀ x ∈ rest, ¬ requestPointerSpill x) ∧
      memLoad s.external 0x44e038 64 = memLoad e.before.external 0x44e038 64 := by
  have inside : AfterPrepSpill h s := .inr ⟨_,⟨_,Control.activeContext on.1 on.2,pc⟩,by decide +kernel,by decide⟩
  obtain ⟨pre,e,rest,i,_,cut,srcOn,ip,run,after_,prior,frame,last,lit,bytes⟩ := spillOrigin inv src stages inside
  obtain ⟨ptr,offset⟩ := configWords_of_gateBytes prior.endpoint.refined.machine after_ inv.endpoint.refined.machine on bytes
  exact ⟨ptr.trans lit,pre,e,rest,i,cut,srcOn,ip,run,after_,last,offset.trans frame⟩

/-- The fork-monitor cut with the CONFIG pointer discharged. The only remaining
physical value is the reply offset at this request's earlier spill. -/
theorem forkMonitor_at_requestSpill_of_table {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ front read tail pre spill body i, h = front ++ read :: tail ∧ front = pre ++ spill :: body ∧
      Control.selected read.before ∧ read.before.RIP = 0x4036ab ∧ (∃ j, read.decision = .run j) ∧
      Control.selected spill.before ∧ spill.before.RIP = 0x402bdf ∧ spill.decision = .run i ∧
      (∀ x ∈ body, ¬ requestPointerSpill x) ∧ (read.before.regValue .r13).extractLsb' 0 8 = 0 ∧
      StartingPost front ∧ configPointer read.before = 0x44e008 ∧
      (ActiveSetupPassed front → memLoad spill.before.external 0x44e038 64 = 500200 →
        ∃ i input output status req weights q keys kill reply,
          (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧
          (monAt installed h).session.phase = .forking keys i kill reply ∧ q.t.isSome = true ∧ q.child = none ∧
          q.pipes[0]? = some input ∧ q.pipes[1]? = some output ∧ q.pipes[2]? = some status ∧
          ChildFds.ForkRequest h i req weights) := by
  obtain ⟨beforeClose,jump,idle,read,tail,_,cut,_,_,_,_,_,on,pc,executed,clear,start,monitor⟩ :=
    closeJump_at_fork_of_table inv src stages pending nr
  let front := beforeClose ++ jump :: idle
  have split : h = front ++ read :: tail := by simp [front,cut]
  obtain ⟨v,arch⟩ := inv.prefix front.length read (by simp [split])
  have prior : Invariant installed front read.before v := by simpa [split] using arch
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past split
  have facts : SourceFacts front read.before := ⟨mi,extra,fun {p x rest} eq =>
    src.past (pre := p) (tail := rest ++ read :: tail) (by simp [split,eq])⟩
  have chain : PreparationHistory front := fun {p x rest} eq =>
    stages (pre := p) (tail := rest ++ read :: tail) (by simp [split,eq])
  obtain ⟨ptr,pre,spill,body,i,cut',selected,ip,ran,_,last,offset⟩ :=
    configWords_at_read_of_table prior facts chain on pc
  exact ⟨front,read,tail,pre,spill,body,i,split,cut',on,pc,executed,selected,ip,ran,last,clear,start,ptr,
    fun good value => monitor good ptr (offset.trans value)⟩

end ProvableZdr.Gate.Proof.Pid1Prov
