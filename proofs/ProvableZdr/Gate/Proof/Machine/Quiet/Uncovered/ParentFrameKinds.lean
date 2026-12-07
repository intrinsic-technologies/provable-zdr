import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameTag
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadySite
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReplySite
import ProvableZdr.Gate.Contracts.Wire.Frames

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Sub.Kept Pid1Entries Pid1Entries.Reply

private theorem kind_byte (f : Frame) : f.encode[3]! = f.kind := by
  unfold Frame.encode
  have a : ("ZG1".toUTF8.push f.kind).size = 4 := by simp; decide
  have b : ("ZG1".toUTF8.push f.kind ++ Hpke.be 4 f.body.size).size = 8 := by simp [be_size,show "ZG1".utf8ByteSize = 3 by decide]
  rw [getElem!_pos _ (3 : Nat) (by rw [ByteArray.size_append,b]; omega),
    ByteArray.getElem_append_left (by omega), ByteArray.getElem_append_left (by omega)]
  rfl

private theorem encoded_tag {s : KernelState} {f : Frame} (bs : bytesAt s 0x5510e1 f.encode) :
    Control.gateByte s 0x5510e4 = some f.kind := by
  have size : 3 < f.encode.size := by rw [encoded_size]; omega
  have byte := Contracts.Wire.gateByte_of_bytesAt bs ⟨3,size⟩
  have tag := kind_byte f
  rw [getElem!_pos _ (3 : Nat) size] at tag
  exact byte.trans (congrArg some tag)

private theorem kind_length {h f next} (phase : (monAt installed h).session.phase = .sending f next)
    (late : PastLoad h) (rep : Bool)
    (len : BitVec.ofNat 64 f.encode.size = (if rep then 0x3641 else 29)) :
    f.kind = (if rep then 0x82 else 0x85) := by
  have prov := prov_monAt h
  rw [phase] at prov
  rcases prov with ⟨rfl,_⟩ | ⟨kind,key,rfl⟩ | ⟨k,ready,_⟩ | ⟨k,i,plain,sealed,_⟩
  · rw [encoded_size] at len
    change BitVec.ofNat 64 8 = _ at len
    cases rep <;> exact absurd len (by decide)
  · exact (late [] key (by simp [List.append_nil,phase,Contracts.Reply.keyOf,Contracts.Reply.cutMon])).elim
  · rw [Contracts.Wire.ready_write_length ready] at len
    cases rep
    · exact sealReady_kind ready
    · exact absurd len (by decide)
  · rw [Contracts.Wire.reply_write_length sealed] at len
    cases rep
    · exact absurd len (by decide)
    · exact Contracts.Attempt.sealRep_kind sealed

private theorem count_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (rep : Bool) (pc : s.RIP = if rep then 0x400f76 else 0x400e5f) :
    s.regValue .rdx = if rep then 0x3641 else 29 := by
  cases rep
  · change s.RIP = 0x400e5f at pc
    obtain ⟨_,e,_,_,ix,_,on,atX,run,cap⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
      ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) (q := 0x400e5a) inv src sel (congrArg BitVec.toNat pc)
        (by decide +kernel) (by decide)
    have val : s.regValue .rdx = e.after.regValue .rdx := congrArg (fun c => c.get .rdx) cap
    exact val.trans (F400980P1.row400e5a.step ix.endpoint.refined.machine on (BitVec.eq_of_toNat_eq atX) run).1.writes
  · change s.RIP = 0x400f76 at pc
    obtain ⟨_,e,_,_,ix,_,on,atX,run,cap⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
      ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) (q := 0x400f71) inv src sel (congrArg BitVec.toNat pc)
        (by decide +kernel) (by decide)
    have val : s.regValue .rdx = e.after.regValue .rdx := congrArg (fun c => c.get .rdx) cap
    exact val.trans (F400980P2.row400f71.step ix.endpoint.refined.machine on (BitVec.eq_of_toNat_eq atX) run).1.writes

/-- For the frame supplied by the send memory cut, the compiled CALL and the
observer site agree on its kind at every one of the five send arrivals. -/
theorem frame_kinds {h s w i u es f next} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es) (on : Control.selected u)
    (target : u.RIP.toNat ∈ ReleasePC.frameWrites) (phase : (monAt installed h).session.phase = .sending f next)
    (bs : bytesAt u 0x5510e1 f.encode) (len : u.regValue .rdx = BitVec.ofNat 64 f.encode.size) :
    (siteAt h s).output = some f.kind ∧ writeKind u.RIP.toNat = some f.kind := by
  set_option maxRecDepth 65536 in
  have from_ := gate_sources [0x400d88,0x400e5f,0x400f76,0x401074,0x401163] ReleasePC.frameWrites
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) inv src sel run on target
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at from_
  rcases from_ with at_ | at_ | at_ | at_ | at_
  · have pc : s.RIP = 0x400d88 := BitVec.eq_of_toNat_eq at_
    obtain ⟨eff,ext⟩ := Pid1Entries.plain F400980P1.row400d88 inv.endpoint.refined.machine sel pc run (fun _ => rfl)
    have rip : u.RIP = 0x400d8b := eff.rip
    have same : Control.gateByte u 0x5510e4 = Control.gateByte s 0x5510e4 := by simp only [Control.gateByte,ext]
    have kind := Option.some.inj ((encoded_tag bs).symm.trans (same.trans (doc_tag inv src sel pc)))
    rw [doc_frame_site inv src sel pc,rip,kind]; decide
  · have pc : s.RIP = 0x400e5f := BitVec.eq_of_toNat_eq at_
    obtain ⟨eff,ext⟩ := Pid1Entries.plain F400980P1.row400e5f inv.endpoint.refined.machine sel pc run (fun _ => rfl)
    have rip : u.RIP = 0x400e66 := eff.rip
    have same : u.regValue .rdx = s.regValue .rdx := eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl
    have value := count_at inv src sel false pc
    have kind := kind_length phase (past_load_at_main inv src sel (by rw [pc]; decide +kernel)) false (len.symm.trans (same.trans value))
    rw [Ready.frame_site inv src sel pc,rip,kind]; decide
  · have pc : s.RIP = 0x400f76 := BitVec.eq_of_toNat_eq at_
    obtain ⟨eff,ext⟩ := Pid1Entries.plain F400980P2.row400f76 inv.endpoint.refined.machine sel pc run (fun _ => rfl)
    have rip : u.RIP = 0x400f7d := eff.rip
    have same : u.regValue .rdx = s.regValue .rdx := eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl
    have value := count_at inv src sel true pc
    have kind := kind_length phase (past_load_at_main inv src sel (by rw [pc]; decide +kernel)) true (len.symm.trans (same.trans value))
    rw [rep_frame_site inv src sel pc,rip,kind]; decide
  · have pc : s.RIP = 0x401074 := BitVec.eq_of_toNat_eq at_
    obtain ⟨eff,ext⟩ := Pid1Entries.plain F400980P2.row401074 inv.endpoint.refined.machine sel pc run (fun _ => rfl)
    have rip : u.RIP = 0x40107b := eff.rip
    have same : Control.gateByte u 0x5510e4 = Control.gateByte s 0x5510e4 := by simp only [Control.gateByte,ext]
    have kind := Option.some.inj ((encoded_tag bs).symm.trans (same.trans (fail_tag inv src sel (.inl pc))))
    rw [fail_frame_site inv src sel (.inl pc),rip,kind]; decide
  · have pc : s.RIP = 0x401163 := BitVec.eq_of_toNat_eq at_
    obtain ⟨eff,ext⟩ := Pid1Entries.plain F400980P2.row401163 inv.endpoint.refined.machine sel pc run (fun _ => rfl)
    have rip : u.RIP = 0x40116a := eff.rip
    have same : Control.gateByte u 0x5510e4 = Control.gateByte s 0x5510e4 := by simp only [Control.gateByte,ext]
    have kind := Option.some.inj ((encoded_tag bs).symm.trans (same.trans (fail_tag inv src sel (.inr pc))))
    rw [fail_frame_site inv src sel (.inr pc),rip,kind]; decide

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
