import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputCopy
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainMarkerSplit

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open Census WriteCensus Pid1Entries.Phase

private abbrev off (used : Nat) := BitVec.ofNat 64 used
private abbrev ptr (used : Nat) := (0x5510f1 : BitVec 64) + off used + 9

inductive OutputSetup (used : Nat) (pc : BitVec 64) (get : Syntax.Reg → BitVec 64) (cf : Bool) : Prop where
  | beginSetup (ip : pc = 0x405742) (si : get .rsi = off used)
  | negate (ip : pc = 0x405749) (si : get .rsi = off used) (len : get .r13 = off used + 0xffffffffffffc9e8)
  | compare (ip : pc = 0x40574c) (si : get .rsi = off used) (len : get .r13 = 0x3618 - off used)
  | load (ip : pc = 0x405753) (si : get .rsi = off used) (len : get .r13 = 0x3618 - off used) (flag : cf = decide (used < 0x3618))
  | save (ip : pc = 0x40575b) (si : get .rsi = off used) (len : get .r13 = 0x3618 - off used) (flag : cf = decide (used < 0x3618)) (base : get .rax = 0x5510f1)
  | address (ip : pc = 0x40575e) (si : get .rsi = off used) (bx : get .rbx = off used) (len : get .r13 = 0x3618 - off used) (flag : cf = decide (used < 0x3618)) (base : get .rax = 0x5510f1)
  | scratch (ip : pc = 0x405763) (bx : get .rbx = off used) (len : get .r13 = 0x3618 - off used) (flag : cf = decide (used < 0x3618)) (buf : get .rbp = ptr used)
  | pick (ip : pc = 0x40576b) (bx : get .rbx = off used) (len : get .r13 = 0x3618 - off used) (flag : cf = decide (used < 0x3618)) (buf : get .rbp = ptr used) (tmp : get .rax = 0x447bb0)
  | limit (ip : pc = 0x40576f) (bx : get .rbx = off used) (len : get .r13 = 0x3618 - off used) (flag : cf = decide (used < 0x3618)) (buf : get .rbp = if used < 0x3618 then ptr used else 0x447bb0)
  | count (ip : pc = 0x405774) (bx : get .rbx = off used) (len : get .r13 = 0x3618 - off used) (flag : cf = decide (used < 0x3618)) (buf : get .rbp = if used < 0x3618 then ptr used else 0x447bb0) (tmp : get .rax = 1024)

structure DrainRegs (used : Nat) (get : Syntax.Reg → BitVec 64) : Prop where
  saved : get .rbx = BitVec.ofNat 64 used
  window : OutputWindow used (get .rbp).toNat (get .r13).toNat

theorem DrainRegs.keep {n g g'} (reg : DrainRegs n g)
    (same : ∀ r ∈ [.rbx,.rbp,.r13], g' r = g r) : DrainRegs n g' := by
  exact ⟨(same .rbx (by simp)).trans reg.saved,by rw [same .rbp (by simp),same .r13 (by simp)]; exact reg.window⟩

set_option hygiene false in
local macro "setup_step " row:ident wr:ident dest:term : tactic => `(tactic|
  (obtain ⟨eff,su,regs,same⟩ := reg_step $row (d := $dest) (fun _ => rfl) $wr inv sel ip run
   refine ⟨su,same,?_⟩))

/-- The measured loop setup saves the exact offset and selects the corresponding destination and count. -/
theorem outputSetup_step (source : ReachedSource) {h s w i u es used}
    (inv : Invariant installed h s w) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (bound : used ≤ 0x3618)
    (stage : OutputSetup used s.RIP s.regValue (StatusFlags.ofRFLAGS s.RFLAGS).CF) :
    Control.selected u ∧ (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
      (OutputSetup used u.RIP u.regValue (StatusFlags.ofRFLAGS u.RFLAGS).CF ∨
        (u.RIP = 0x405778 ∧ DrainRegs used u.regValue)) := by
  have natOff : (off used).toNat = used := Nat.mod_eq_of_lt (by omega)
  cases stage with
  | beginSetup ip si =>
    setup_step F4011a0P17.row405742 W4011a0P17.write405742 .r13
    exact .inl (.negate eff.rip ((regs .rsi (by decide)).trans si)
      ((show u.regValue .r13 = s.regValue .rsi + 0xffffffffffffc9e8 from eff.writes).trans (by rw [si])))
  | negate ip si len =>
    setup_step F4011a0P18.row405749 W4011a0P18.write405749 .r13
    exact .inl (.compare eff.rip ((regs .rsi (by decide)).trans si)
      ((show u.regValue .r13 = -(s.regValue .r13) from eff.writes).trans (by rw [len]; bv_omega)))
  | compare ip si len =>
    setup_step F4011a0P18.row40574c W4011a0P18.write40574c .r8
    exact .inl (.load eff.rip ((regs .rsi (by decide)).trans si) ((regs .r13 (by decide)).trans len)
      ((show (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .rsi).toNat < 0x3618) from eff.flags.1).trans (by rw [si,natOff])))
  | load ip si len flag =>
    setup_step F4011a0P18.row405753 W4011a0P18.write405753 .rax
    have sp : s.regValue .rsp = 0x4479d0 := phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide))
    have ax : u.regValue .rax = memLoad s.external (s.regValue .rsp + 0x1c8) 64 := eff.writes
    rw [sp] at ax
    exact .inl (.save eff.rip ((regs .rsi (by decide)).trans si) ((regs .r13 (by decide)).trans len)
      (by rw [flags_of_effect eff rfl]; exact flag) (ax.trans (Pid1Prov.outputSpill inv (source inv) sel ip)))
  | save ip si len flag base =>
    setup_step F4011a0P18.row40575b W4011a0P18.write40575b .rbx
    exact .inl (.address eff.rip ((regs .rsi (by decide)).trans si)
      ((show u.regValue .rbx = s.regValue .rsi from eff.writes).trans si) ((regs .r13 (by decide)).trans len)
      (by rw [flags_of_effect eff rfl]; exact flag) ((regs .rax (by decide)).trans base))
  | address ip si bx len flag base =>
    setup_step F4011a0P18.row40575e W4011a0P18.write40575e .rbp
    have buf : u.regValue .rbp = s.regValue .rax + (s.regValue .rsi <<< (0 : Nat)) + 9 := eff.writes
    exact .inl (.scratch eff.rip ((regs .rbx (by decide)).trans bx) ((regs .r13 (by decide)).trans len)
      (by rw [flags_of_effect eff rfl]; exact flag) (by rw [buf,base,si,BitVec.shiftLeft_zero]))
  | scratch ip bx len flag buf =>
    setup_step F4011a0P18.row405763 W4011a0P18.write405763 .rax
    have sp : s.regValue .rsp = 0x4479d0 := phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide))
    exact .inl (.pick eff.rip ((regs .rbx (by decide)).trans bx) ((regs .r13 (by decide)).trans len)
      (by rw [flags_of_effect eff rfl]; exact flag) ((regs .rbp (by decide)).trans buf)
      ((show u.regValue .rax = s.regValue .rsp + 0x1e0 from eff.writes).trans (by rw [sp]; decide)))
  | pick ip bx len flag buf tmp =>
    setup_step F4011a0P18.row40576b W4011a0P18.write40576b .rbp
    have cv : u.regValue .rbp = if !(StatusFlags.ofRFLAGS s.RFLAGS).CF then s.regValue .rax else s.regValue .rbp := eff.writes
    exact .inl (.limit eff.rip ((regs .rbx (by decide)).trans bx) ((regs .r13 (by decide)).trans len)
      (by rw [flags_of_effect eff rfl]; exact flag) (by by_cases b : used < 0x3618 <;> simp [cv,flag,b,tmp,buf]))
  | limit ip bx len flag buf =>
    setup_step F4011a0P18.row40576f W4011a0P18.write40576f .rax
    exact .inl (.count eff.rip ((regs .rbx (by decide)).trans bx) ((regs .r13 (by decide)).trans len)
      (by rw [flags_of_effect eff rfl]; exact flag) ((regs .rbp (by decide)).trans buf) eff.writes)
  | count ip bx len flag buf tmp =>
    setup_step F4011a0P18.row405774 W4011a0P18.write405774 .r13
    have cv : u.regValue .r13 = if !(StatusFlags.ofRFLAGS s.RFLAGS).CF then s.regValue .rax else s.regValue .r13 := eff.writes
    refine .inr ⟨eff.rip,(regs .rbx (by decide)).trans bx,?_⟩
    rw [regs .rbp (by decide),buf,cv,flag]
    by_cases small : used < 0x3618
    · simp only [small,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,len]
      apply Or.inl
      refine ⟨small,?_,?_⟩
      · simp only [ptr,BitVec.toNat_add,natOff]
        change ((0x5510f1+used)%2^64+9)%2^64 = 0x5510fa+used
        omega
      · rw [BitVec.toNat_sub_of_le (by change (off used).toNat ≤ 0x3618; omega),natOff]; rfl
    · exact .inr ⟨by omega,by simp [small],by simp [small,tmp]⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
