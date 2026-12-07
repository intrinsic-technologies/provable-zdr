import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSrc
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthSrc
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P2

/-! # The four scrub instances (slot loops)

`Scrub b P C` for the body wipes of `gate_main` at `0x400dca` (`rcx`, `rdx`) and `0x400edf`,
`0x40100c`, `0x4010ef` (`rax`, `rcx`): the rows are closed, the single steps come from the census
effect rows and the register table, the jcc from `jccAt_of`, the stores from the write census, and
the length bound at `b` from `r14Bound` (`Sub.Kept.r14_le_of_bound`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census
open WriteCensus

set_option maxRecDepth 100000

/-- The scrub at `0x400dca`. -/
theorem scrub_400dca_rows : ScrubRows 0x400dca .rcx .rdx where
  small := by decide
  closedA := by decide +kernel
  closedB := by decide +kernel
  closedC := by decide +kernel
  p3 := by decide +kernel
  p10 := by decide +kernel
  p14 := by decide +kernel
  p19 := by decide +kernel
  p22 := by decide +kernel
  p25 := by decide +kernel
  p31 := by decide +kernel
  p33 := by decide +kernel
  p71 := by decide +kernel
  p75 := by decide +kernel
  p78 := by decide +kernel
  r16 := by decide +kernel
  r27 := by decide +kernel
  r80 := by decide +kernel
  s0 := ownStep_keep F400980P1.row400dca rfl _ (by decide +kernel) fun hold => hold.writes
  s3 := ownStep_keep F400980P1.row400dcd rfl _ (by decide +kernel) fun hold => hold.writes
  s10 := ownStep_keep F400980P1.row400dd4 rfl _ (by decide +kernel)
    fun hold => ⟨hold.writes, hold.flags.2.2.2.1⟩
  j14 := jccAt_of (pc := 0x400dd8) (target := 0x400de5) 4 0x0b (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0xdd8 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s16 := ownStep_keep F400980P1.row400dda rfl _ (by decide +kernel) fun _ => trivial
  s19 := ownStep_keep F400980P1.row400ddd rfl _ (by decide +kernel) fun hold => hold.writes
  s22 := ownStep_keep F400980P1.row400de0 rfl _ (by decide +kernel)
    fun hold => ⟨hold.writes, hold.flags.2.2.2.1⟩
  j25 := jccAt_of (pc := 0x400de3) (target := 0x400dda) 5 0xf5 (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0xde3 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s27 := ownStep_keep F400980P1.row400de5 rfl _ (by decide +kernel) fun hold => hold.flags.1
  j31 := jccAt_of (pc := 0x400de9) (target := 0x400e1a) 2 0x2f (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0xde9 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s33 := ownStep_keep F400980P1.row400deb rfl _ (by decide +kernel) fun hold => hold.writes
  s67 := ownStep_keep F400980P1.row400e0d rfl _ (by decide +kernel) fun _ => trivial
  s71 := ownStep_keep F400980P1.row400e11 rfl _ (by decide +kernel) fun hold => hold.writes
  s75 := ownStep_keep F400980P1.row400e15 rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
  j78 := jccAt_of (pc := 0x400e18) (target := 0x400df2) 5 0xd8 (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0xe18 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  w16 := W400980P1.write400dda
  w40 := W400980P1.write400df2
  w43 := W400980P1.write400df5
  w47 := W400980P1.write400df9
  w51 := W400980P1.write400dfd
  w55 := W400980P1.write400e01
  w59 := W400980P1.write400e05
  w63 := W400980P1.write400e09
  w67 := W400980P1.write400e0d

theorem scrub_400dcaS (saved : PhaseR14SlotSrc) : ScrubS 0x400dca .rcx .rdx where
  toScrubRows := scrub_400dca_rows
  bound := fun inv sf sel ip => r14_le_of_bound_src saved inv sf sel
    (on_bound_main (lo := 0x400d9e) (hi := 0x400e6f) (by simp [r14Bound]) (by omega) (by omega))

/-- The scrub at `0x400edf`. -/
theorem scrub_400edf_rows : ScrubRows 0x400edf .rax .rcx where
  small := by decide
  closedA := by decide +kernel
  closedB := by decide +kernel
  closedC := by decide +kernel
  p3 := by decide +kernel
  p10 := by decide +kernel
  p14 := by decide +kernel
  p19 := by decide +kernel
  p22 := by decide +kernel
  p25 := by decide +kernel
  p31 := by decide +kernel
  p33 := by decide +kernel
  p71 := by decide +kernel
  p75 := by decide +kernel
  p78 := by decide +kernel
  r16 := by decide +kernel
  r27 := by decide +kernel
  r80 := by decide +kernel
  s0 := ownStep_keep F400980P1.row400edf rfl _ (by decide +kernel) fun hold => hold.writes
  s3 := ownStep_keep F400980P1.row400ee2 rfl _ (by decide +kernel) fun hold => hold.writes
  s10 := ownStep_keep F400980P1.row400ee9 rfl _ (by decide +kernel)
    fun hold => ⟨hold.writes, hold.flags.2.2.2.1⟩
  j14 := jccAt_of (pc := 0x400eed) (target := 0x400efa) 4 0x0b (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0xeed 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s16 := ownStep_keep F400980P1.row400eef rfl _ (by decide +kernel) fun _ => trivial
  s19 := ownStep_keep F400980P1.row400ef2 rfl _ (by decide +kernel) fun hold => hold.writes
  s22 := ownStep_keep F400980P1.row400ef5 rfl _ (by decide +kernel)
    fun hold => ⟨hold.writes, hold.flags.2.2.2.1⟩
  j25 := jccAt_of (pc := 0x400ef8) (target := 0x400eef) 5 0xf5 (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0xef8 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s27 := ownStep_keep F400980P1.row400efa rfl _ (by decide +kernel) fun hold => hold.flags.1
  j31 := jccAt_of (pc := 0x400efe) (target := 0x400f2f) 2 0x2f (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0xefe 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s33 := ownStep_keep F400980P1.row400f00 rfl _ (by decide +kernel) fun hold => hold.writes
  s67 := ownStep_keep F400980P2.row400f22 rfl _ (by decide +kernel) fun _ => trivial
  s71 := ownStep_keep F400980P2.row400f26 rfl _ (by decide +kernel) fun hold => hold.writes
  s75 := ownStep_keep F400980P2.row400f2a rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
  j78 := jccAt_of (pc := 0x400f2d) (target := 0x400f07) 5 0xd8 (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0xf2d 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  w16 := W400980P1.write400eef
  w40 := W400980P1.write400f07
  w43 := W400980P1.write400f0a
  w47 := W400980P1.write400f0e
  w51 := W400980P2.write400f12
  w55 := W400980P2.write400f16
  w59 := W400980P2.write400f1a
  w63 := W400980P2.write400f1e
  w67 := W400980P2.write400f22

theorem scrub_400edfS (saved : PhaseR14SlotSrc) : ScrubS 0x400edf .rax .rcx where
  toScrubRows := scrub_400edf_rows
  bound := fun inv sf sel ip => r14_le_of_bound_src saved inv sf sel
    (on_bound_main (lo := 0x400e7a) (hi := 0x4010ef) (by simp [r14Bound]) (by omega) (by omega))

/-- The scrub at `0x40100c`. -/
theorem scrub_40100c_rows : ScrubRows 0x40100c .rax .rcx where
  small := by decide
  closedA := by decide +kernel
  closedB := by decide +kernel
  closedC := by decide +kernel
  p3 := by decide +kernel
  p10 := by decide +kernel
  p14 := by decide +kernel
  p19 := by decide +kernel
  p22 := by decide +kernel
  p25 := by decide +kernel
  p31 := by decide +kernel
  p33 := by decide +kernel
  p71 := by decide +kernel
  p75 := by decide +kernel
  p78 := by decide +kernel
  r16 := by decide +kernel
  r27 := by decide +kernel
  r80 := by decide +kernel
  s0 := ownStep_keep F400980P2.row40100c rfl _ (by decide +kernel) fun hold => hold.writes
  s3 := ownStep_keep F400980P2.row40100f rfl _ (by decide +kernel) fun hold => hold.writes
  s10 := ownStep_keep F400980P2.row401016 rfl _ (by decide +kernel)
    fun hold => ⟨hold.writes, hold.flags.2.2.2.1⟩
  j14 := jccAt_of (pc := 0x40101a) (target := 0x401027) 4 0x0b (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x101a 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s16 := ownStep_keep F400980P2.row40101c rfl _ (by decide +kernel) fun _ => trivial
  s19 := ownStep_keep F400980P2.row40101f rfl _ (by decide +kernel) fun hold => hold.writes
  s22 := ownStep_keep F400980P2.row401022 rfl _ (by decide +kernel)
    fun hold => ⟨hold.writes, hold.flags.2.2.2.1⟩
  j25 := jccAt_of (pc := 0x401025) (target := 0x40101c) 5 0xf5 (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x1025 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s27 := ownStep_keep F400980P2.row401027 rfl _ (by decide +kernel) fun hold => hold.flags.1
  j31 := jccAt_of (pc := 0x40102b) (target := 0x40105c) 2 0x2f (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x102b 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s33 := ownStep_keep F400980P2.row40102d rfl _ (by decide +kernel) fun hold => hold.writes
  s67 := ownStep_keep F400980P2.row40104f rfl _ (by decide +kernel) fun _ => trivial
  s71 := ownStep_keep F400980P2.row401053 rfl _ (by decide +kernel) fun hold => hold.writes
  s75 := ownStep_keep F400980P2.row401057 rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
  j78 := jccAt_of (pc := 0x40105a) (target := 0x401034) 5 0xd8 (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x105a 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  w16 := W400980P2.write40101c
  w40 := W400980P2.write401034
  w43 := W400980P2.write401037
  w47 := W400980P2.write40103b
  w51 := W400980P2.write40103f
  w55 := W400980P2.write401043
  w59 := W400980P2.write401047
  w63 := W400980P2.write40104b
  w67 := W400980P2.write40104f

theorem scrub_40100cS (saved : PhaseR14SlotSrc) : ScrubS 0x40100c .rax .rcx where
  toScrubRows := scrub_40100c_rows
  bound := fun inv sf sel ip => r14_le_of_bound_src saved inv sf sel
    (on_bound_main (lo := 0x400e7a) (hi := 0x4010ef) (by simp [r14Bound]) (by omega) (by omega))

/-- The scrub at `0x4010ef`. -/
theorem scrub_4010ef_rows : ScrubRows 0x4010ef .rax .rcx where
  small := by decide
  closedA := by decide +kernel
  closedB := by decide +kernel
  closedC := by decide +kernel
  p3 := by decide +kernel
  p10 := by decide +kernel
  p14 := by decide +kernel
  p19 := by decide +kernel
  p22 := by decide +kernel
  p25 := by decide +kernel
  p31 := by decide +kernel
  p33 := by decide +kernel
  p71 := by decide +kernel
  p75 := by decide +kernel
  p78 := by decide +kernel
  r16 := by decide +kernel
  r27 := by decide +kernel
  r80 := by decide +kernel
  s0 := ownStep_keep F400980P2.row4010ef rfl _ (by decide +kernel) fun hold => hold.writes
  s3 := ownStep_keep F400980P2.row4010f2 rfl _ (by decide +kernel) fun hold => hold.writes
  s10 := ownStep_keep F400980P2.row4010f9 rfl _ (by decide +kernel)
    fun hold => ⟨hold.writes, hold.flags.2.2.2.1⟩
  j14 := jccAt_of (pc := 0x4010fd) (target := 0x40110a) 4 0x0b (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x10fd 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s16 := ownStep_keep F400980P2.row4010ff rfl _ (by decide +kernel) fun _ => trivial
  s19 := ownStep_keep F400980P2.row401102 rfl _ (by decide +kernel) fun hold => hold.writes
  s22 := ownStep_keep F400980P2.row401105 rfl _ (by decide +kernel)
    fun hold => ⟨hold.writes, hold.flags.2.2.2.1⟩
  j25 := jccAt_of (pc := 0x401108) (target := 0x4010ff) 5 0xf5 (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x1108 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s27 := ownStep_keep F400980P2.row40110a rfl _ (by decide +kernel) fun hold => hold.flags.1
  j31 := jccAt_of (pc := 0x40110e) (target := 0x40113f) 2 0x2f (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x110e 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  s33 := ownStep_keep F400980P2.row401110 rfl _ (by decide +kernel) fun hold => hold.writes
  s67 := ownStep_keep F400980P2.row401132 rfl _ (by decide +kernel) fun _ => trivial
  s71 := ownStep_keep F400980P2.row401136 rfl _ (by decide +kernel) fun hold => hold.writes
  s75 := ownStep_keep F400980P2.row40113a rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
  j78 := jccAt_of (pc := 0x40113d) (target := 0x401117) 5 0xd8 (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x113d 2 <;> decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  w16 := W400980P2.write4010ff
  w40 := W400980P2.write401117
  w43 := W400980P2.write40111a
  w47 := W400980P2.write40111e
  w51 := W400980P2.write401122
  w55 := W400980P2.write401126
  w59 := W400980P2.write40112a
  w63 := W400980P2.write40112e
  w67 := W400980P2.write401132

theorem scrub_4010efS (saved : PhaseR14SlotSrc) : ScrubS 0x4010ef .rax .rcx where
  toScrubRows := scrub_4010ef_rows
  bound := fun inv sf sel ip => r14_le_of_bound_src saved inv sf sel
    (on_bound_main (lo := 0x400e7a) (hi := 0x4010ef) (by simp [r14Bound]) (by omega) (by omega))

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
