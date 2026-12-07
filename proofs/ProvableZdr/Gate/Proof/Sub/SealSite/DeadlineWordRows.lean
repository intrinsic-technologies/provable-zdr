import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSite
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainHeader
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSaved

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser Sub.Kept Plain

def beforeR12Push : Row where
  anchors := [.at 0x40379f]
  live := [.at 0x4037a5] ++ ForkOn.live ++ Hdr.live ++ [.at 0x403a61,.at 0x403a64,.at 0x405d69,
    ⟨0x400400,0x400407,[0x403a64]⟩,⟨0x400400,0x400407,[0x405d69]⟩]
  regs := [.r12]

def beforeHighSave : Row where
  anchors := [.at 0x40379f]
  live := [.at 0x4037a5,sys39 0x4037a5,⟨0x4037aa,0x40382f,[]⟩,sys3 0x4037d9,
    sys3 0x4037fd,sys3 0x403821,.at 0x403a61,.at 0x403a64,.at 0x400400 [0x403a64]]
  regs := [.rbp,.r12]

def afterR12Pop : Row where
  anchors := [.at 0x400500 [0x403a64],.at 0x400500 [0x405d69]]
  live := [⟨0x400502,0x400509,[0x403a64]⟩,⟨0x400502,0x400509,[0x405d69]⟩,
    ⟨0x405d6e,0x405d86,[]⟩,.at 0x403a69]
  regs := [.r12]

def afterHighReload : Row where
  anchors := [.at 0x400508 [0x403a64],.at 0x405d78]
  live := [.at 0x400509 [0x403a64],⟨0x405d80,0x405d86,[]⟩,.at 0x403a69]
  regs := [.rbp]

def cleanupSpans (lo hi caller : Nat) : List Span :=
  [⟨lo,hi,[caller]⟩,⟨0x400280,0x400297,[0x40041a,caller]⟩,
    ⟨0x400260,0x400272,[0x400446,caller]⟩,⟨0x400220,0x400234,[0x4004c7,caller]⟩]

def stackedR12 : Row where
  anchors := [.at 0x400407 [0x403a64],.at 0x400407 [0x405d69]]
  live := cleanupSpans 0x400409 0x400500 0x403a64 ++ cleanupSpans 0x400409 0x400500 0x405d69
  bytes := [(0x4479a0,0x4479a8)]
  byHand := [0x400487]

def stackedHigh : Row where
  anchors := [.at 0x400400 [0x403a64]]
  live := cleanupSpans 0x400401 0x400508 0x403a64
  bytes := [(0x4479c0,0x4479c8)]
  byHand := [0x400487]

def spilledHigh : Row where
  anchors := [.at 0x40382f]
  live := [⟨0x403837,0x40398b,[]⟩,⟨0x405734,0x4057ce,[]⟩,
    ⟨0x405cea,0x405d3c,[]⟩,⟨0x405d48,0x405d78,[]⟩,syse6 0x403849,sys3e 0x403860,
    sys3d 0x403895,sys0 0x4038d7,memsetAt 0x40390a,sys0 0x403954,sys0 0x405781] ++
    cleanupSpans 0x400400 0x400509 0x405d69
  bytes := [(0x447ba0,0x447ba8)]
  byHand := [0x400487,0x403874,0x406704,0x406709,0x40670f]

set_option maxRecDepth 100000
theorem beforeR12Push_closed : beforeR12Push.closed = true := by decide +kernel
theorem beforeHighSave_closed : beforeHighSave.closed = true := by decide +kernel
theorem afterR12Pop_closed : afterR12Pop.closed = true := by decide +kernel
theorem afterHighReload_closed : afterHighReload.closed = true := by decide +kernel
theorem stackedR12_closed : stackedR12.closed = true := by decide +kernel
theorem stackedHigh_closed : stackedHigh.closed = true := by decide +kernel
theorem spilledHigh_closed : spilledHigh.closed = true := by decide +kernel

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
