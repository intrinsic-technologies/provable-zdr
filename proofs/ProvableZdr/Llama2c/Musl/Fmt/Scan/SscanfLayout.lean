import ProvableZdr.Llama2c.Musl.Fmt.Interface
import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfPro
import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfTable

/-! Geometry of the three nested call frames. With B at the bottom of the
1,112-byte room, vfscanf enters at B+632, the FILE starts at B+640, vsscanf
enters at B+888, and the variadic argument is saved at B+944. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

abbrev scanSrc (c : ScanCall) := word c.args 7
abbrev scanDst (c : ScanCall) := word c.args 2
abbrev outerFoot (c : ScanCall) (B : BitVec 64) : List Range := [(scanDst c,1), (B,1112)]

structure ScanLayout (c : ScanCall) (B : BitVec 64) : Prop where
  stack : Region c.mem B 1120
  src : Piece c.mem (scanSrc c) c.piece.bytes
  fmt : CString c.mem fmtAddr Stdio.Formats.scanFormat
  dst : Writable code c.mem (scanDst c) 1
  dst0 : 0 < (scanDst c).toNat
  sf : Apart c.mem (scanSrc c) (c.piece.bytes.length+1) B 1120
  sd : Apart c.mem (scanSrc c) (c.piece.bytes.length+1) (scanDst c) 1
  ff : Apart c.mem fmtAddr 11 B 1120
  fd : Apart c.mem fmtAddr 11 (scanDst c) 1
  df : Apart c.mem (scanDst c) 1 B 1120
  table : TableAt c.mem
  tf : Apart c.mem 4278436#64 477 B 1120

/-- Locations within the va_list and its register save area, before the first assignment. -/
structure ScanSite (c : ScanCall) (B : BitVec 64) (m : KernelData) : Prop where
  kept : KeptBytes c.mem m [(B,1112)]
  gp : memLoad m (B+904#64) 32 = 16#32
  rsa : memLoad m (B+920#64) 64 = B+928#64
  dst : memLoad m (B+944#64) 64 = scanDst c

/-- Read a stack slot above a callee's contiguous footprint. -/
theorem highSlot {m m' : KernelData} {B : BitVec 64} {N n : Nat} (f : Region m B N)
    (k : KeptBytes m m' [(B,n)]) (a : Nat) (w : Nat) (fit : a+w/8 ≤ N) (high : n ≤ a) (nw : 0 < w/8)
    (nn : 0 < n) : memLoad m' (B+BitVec.ofNat 64 a) w = memLoad m (B+BitVec.ofNat 64 a) w := by
  refine k.load (f.readAt a _ fit nw).1 (fun x hx => ?_)
  rw [List.mem_singleton] at hx; subst x
  simpa using f.apartAt a (w/8) 0 n fit (by omega) nw nn (Or.inr (by omega))

theorem ScanSite.transfer {c : ScanCall} {B : BitVec 64} {m m' : KernelData}
    (l : ScanLayout c B) (h : ScanSite c B m) (k : KeptBytes m m' [(B,888)]) : ScanSite c B m' := by
  have f := l.stack.ofSpace h.kept.space
  refine ⟨?_, (highSlot f k 904 32 (by decide) (by decide) (by decide) (by decide)).trans h.gp,
    (highSlot f k 920 64 (by decide) (by decide) (by decide) (by decide)).trans h.rsa,
    (highSlot f k 944 64 (by decide) (by decide) (by decide) (by decide)).trans h.dst⟩
  exact h.kept.extend k List.mem_cons_self (Nat.le_refl _) (by omega) (by have := l.stack.low; omega)

theorem ScanSite.dstByte {c : ScanCall} {B : BitVec 64} {m : KernelData} (l : ScanLayout c B)
    (h : ScanSite c B m) : memLoad m (scanDst c) 8 = memLoad c.mem (scanDst c) 8 := by
  refine h.kept.load l.dst.1 (fun x hx => ?_)
  rw [List.mem_singleton] at hx; subst x
  simpa using l.stack.apartOut l.df 0 1112 (by decide) (by decide)

abbrev asVf (c : ScanCall) (B : BitVec 64) (v : Regs) (m : KernelData) : VfCall :=
  ⟨⟨v,m⟩, scanSrc c, c.piece.bytes, B+928#64, scanDst c⟩

theorem ScanSite.vfPre {c : ScanCall} {B : BitVec 64} {m : KernelData}
    (l : ScanLayout c B) (h : ScanSite c B m) (v : Regs)
    (sp : word v 4 = B+632#64) (file : word v 7 = B+640#64) (fmt : word v 6 = fmtAddr)
    (ap : word v 2 = B+904#64) (ret : (asVf c B v m).Returnable) (df : v[22].get 1 = 0) :
    VfPre (asVf c B v m) B (B+640#64) := by
  have hs := h.kept.space
  have f := l.stack.ofSpace hs
  have outside {x : BitVec 64} {n : Nat} (a : Apart c.mem x n B 1120) (off len : Nat)
      (fit : off+len ≤ 1120) (pos : 0 < len) :
      Apart m x n (B+BitVec.ofNat 64 off) len := Apart.of_space' hs (l.stack.apartOut a off len fit pos)
  have unchanged {x : BitVec 64} {n : Nat} (a : Apart c.mem x n B 1120) :
      ∀ w ∈ [(B,1112)] , Apart c.mem x n w.1 w.2 := by
    intro w hw; rw [List.mem_singleton] at hw; subst w
    simpa using l.stack.apartOut a 0 1112 (by decide) (by decide)
  have fmtPiece : Piece c.mem fmtAddr Stdio.Formats.scanFormat := ⟨by decide, l.fmt⟩
  have fmtFoot : Apart c.mem fmtAddr (Stdio.Formats.scanFormat.length+1) B 1120 := by rw [scanFormat_length]; exact l.ff
  have tabLoad (x : BitVec 64) (w : Nat) (lo : 4278436 ≤ x.toNat) (hi : x.toNat+w/8 ≤ 4278913) :
      memLoad m x w = memLoad c.mem x w := by
    have tbl : (4278436#64 : BitVec 64).toNat+477 ≤ Memory.userLimit := by decide
    have tx : Apart c.mem x (w/8) B 1120 := Apart.within l.tf tbl l.stack.low lo hi (Nat.le_refl _) (Nat.le_refl _)
    exact h.kept.load (Nat.le_trans hi (by decide)) (unchanged tx)
  have tab : TableAt m := by
    refine ⟨h.kept.readable l.table.read, ?_, h.kept.readable l.table.jumpXRead,
      (tabLoad _ _ (by decide) (by decide)).trans l.table.jumpX, h.kept.readable l.table.jumpHHRead,
      (tabLoad _ _ (by decide) (by decide)).trans l.table.jumpHH⟩
    intro i hi
    have addr := toNat_add_ofNat l.table.read.1 hi
    rw [tabLoad _ _ (by rw [addr]; simp only [BitVec.reduceToNat]; omega) (by rw [addr]; simp only [BitVec.reduceToNat]; omega)]
    exact l.table.bytes i hi
  refine ⟨sp,file,ret,df,?sep,l.src.kept h.kept (unchanged l.sf),?pf,?pF,?pa,Apart.of_space' hs l.sd,
    (fmtPiece.kept h.kept (unchanged fmtFoot)).str,fmt,?ff,?fF,?fa,Apart.of_space' hs l.fd,
    tab,?tf,?tF,?ta,?ar,?af,?aF,?ad,?gp,?rsa,?sr,?slot,?sf,?sF,?sa,?sd,
    h.kept.writable l.dst,l.dst0,?df,?dF⟩
  all_goals simp only [VfCall.ap, ap, add_add_lit, BitVec.reduceAdd]
  case sep =>
    exact ⟨f.sub 640 232 (by decide) (by decide), by simpa using f.sub 0 640 (by decide) (by decide),
      by simpa using f.apartAt 640 232 0 640 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))⟩
  case pf => simpa using outside l.sf 0 640 (by decide) (by decide)
  case pF => exact outside l.sf 640 232 (by decide) (by decide)
  case pa => exact outside l.sf 904 24 (by decide) (by decide)
  case ff => simpa using outside l.ff 0 640 (by decide) (by decide)
  case fF => exact outside l.ff 640 232 (by decide) (by decide)
  case fa => exact outside l.ff 904 24 (by decide) (by decide)
  case tf => simpa using outside l.tf 0 640 (by decide) (by decide)
  case tF => exact outside l.tf 640 232 (by decide) (by decide)
  case ta => exact outside l.tf 904 24 (by decide) (by decide)
  case ar => exact f.sub 904 24 (by decide) (by decide)
  case af => simpa using f.apartAt 904 24 0 640 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
  case aF => exact f.apartAt 904 24 640 232 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
  case ad => exact (outside l.df 904 24 (by decide) (by decide)).symm
  case gp => exact h.gp
  case rsa => exact h.rsa
  case sr => exact f.readAt 944 8 (by decide) (by decide)
  case slot => exact h.dst
  case sf => simpa using f.apartAt 944 8 0 640 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
  case sF => exact f.apartAt 944 8 640 232 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
  case sa => exact f.apartAt 944 8 904 24 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
  case sd => exact (outside l.df 944 8 (by decide) (by decide)).symm
  case df => simpa using outside l.df 0 640 (by decide) (by decide)
  case dF => exact outside l.df 640 232 (by decide) (by decide)

end ProvableZdr.Llama2c.Musl.Fmt.Scan
