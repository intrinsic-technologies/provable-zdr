import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanEffects
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanCall

/-! # The six-word descriptor scan table

The count is the number of cleared words. Each row retains only the register
values needed by its successors. Conditional edges carry the zero flag when
it determines iterator progress. Both outcomes of the descriptor sign test
are possible before a close.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census Sub.Kept

private def bind (fields : List Field) (rows : List (Nat × List W)) : List Pattern :=
  rows.map fun (count,values) => ⟨count,fields.zip values⟩

def patterns : Nat → List Pattern
  | 0x40045f =>
      bind [.reg .rbp] [(0,[0x451080])]
  | 0x400463 =>
      bind [.reg .r14, .reg .rbp] [(0,[0x451088, 0x451080])]
  | 0x400469 =>
      bind [.reg .r14, .reg .r15, .reg .rbp] [(0,[0x451088, 16, 0x451080])]
  | 0x40046f =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rbp] [(0,[8, 0x451088, 16, 0x451080])]
  | 0x400472 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rbp] [(0,[8, 1, 0x451088, 16, 0x451080])]
  | 0x400475 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rbp, .reg .rbx] [(0,[8, 1, 0x451088, 16, 0x451080, 0x451080])]
  | 0x400478 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(0,[8, 1, 0x451088, 16, 0x451080, 0x451080])]
  | 0x40047c =>
      bind [.zero, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(0,[0, 8, 0x451088, 16, 0x451080, 0x451080])]
  | 0x400480 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(0,[8, 1, 0x451088, 16, 0x451080, 0x451080]), (1,[8, 1, 0x451088, 16, 0x451084, 0x451080])]
  | 0x400484 | 0x400487 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp, .reg .rbx] [(0,[8, 1, 0x451088, 16, 0x451080, 0x451080, 0x451084]), (1,[8, 1, 0x451088, 16, 0x451084, 0x451080, 0x451088]), (2,[12, 1, 0x451088, 16, 0x451088, 0x451080, 0]), (3,[16, 1, 0x451088, 16, 0x45108c, 0x451080, 0]), (4,[16, 0, 0x451088, 20, 0x451090, 0x451080, 0]), (5,[16, 0, 0x451088, 24, 0x451094, 0x451080, 0])]
  | 0x40048d | 0x400490 | 0x400492 | 0x4004c4 | 0x4004c7 | 0x4004cc | 0x4004cf | 0x4004d2 | 0x4004d5 | 0x4004d7 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rbp, .reg .rbx] [(1,[8, 1, 0x451088, 16, 0x451080, 0x451084]), (2,[8, 1, 0x451088, 16, 0x451080, 0x451088]), (3,[12, 1, 0x451088, 16, 0x451080, 0]), (4,[16, 1, 0x451088, 16, 0x451080, 0]), (5,[16, 0, 0x451088, 20, 0x451080, 0]), (6,[16, 0, 0x451088, 24, 0x451080, 0])]
  | 0x400495 | 0x4004da =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(1,[8, 1, 0x451088, 16, 0x451084, 0x451080]), (2,[8, 1, 0x451088, 16, 0x451088, 0x451080]), (3,[12, 1, 0x451088, 16, 0, 0x451080]), (4,[16, 1, 0x451088, 16, 0, 0x451080]), (5,[16, 0, 0x451088, 20, 0, 0x451080]), (6,[16, 0, 0x451088, 24, 0, 0x451080])]
  | 0x400499 | 0x4004de =>
      bind [.zero, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(1,[0, 8, 0x451088, 16, 0x451084, 0x451080]), (2,[0, 8, 0x451088, 16, 0x451088, 0x451080]), (3,[0, 12, 0x451088, 16, 0, 0x451080]), (4,[0, 16, 0x451088, 16, 0, 0x451080]), (5,[1, 16, 0x451088, 20, 0, 0x451080]), (6,[1, 16, 0x451088, 24, 0, 0x451080])]
  | 0x40049b =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(0,[8, 0x451088, 16, 0x451080, 0x451080]), (1,[8, 0x451088, 16, 0x451084, 0x451080]), (2,[8, 0x451088, 16, 0x451088, 0x451080]), (3,[12, 0x451088, 16, 0, 0x451080]), (4,[16, 0x451088, 16, 0, 0x451080])]
  | 0x40049e =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(0,[8, 1, 0x451088, 16, 0x451080, 0x451080]), (1,[8, 1, 0x451088, 16, 0x451084, 0x451080]), (2,[8, 1, 0x451088, 16, 0x451088, 0x451080]), (3,[12, 1, 0x451088, 16, 0, 0x451080]), (4,[16, 1, 0x451088, 16, 0, 0x451080])]
  | 0x4004a1 =>
      bind [.zero, .reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(0,[0, 8, 1, 0x451088, 16, 0x451080, 0x451080]), (1,[0, 8, 1, 0x451088, 16, 0x451084, 0x451080]), (2,[0, 8, 1, 0x451088, 16, 0x451088, 0x451080]), (3,[1, 12, 1, 0x451088, 16, 0, 0x451080]), (4,[1, 16, 1, 0x451088, 16, 0, 0x451080])]
  | 0x4004a3 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(0,[8, 1, 0x451088, 16, 0x451080, 0x451080]), (1,[8, 1, 0x451088, 16, 0x451084, 0x451080]), (2,[8, 1, 0x451088, 16, 0x451088, 0x451080])]
  | 0x4004a6 =>
      bind [.zero, .reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(0,[0, 8, 1, 0x451088, 16, 0x451080, 0x451080]), (1,[0, 8, 1, 0x451088, 16, 0x451084, 0x451080]), (2,[1, 8, 1, 0x451088, 16, 0x451088, 0x451080])]
  | 0x4004a8 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rbp] [(2,[8, 1, 0x451088, 16, 0x451080]), (3,[12, 1, 0x451088, 16, 0x451080]), (4,[16, 1, 0x451088, 16, 0x451080])]
  | 0x4004ac =>
      bind [.zero, .reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rbp] [(2,[0, 8, 1, 0x451088, 16, 0x451080]), (3,[0, 12, 1, 0x451088, 16, 0x451080]), (4,[1, 16, 1, 0x451088, 16, 0x451080])]
  | 0x4004ae =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rbp] [(4,[16, 0x451088, 16, 0x451080])]
  | 0x4004b0 =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rbp, .reg .rbx] [(4,[16, 0x451088, 16, 0x451080, 0])]
  | 0x4004b4 =>
      bind [.zero, .reg .r12, .reg .r14, .reg .r15, .reg .rbp, .reg .rbx] [(4,[0, 16, 0x451088, 16, 0x451080, 0])]
  | 0x4004b8 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rbp] [(2,[8, 1, 0x451088, 16, 0x451080]), (3,[12, 1, 0x451088, 16, 0x451080])]
  | 0x4004bc =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(2,[8, 1, 0x451088, 16, 0x451088, 0x451080]), (3,[12, 1, 0x451088, 16, 0x45108c, 0x451080])]
  | 0x4004c0 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(2,[12, 1, 0x451088, 16, 0x451088, 0x451080]), (3,[16, 1, 0x451088, 16, 0x45108c, 0x451080])]
  | 0x4004c2 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp, .reg .rbx] [(2,[12, 1, 0x451088, 16, 0x451088, 0x451080, 0]), (3,[16, 1, 0x451088, 16, 0x45108c, 0x451080, 0])]
  | 0x4004e0 =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbp] [(5,[16, 0x451088, 20, 0, 0x451080]), (6,[16, 0x451088, 24, 0, 0x451080])]
  | 0x4004e3 =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rbp, .reg .rbx] [(5,[16, 0x451088, 20, 0x451080, 0]), (6,[16, 0x451088, 24, 0x451080, 0])]
  | 0x4004e7 =>
      bind [.zero, .reg .r12, .reg .r14, .reg .r15, .reg .rbp, .reg .rbx] [(5,[0, 16, 0x451088, 20, 0x451080, 0]), (6,[1, 16, 0x451088, 24, 0x451080, 0])]
  | 0x4004e9 =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rbp, .reg .rbx] [(4,[16, 0x451088, 16, 0x451080, 0]), (5,[16, 0x451088, 20, 0x451080, 0])]
  | 0x4004ed =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbp, .reg .rbx] [(4,[16, 0x451088, 16, 0x451090, 0x451080, 0]), (5,[16, 0x451088, 20, 0x451094, 0x451080, 0])]
  | 0x4004f1 =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbp, .reg .rbx] [(4,[16, 0x451088, 20, 0x451090, 0x451080, 0]), (5,[16, 0x451088, 24, 0x451094, 0x451080, 0])]
  | 0x4004f4 =>
      bind [.reg .r12, .byte .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbp, .reg .rbx] [(4,[16, 0, 0x451088, 20, 0x451090, 0x451080, 0]), (5,[16, 0, 0x451088, 24, 0x451094, 0x451080, 0])]
  | 0x400648 =>
      bind [] [(0,[])]
  | 0x40064d =>
      bind [.reg .rbx] [(0,[16])]
  | 0x400653 =>
      bind [.reg .r14, .reg .rbx] [(0,[8, 16])]
  | 0x400656 =>
      bind [.byte .rbp, .reg .r14, .reg .rbx] [(0,[1, 8, 16])]
  | 0x40065d =>
      bind [.byte .rbp, .reg .r14, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451080, 16])]
  | 0x400660 =>
      bind [.byte .rbp, .reg .r14, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451080, 16]), (1,[1, 8, 0x451084, 16]), (2,[1, 8, 0x451088, 16]), (3,[1, 12, 0, 16]), (4,[1, 16, 0, 16]), (5,[0, 16, 0, 20]), (6,[0, 16, 0, 24])]
  | 0x400664 =>
      bind [.zero, .reg .r14, .reg .rax, .reg .rbx] [(0,[0, 8, 0x451080, 16]), (1,[0, 8, 0x451084, 16]), (2,[0, 8, 0x451088, 16]), (3,[0, 12, 0, 16]), (4,[0, 16, 0, 16]), (5,[1, 16, 0, 20]), (6,[1, 16, 0, 24])]
  | 0x400666 =>
      bind [.reg .r14, .reg .rax, .reg .rbx] [(0,[8, 0x451080, 16]), (1,[8, 0x451084, 16]), (2,[8, 0x451088, 16]), (3,[12, 0, 16]), (4,[16, 0, 16])]
  | 0x400669 =>
      bind [.byte .rbp, .reg .r14, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451080, 16]), (1,[1, 8, 0x451084, 16]), (2,[1, 8, 0x451088, 16]), (3,[1, 12, 0, 16]), (4,[1, 16, 0, 16])]
  | 0x40066c =>
      bind [.zero, .byte .rbp, .reg .r14, .reg .rax, .reg .rbx] [(0,[0, 1, 8, 0x451080, 16]), (1,[0, 1, 8, 0x451084, 16]), (2,[0, 1, 8, 0x451088, 16]), (3,[1, 1, 12, 0, 16]), (4,[1, 1, 16, 0, 16])]
  | 0x40066e =>
      bind [.byte .rbp, .reg .r14, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451080, 16]), (1,[1, 8, 0x451084, 16]), (2,[1, 8, 0x451088, 16])]
  | 0x400674 =>
      bind [.zero, .byte .rbp, .reg .r14, .reg .rax, .reg .rbx] [(0,[0, 1, 8, 0x451080, 16]), (1,[0, 1, 8, 0x451084, 16]), (2,[1, 1, 8, 0x451088, 16])]
  | 0x400676 =>
      bind [.byte .rbp, .reg .r14, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451080, 16]), (1,[1, 8, 0x451084, 16])]
  | 0x40067a =>
      bind [.byte .rbp, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451084, 0x451080, 16]), (1,[1, 8, 0x451088, 0x451084, 16])]
  | 0x400680 =>
      bind [.reg .r14, .reg .rax, .reg .rbx] [(5,[16, 0, 20]), (6,[16, 0, 24])]
  | 0x400683 =>
      bind [.reg .r14, .reg .r15, .reg .rbx] [(5,[16, 0, 20]), (6,[16, 0, 24])]
  | 0x400687 =>
      bind [.zero, .reg .r14, .reg .r15, .reg .rbx] [(5,[0, 16, 0, 20]), (6,[1, 16, 0, 24])]
  | 0x400689 =>
      bind [.reg .r14, .reg .r15, .reg .rbx] [(4,[16, 0, 16]), (5,[16, 0, 20])]
  | 0x400690 =>
      bind [.reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(4,[16, 0, 0x451090, 16]), (5,[16, 0, 0x451094, 20])]
  | 0x400694 =>
      bind [.reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(4,[16, 0, 0x451090, 20]), (5,[16, 0, 0x451094, 24])]
  | 0x400696 | 0x400699 =>
      bind [.byte .rbp, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451084, 0x451080, 16]), (1,[1, 8, 0x451088, 0x451084, 16]), (2,[1, 12, 0, 0x451088, 16]), (3,[1, 16, 0, 0x45108c, 16]), (4,[0, 16, 0, 0x451090, 20]), (5,[0, 16, 0, 0x451094, 24])]
  | 0x40069f | 0x4006a7 | 0x4006ac =>
      bind [.byte .rbp, .reg .r14, .reg .r15, .reg .rbx] [(1,[1, 8, 0x451084, 16]), (2,[1, 8, 0x451088, 16]), (3,[1, 12, 0, 16]), (4,[1, 16, 0, 16]), (5,[0, 16, 0, 20]), (6,[0, 16, 0, 24])]
  | 0x4006a2 | 0x4006a5 =>
      bind [.byte .rbp, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(1,[1, 8, 0x451084, 0x451084, 16]), (2,[1, 8, 0x451088, 0x451088, 16]), (3,[1, 12, 0, 0, 16]), (4,[1, 16, 0, 0, 16]), (5,[0, 16, 0, 0, 20]), (6,[0, 16, 0, 0, 24])]
  | 0x4006af =>
      bind [.byte .rbp, .reg .r14, .reg .rax, .reg .rbx] [(1,[1, 8, 0x451084, 16]), (2,[1, 8, 0x451088, 16]), (3,[1, 12, 0, 16]), (4,[1, 16, 0, 16]), (5,[0, 16, 0, 20]), (6,[0, 16, 0, 24])]
  | 0x4006c0 =>
      bind [.byte .rbp, .reg .r14, .reg .rbx] [(2,[1, 8, 16]), (3,[1, 12, 16]), (4,[1, 16, 16])]
  | 0x4006c4 =>
      bind [.zero, .byte .rbp, .reg .r14, .reg .rbx] [(2,[0, 1, 8, 16]), (3,[0, 1, 12, 16]), (4,[1, 1, 16, 16])]
  | 0x4006c6 =>
      bind [.reg .r14, .reg .rbx] [(4,[16, 16])]
  | 0x4006c9 =>
      bind [.reg .r14, .reg .r15, .reg .rbx] [(4,[16, 0, 16])]
  | 0x4006cd =>
      bind [.zero, .reg .r14, .reg .r15, .reg .rbx] [(4,[0, 16, 0, 16])]
  | 0x4006d1 =>
      bind [.byte .rbp, .reg .r14, .reg .rbx] [(2,[1, 8, 16]), (3,[1, 12, 16])]
  | 0x4006d8 =>
      bind [.byte .rbp, .reg .r14, .reg .rax, .reg .rbx] [(2,[1, 8, 0x451088, 16]), (3,[1, 12, 0x45108c, 16])]
  | 0x4006dc =>
      bind [.byte .rbp, .reg .r14, .reg .rax, .reg .rbx] [(2,[1, 12, 0x451088, 16]), (3,[1, 16, 0x45108c, 16])]
  | 0x4006df =>
      bind [.byte .rbp, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(2,[1, 12, 0, 0x451088, 16]), (3,[1, 16, 0, 0x45108c, 16])]
  | 0x4039ce =>
      bind [.reg .r14, .reg .rbx] [(0,[0x451080, 0x451088])]
  | 0x4039d4 =>
      bind [.reg .r14, .reg .r15, .reg .rbx] [(0,[0x451080, 16, 0x451088])]
  | 0x4039da =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rbx] [(0,[8, 0x451080, 16, 0x451088])]
  | 0x4039dd =>
      bind [.byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rbx] [(0,[1, 8, 0x451080, 16, 0x451088])]
  | 0x4039e0 =>
      bind [.byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451080, 16, 0x451080, 0x451088]), (1,[1, 8, 0x451080, 16, 0x451084, 0x451088]), (2,[1, 8, 0x451080, 16, 0x451088, 0x451088]), (3,[1, 12, 0x451080, 16, 0, 0x451088]), (4,[1, 16, 0x451080, 16, 0, 0x451088]), (5,[0, 16, 0x451080, 20, 0, 0x451088]), (6,[0, 16, 0x451080, 24, 0, 0x451088])]
  | 0x4039e4 =>
      bind [.zero, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[0, 8, 0x451080, 16, 0x451080, 0x451088]), (1,[0, 8, 0x451080, 16, 0x451084, 0x451088]), (2,[0, 8, 0x451080, 16, 0x451088, 0x451088]), (3,[0, 12, 0x451080, 16, 0, 0x451088]), (4,[0, 16, 0x451080, 16, 0, 0x451088]), (5,[1, 16, 0x451080, 20, 0, 0x451088]), (6,[1, 16, 0x451080, 24, 0, 0x451088])]
  | 0x4039e6 =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[8, 0x451080, 16, 0x451080, 0x451088]), (1,[8, 0x451080, 16, 0x451084, 0x451088]), (2,[8, 0x451080, 16, 0x451088, 0x451088]), (3,[12, 0x451080, 16, 0, 0x451088]), (4,[16, 0x451080, 16, 0, 0x451088])]
  | 0x4039e9 =>
      bind [.byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451080, 16, 0x451080, 0x451088]), (1,[1, 8, 0x451080, 16, 0x451084, 0x451088]), (2,[1, 8, 0x451080, 16, 0x451088, 0x451088]), (3,[1, 12, 0x451080, 16, 0, 0x451088]), (4,[1, 16, 0x451080, 16, 0, 0x451088])]
  | 0x4039ec =>
      bind [.zero, .byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[0, 1, 8, 0x451080, 16, 0x451080, 0x451088]), (1,[0, 1, 8, 0x451080, 16, 0x451084, 0x451088]), (2,[0, 1, 8, 0x451080, 16, 0x451088, 0x451088]), (3,[1, 1, 12, 0x451080, 16, 0, 0x451088]), (4,[1, 1, 16, 0x451080, 16, 0, 0x451088])]
  | 0x4039ee =>
      bind [.byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451080, 16, 0x451080, 0x451088]), (1,[1, 8, 0x451080, 16, 0x451084, 0x451088]), (2,[1, 8, 0x451080, 16, 0x451088, 0x451088])]
  | 0x4039f1 =>
      bind [.zero, .byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[0, 1, 8, 0x451080, 16, 0x451080, 0x451088]), (1,[0, 1, 8, 0x451080, 16, 0x451084, 0x451088]), (2,[1, 1, 8, 0x451080, 16, 0x451088, 0x451088])]
  | 0x4039f3 =>
      bind [.byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451080, 16, 0x451080, 0x451088]), (1,[1, 8, 0x451080, 16, 0x451084, 0x451088])]
  | 0x4039f7 =>
      bind [.byte .rbp, .reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451084, 0x451080, 16, 0x451080, 0x451088]), (1,[1, 8, 0x451088, 0x451080, 16, 0x451084, 0x451088])]
  | 0x403a00 =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(5,[16, 0x451080, 20, 0, 0x451088]), (6,[16, 0x451080, 24, 0, 0x451088])]
  | 0x403a03 =>
      bind [.reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rbx] [(5,[16, 0, 0x451080, 20, 0x451088]), (6,[16, 0, 0x451080, 24, 0x451088])]
  | 0x403a07 =>
      bind [.zero, .reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rbx] [(5,[0, 16, 0, 0x451080, 20, 0x451088]), (6,[1, 16, 0, 0x451080, 24, 0x451088])]
  | 0x403a0d =>
      bind [.reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rbx] [(4,[16, 0, 0x451080, 16, 0x451088]), (5,[16, 0, 0x451080, 20, 0x451088])]
  | 0x403a11 =>
      bind [.reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(4,[16, 0, 0x451080, 16, 0x451090, 0x451088]), (5,[16, 0, 0x451080, 20, 0x451094, 0x451088])]
  | 0x403a15 =>
      bind [.reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(4,[16, 0, 0x451080, 20, 0x451090, 0x451088]), (5,[16, 0, 0x451080, 24, 0x451094, 0x451088])]
  | 0x403a17 | 0x403a1a =>
      bind [.byte .rbp, .reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(0,[1, 8, 0x451084, 0x451080, 16, 0x451080, 0x451088]), (1,[1, 8, 0x451088, 0x451080, 16, 0x451084, 0x451088]), (2,[1, 12, 0, 0x451080, 16, 0x451088, 0x451088]), (3,[1, 16, 0, 0x451080, 16, 0x45108c, 0x451088]), (4,[0, 16, 0, 0x451080, 20, 0x451090, 0x451088]), (5,[0, 16, 0, 0x451080, 24, 0x451094, 0x451088])]
  | 0x403a20 | 0x403a28 | 0x403a2d =>
      bind [.byte .rbp, .reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rbx] [(1,[1, 8, 0x451084, 0x451080, 16, 0x451088]), (2,[1, 8, 0x451088, 0x451080, 16, 0x451088]), (3,[1, 12, 0, 0x451080, 16, 0x451088]), (4,[1, 16, 0, 0x451080, 16, 0x451088]), (5,[0, 16, 0, 0x451080, 20, 0x451088]), (6,[0, 16, 0, 0x451080, 24, 0x451088])]
  | 0x403a23 | 0x403a26 =>
      bind [.byte .rbp, .reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(1,[1, 8, 0x451084, 0x451080, 16, 0x451084, 0x451088]), (2,[1, 8, 0x451088, 0x451080, 16, 0x451088, 0x451088]), (3,[1, 12, 0, 0x451080, 16, 0, 0x451088]), (4,[1, 16, 0, 0x451080, 16, 0, 0x451088]), (5,[0, 16, 0, 0x451080, 20, 0, 0x451088]), (6,[0, 16, 0, 0x451080, 24, 0, 0x451088])]
  | 0x403a30 =>
      bind [.byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(1,[1, 8, 0x451080, 16, 0x451084, 0x451088]), (2,[1, 8, 0x451080, 16, 0x451088, 0x451088]), (3,[1, 12, 0x451080, 16, 0, 0x451088]), (4,[1, 16, 0x451080, 16, 0, 0x451088]), (5,[0, 16, 0x451080, 20, 0, 0x451088]), (6,[0, 16, 0x451080, 24, 0, 0x451088])]
  | 0x403a40 =>
      bind [.byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rbx] [(2,[1, 8, 0x451080, 16, 0x451088]), (3,[1, 12, 0x451080, 16, 0x451088]), (4,[1, 16, 0x451080, 16, 0x451088])]
  | 0x403a44 =>
      bind [.zero, .byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rbx] [(2,[0, 1, 8, 0x451080, 16, 0x451088]), (3,[0, 1, 12, 0x451080, 16, 0x451088]), (4,[1, 1, 16, 0x451080, 16, 0x451088])]
  | 0x403a46 =>
      bind [.reg .r12, .reg .r14, .reg .r15, .reg .rbx] [(4,[16, 0x451080, 16, 0x451088])]
  | 0x403a49 =>
      bind [.reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rbx] [(4,[16, 0, 0x451080, 16, 0x451088])]
  | 0x403a4d =>
      bind [.zero, .reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rbx] [(4,[0, 16, 0, 0x451080, 16, 0x451088])]
  | 0x403a54 =>
      bind [.byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rbx] [(2,[1, 8, 0x451080, 16, 0x451088]), (3,[1, 12, 0x451080, 16, 0x451088])]
  | 0x403a58 =>
      bind [.byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(2,[1, 8, 0x451080, 16, 0x451088, 0x451088]), (3,[1, 12, 0x451080, 16, 0x45108c, 0x451088])]
  | 0x403a5c =>
      bind [.byte .rbp, .reg .r12, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(2,[1, 12, 0x451080, 16, 0x451088, 0x451088]), (3,[1, 16, 0x451080, 16, 0x45108c, 0x451088])]
  | 0x403a5f =>
      bind [.byte .rbp, .reg .r12, .reg .r13, .reg .r14, .reg .r15, .reg .rax, .reg .rbx] [(2,[1, 12, 0, 0x451080, 16, 0x451088, 0x451088]), (3,[1, 16, 0, 0x451080, 16, 0x45108c, 0x451088])]
  | _ => []

structure Action where
  writes : List Syntax.Reg
  assignments : List (Field × Expr)
  store : Option WordClose
  edges : List (Nat × Option Binding)

def action : Nat → Action
  | 0x40045f => ⟨[.r14],[(.reg .r14,(.add (.literal 0x8) (.field (.reg .rbp))))],none,[(0x400463,none)]⟩
  | 0x400463 => ⟨[.r15],[(.reg .r15,(.literal 0x10))],none,[(0x400469,none)]⟩
  | 0x400469 => ⟨[.r12],[(.reg .r12,(.literal 0x8))],none,[(0x40046f,none)]⟩
  | 0x40046f => ⟨[.r13],[(.byte .r13,(.literal 0x1))],none,[(0x400472,none)]⟩
  | 0x400472 => ⟨[.rbx],[(.reg .rbx,(.field (.reg .rbp)))],none,[(0x400475,none)]⟩
  | 0x400475 => ⟨[.rax],[(.reg .rax,(.field (.reg .rbx)))],none,[(0x400478,none)]⟩
  | 0x400478 => ⟨[],[(.zero,(.eq (.bit (.field (.byte .r13))) (.literal 0x0)))],none,[(0x40047c,none)]⟩
  | 0x40047c => ⟨[],[],none,[(0x40049b,some (.zero,0)), (0x40047e,some (.zero,1))]⟩
  | 0x40047e => ⟨[],[],none,[(0x4004e0,none)]⟩
  | 0x400480 => ⟨[.rbx],[(.reg .rbx,(.add (.literal 0x4) (.field (.reg .rax))))],none,[(0x400484,none)]⟩
  | 0x400484 => ⟨[.rdi],[],none,[(0x400487,none)]⟩
  | 0x400487 => ⟨[],[],(some .requestLoop),[(0x40048d,none)]⟩
  | 0x40048d => ⟨[],[],none,[(0x400490,none)]⟩
  | 0x400490 => ⟨[],[],none,[(0x4004c4,none), (0x400492,none)]⟩
  | 0x400492 => ⟨[.rax],[(.reg .rax,(.field (.reg .rbx)))],none,[(0x400495,none)]⟩
  | 0x400495 => ⟨[],[(.zero,(.eq (.bit (.field (.byte .r13))) (.literal 0x0)))],none,[(0x400499,none)]⟩
  | 0x400499 => ⟨[],[],none,[(0x4004e0,some (.zero,1)), (0x40049b,some (.zero,0))]⟩
  | 0x40049b => ⟨[.r13],[(.byte .r13,(.literal 0x1))],none,[(0x40049e,none)]⟩
  | 0x40049e => ⟨[],[(.zero,(.eq (.field (.reg .rax)) (.literal 0x0)))],none,[(0x4004a1,none)]⟩
  | 0x4004a1 => ⟨[],[],none,[(0x4004a8,some (.zero,1)), (0x4004a3,some (.zero,0))]⟩
  | 0x4004a3 => ⟨[],[(.zero,(.eq (.field (.reg .rax)) (.field (.reg .r14))))],none,[(0x4004a6,none)]⟩
  | 0x4004a6 => ⟨[],[],none,[(0x400480,some (.zero,0)), (0x4004a8,some (.zero,1))]⟩
  | 0x4004a8 => ⟨[],[(.zero,(.eq (.field (.reg .r12)) (.literal 0x10)))],none,[(0x4004ac,none)]⟩
  | 0x4004ac => ⟨[],[],none,[(0x4004b8,some (.zero,0)), (0x4004ae,some (.zero,1))]⟩
  | 0x4004ae => ⟨[.rbx],[(.reg .rbx,(.literal 0x0))],none,[(0x4004b0,none)]⟩
  | 0x4004b0 => ⟨[],[(.zero,(.eq (.field (.reg .r15)) (.literal 0x18)))],none,[(0x4004b4,none)]⟩
  | 0x4004b4 => ⟨[],[],none,[(0x4004e9,some (.zero,0)), (0x4004b6,some (.zero,1))]⟩
  | 0x4004b6 => ⟨[],[],none,[(0x4004f6,none)]⟩
  | 0x4004b8 => ⟨[.rax],[(.reg .rax,(.add (.field (.reg .r12)) (.field (.reg .rbp))))],none,[(0x4004bc,none)]⟩
  | 0x4004bc => ⟨[.r12],[(.reg .r12,(.add (.field (.reg .r12)) (.literal 0x4)))],none,[(0x4004c0,none)]⟩
  | 0x4004c0 => ⟨[.rbx],[(.reg .rbx,(.literal 0x0))],none,[(0x4004c2,none)]⟩
  | 0x4004c2 => ⟨[],[],none,[(0x400484,none)]⟩
  | 0x4004c4 => ⟨[],[],none,[(0x4004c7,none)]⟩
  | 0x4004c7 => ⟨[.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r10, .r11],[],none,[(0x4004cc,none)]⟩
  | 0x4004cc => ⟨[.rdx],[],none,[(0x4004cf,none)]⟩
  | 0x4004cf => ⟨[],[],none,[(0x4004d2,none)]⟩
  | 0x4004d2 => ⟨[.rax],[],none,[(0x4004d5,none)]⟩
  | 0x4004d5 => ⟨[.rdx],[],none,[(0x4004d7,none)]⟩
  | 0x4004d7 => ⟨[.rax],[(.reg .rax,(.field (.reg .rbx)))],none,[(0x4004da,none)]⟩
  | 0x4004da => ⟨[],[(.zero,(.eq (.bit (.field (.byte .r13))) (.literal 0x0)))],none,[(0x4004de,none)]⟩
  | 0x4004de => ⟨[],[],none,[(0x40049b,some (.zero,0)), (0x4004e0,some (.zero,1))]⟩
  | 0x4004e0 => ⟨[.rbx],[(.reg .rbx,(.field (.reg .rax)))],none,[(0x4004e3,none)]⟩
  | 0x4004e3 => ⟨[],[(.zero,(.eq (.field (.reg .r15)) (.literal 0x18)))],none,[(0x4004e7,none)]⟩
  | 0x4004e7 => ⟨[],[],none,[(0x4004f6,some (.zero,1)), (0x4004e9,some (.zero,0))]⟩
  | 0x4004e9 => ⟨[.rax],[(.reg .rax,(.add (.field (.reg .r15)) (.field (.reg .rbp))))],none,[(0x4004ed,none)]⟩
  | 0x4004ed => ⟨[.r15],[(.reg .r15,(.add (.field (.reg .r15)) (.literal 0x4)))],none,[(0x4004f1,none)]⟩
  | 0x4004f1 => ⟨[.r13],[(.byte .r13,(.literal 0x0))],none,[(0x4004f4,none)]⟩
  | 0x4004f4 => ⟨[],[],none,[(0x400484,none)]⟩
  | 0x400648 => ⟨[.rbx],[(.reg .rbx,(.literal 0x10))],none,[(0x40064d,none)]⟩
  | 0x40064d => ⟨[.r14],[(.reg .r14,(.literal 0x8))],none,[(0x400653,none)]⟩
  | 0x400653 => ⟨[.rbp],[(.byte .rbp,(.literal 0x1))],none,[(0x400656,none)]⟩
  | 0x400656 => ⟨[.rax],[(.reg .rax,(.literal 0x451080))],none,[(0x40065d,none)]⟩
  | 0x40065d => ⟨[],[],none,[(0x400660,none)]⟩
  | 0x400660 => ⟨[],[(.zero,(.eq (.bit (.field (.byte .rbp))) (.literal 0x0)))],none,[(0x400664,none)]⟩
  | 0x400664 => ⟨[],[],none,[(0x400680,some (.zero,1)), (0x400666,some (.zero,0))]⟩
  | 0x400666 => ⟨[.rbp],[(.byte .rbp,(.literal 0x1))],none,[(0x400669,none)]⟩
  | 0x400669 => ⟨[],[(.zero,(.eq (.field (.reg .rax)) (.literal 0x0)))],none,[(0x40066c,none)]⟩
  | 0x40066c => ⟨[],[],none,[(0x4006c0,some (.zero,1)), (0x40066e,some (.zero,0))]⟩
  | 0x40066e => ⟨[],[(.zero,(.eq (.field (.reg .rax)) (.literal 0x451088)))],none,[(0x400674,none)]⟩
  | 0x400674 => ⟨[],[],none,[(0x4006c0,some (.zero,1)), (0x400676,some (.zero,0))]⟩
  | 0x400676 => ⟨[.r15],[(.reg .r15,(.add (.literal 0x4) (.field (.reg .rax))))],none,[(0x40067a,none)]⟩
  | 0x40067a => ⟨[],[],none,[(0x400696,none)]⟩
  | 0x400680 => ⟨[.r15],[(.reg .r15,(.field (.reg .rax)))],none,[(0x400683,none)]⟩
  | 0x400683 => ⟨[],[(.zero,(.eq (.field (.reg .rbx)) (.literal 0x18)))],none,[(0x400687,none)]⟩
  | 0x400687 => ⟨[],[],none,[(0x4006e1,some (.zero,1)), (0x400689,some (.zero,0))]⟩
  | 0x400689 => ⟨[.rax],[(.reg .rax,(.add (.literal 0x451080) (.field (.reg .rbx))))],none,[(0x400690,none)]⟩
  | 0x400690 => ⟨[.rbx],[(.reg .rbx,(.add (.field (.reg .rbx)) (.literal 0x4)))],none,[(0x400694,none)]⟩
  | 0x400694 => ⟨[.rbp],[(.byte .rbp,(.literal 0x0))],none,[(0x400696,none)]⟩
  | 0x400696 => ⟨[.rdi],[],none,[(0x400699,none)]⟩
  | 0x400699 => ⟨[],[],(some .stopLoop),[(0x40069f,none)]⟩
  | 0x40069f => ⟨[.rax],[(.reg .rax,(.field (.reg .r15)))],none,[(0x4006a2,none)]⟩
  | 0x4006a2 => ⟨[],[],none,[(0x4006a5,none)]⟩
  | 0x4006a5 => ⟨[],[],none,[(0x400660,none), (0x4006a7,none)]⟩
  | 0x4006a7 => ⟨[.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r10, .r11],[],none,[(0x4006ac,none)]⟩
  | 0x4006ac => ⟨[.rax],[(.reg .rax,(.field (.reg .r15)))],none,[(0x4006af,none)]⟩
  | 0x4006af => ⟨[],[],none,[(0x400660,none)]⟩
  | 0x4006c0 => ⟨[],[(.zero,(.eq (.field (.reg .r14)) (.literal 0x10)))],none,[(0x4006c4,none)]⟩
  | 0x4006c4 => ⟨[],[],none,[(0x4006d1,some (.zero,0)), (0x4006c6,some (.zero,1))]⟩
  | 0x4006c6 => ⟨[.r15],[(.reg .r15,(.literal 0x0))],none,[(0x4006c9,none)]⟩
  | 0x4006c9 => ⟨[],[(.zero,(.eq (.field (.reg .rbx)) (.literal 0x18)))],none,[(0x4006cd,none)]⟩
  | 0x4006cd => ⟨[],[],none,[(0x400689,some (.zero,0)), (0x4006cf,some (.zero,1))]⟩
  | 0x4006cf => ⟨[],[],none,[(0x4006e1,none)]⟩
  | 0x4006d1 => ⟨[.rax],[(.reg .rax,(.add (.literal 0x451080) (.field (.reg .r14))))],none,[(0x4006d8,none)]⟩
  | 0x4006d8 => ⟨[.r14],[(.reg .r14,(.add (.field (.reg .r14)) (.literal 0x4)))],none,[(0x4006dc,none)]⟩
  | 0x4006dc => ⟨[.r15],[(.reg .r15,(.literal 0x0))],none,[(0x4006df,none)]⟩
  | 0x4006df => ⟨[],[],none,[(0x400696,none)]⟩
  | 0x4039ce => ⟨[.r15],[(.reg .r15,(.literal 0x10))],none,[(0x4039d4,none)]⟩
  | 0x4039d4 => ⟨[.r12],[(.reg .r12,(.literal 0x8))],none,[(0x4039da,none)]⟩
  | 0x4039da => ⟨[.rbp],[(.byte .rbp,(.literal 0x1))],none,[(0x4039dd,none)]⟩
  | 0x4039dd => ⟨[.rax],[(.reg .rax,(.field (.reg .r14)))],none,[(0x4039e0,none)]⟩
  | 0x4039e0 => ⟨[],[(.zero,(.eq (.bit (.field (.byte .rbp))) (.literal 0x0)))],none,[(0x4039e4,none)]⟩
  | 0x4039e4 => ⟨[],[],none,[(0x403a00,some (.zero,1)), (0x4039e6,some (.zero,0))]⟩
  | 0x4039e6 => ⟨[.rbp],[(.byte .rbp,(.literal 0x1))],none,[(0x4039e9,none)]⟩
  | 0x4039e9 => ⟨[],[(.zero,(.eq (.field (.reg .rax)) (.literal 0x0)))],none,[(0x4039ec,none)]⟩
  | 0x4039ec => ⟨[],[],none,[(0x403a40,some (.zero,1)), (0x4039ee,some (.zero,0))]⟩
  | 0x4039ee => ⟨[],[(.zero,(.eq (.field (.reg .rax)) (.field (.reg .rbx))))],none,[(0x4039f1,none)]⟩
  | 0x4039f1 => ⟨[],[],none,[(0x403a40,some (.zero,1)), (0x4039f3,some (.zero,0))]⟩
  | 0x4039f3 => ⟨[.r13],[(.reg .r13,(.add (.literal 0x4) (.field (.reg .rax))))],none,[(0x4039f7,none)]⟩
  | 0x4039f7 => ⟨[],[],none,[(0x403a17,none)]⟩
  | 0x403a00 => ⟨[.r13],[(.reg .r13,(.field (.reg .rax)))],none,[(0x403a03,none)]⟩
  | 0x403a03 => ⟨[],[(.zero,(.eq (.field (.reg .r15)) (.literal 0x18)))],none,[(0x403a07,none)]⟩
  | 0x403a07 => ⟨[],[],none,[(0x4057dd,some (.zero,1)), (0x403a0d,some (.zero,0))]⟩
  | 0x403a0d => ⟨[.rax],[(.reg .rax,(.add (.field (.reg .r14)) (.field (.reg .r15))))],none,[(0x403a11,none)]⟩
  | 0x403a11 => ⟨[.r15],[(.reg .r15,(.add (.field (.reg .r15)) (.literal 0x4)))],none,[(0x403a15,none)]⟩
  | 0x403a15 => ⟨[.rbp],[(.byte .rbp,(.literal 0x0))],none,[(0x403a17,none)]⟩
  | 0x403a17 => ⟨[.rdi],[],none,[(0x403a1a,none)]⟩
  | 0x403a1a => ⟨[],[],(some .overflowLoop),[(0x403a20,none)]⟩
  | 0x403a20 => ⟨[.rax],[(.reg .rax,(.field (.reg .r13)))],none,[(0x403a23,none)]⟩
  | 0x403a23 => ⟨[],[],none,[(0x403a26,none)]⟩
  | 0x403a26 => ⟨[],[],none,[(0x4039e0,none), (0x403a28,none)]⟩
  | 0x403a28 => ⟨[.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r10, .r11],[],none,[(0x403a2d,none)]⟩
  | 0x403a2d => ⟨[.rax],[(.reg .rax,(.field (.reg .r13)))],none,[(0x403a30,none)]⟩
  | 0x403a30 => ⟨[],[],none,[(0x4039e0,none)]⟩
  | 0x403a40 => ⟨[],[(.zero,(.eq (.field (.reg .r12)) (.literal 0x10)))],none,[(0x403a44,none)]⟩
  | 0x403a44 => ⟨[],[],none,[(0x403a54,some (.zero,0)), (0x403a46,some (.zero,1))]⟩
  | 0x403a46 => ⟨[.r13],[(.reg .r13,(.literal 0x0))],none,[(0x403a49,none)]⟩
  | 0x403a49 => ⟨[],[(.zero,(.eq (.field (.reg .r15)) (.literal 0x18)))],none,[(0x403a4d,none)]⟩
  | 0x403a4d => ⟨[],[],none,[(0x403a0d,some (.zero,0)), (0x403a4f,some (.zero,1))]⟩
  | 0x403a4f => ⟨[],[],none,[(0x4057dd,none)]⟩
  | 0x403a54 => ⟨[.rax],[(.reg .rax,(.add (.field (.reg .r14)) (.field (.reg .r12))))],none,[(0x403a58,none)]⟩
  | 0x403a58 => ⟨[.r12],[(.reg .r12,(.add (.field (.reg .r12)) (.literal 0x4)))],none,[(0x403a5c,none)]⟩
  | 0x403a5c => ⟨[.r13],[(.reg .r13,(.literal 0x0))],none,[(0x403a5f,none)]⟩
  | 0x403a5f => ⟨[],[],none,[(0x403a17,none)]⟩
  | _ => ⟨[],[],none,[]⟩

def sources : List Nat := [
  0x40045f, 0x400463, 0x400469, 0x40046f, 0x400472, 0x400475, 0x400478, 0x40047c, 0x40047e,
  0x400480, 0x400484, 0x400487, 0x40048d, 0x400490, 0x400492, 0x400495, 0x400499, 0x40049b,
  0x40049e, 0x4004a1, 0x4004a3, 0x4004a6, 0x4004a8, 0x4004ac, 0x4004ae, 0x4004b0, 0x4004b4,
  0x4004b6, 0x4004b8, 0x4004bc, 0x4004c0, 0x4004c2, 0x4004c4, 0x4004c7, 0x4004cc, 0x4004cf,
  0x4004d2, 0x4004d5, 0x4004d7, 0x4004da, 0x4004de, 0x4004e0, 0x4004e3, 0x4004e7, 0x4004e9,
  0x4004ed, 0x4004f1, 0x4004f4, 0x400648, 0x40064d, 0x400653, 0x400656, 0x40065d, 0x400660,
  0x400664, 0x400666, 0x400669, 0x40066c, 0x40066e, 0x400674, 0x400676, 0x40067a, 0x400680,
  0x400683, 0x400687, 0x400689, 0x400690, 0x400694, 0x400696, 0x400699, 0x40069f, 0x4006a2,
  0x4006a5, 0x4006a7, 0x4006ac, 0x4006af, 0x4006c0, 0x4006c4, 0x4006c6, 0x4006c9, 0x4006cd,
  0x4006cf, 0x4006d1, 0x4006d8, 0x4006dc, 0x4006df, 0x4039ce, 0x4039d4, 0x4039da, 0x4039dd,
  0x4039e0, 0x4039e4, 0x4039e6, 0x4039e9, 0x4039ec, 0x4039ee, 0x4039f1, 0x4039f3, 0x4039f7,
  0x403a00, 0x403a03, 0x403a07, 0x403a0d, 0x403a11, 0x403a15, 0x403a17, 0x403a1a, 0x403a20,
  0x403a23, 0x403a26, 0x403a28, 0x403a2d, 0x403a30, 0x403a40, 0x403a44, 0x403a46, 0x403a49,
  0x403a4d, 0x403a4f, 0x403a54, 0x403a58, 0x403a5c, 0x403a5f]

def nodes : List Nat := [
  0x400463, 0x400469, 0x40046f, 0x400472, 0x400475, 0x400478, 0x40047c, 0x40047e, 0x400480,
  0x400484, 0x400487, 0x40048d, 0x400490, 0x400492, 0x400495, 0x400499, 0x40049b, 0x40049e,
  0x4004a1, 0x4004a3, 0x4004a6, 0x4004a8, 0x4004ac, 0x4004ae, 0x4004b0, 0x4004b4, 0x4004b6,
  0x4004b8, 0x4004bc, 0x4004c0, 0x4004c2, 0x4004c4, 0x4004c7, 0x4004cf, 0x4004d2, 0x4004d5,
  0x4004d7, 0x4004da, 0x4004de, 0x4004e0, 0x4004e3, 0x4004e7, 0x4004e9, 0x4004ed, 0x4004f1,
  0x4004f4, 0x40064d, 0x400653, 0x400656, 0x40065d, 0x400660, 0x400664, 0x400666, 0x400669,
  0x40066c, 0x40066e, 0x400674, 0x400676, 0x40067a, 0x400680, 0x400683, 0x400687, 0x400689,
  0x400690, 0x400694, 0x400696, 0x400699, 0x40069f, 0x4006a2, 0x4006a5, 0x4006a7, 0x4006af,
  0x4006c0, 0x4006c4, 0x4006c6, 0x4006c9, 0x4006cd, 0x4006cf, 0x4006d1, 0x4006d8, 0x4006dc,
  0x4006df, 0x4039d4, 0x4039da, 0x4039dd, 0x4039e0, 0x4039e4, 0x4039e6, 0x4039e9, 0x4039ec,
  0x4039ee, 0x4039f1, 0x4039f3, 0x4039f7, 0x403a00, 0x403a03, 0x403a07, 0x403a0d, 0x403a11,
  0x403a15, 0x403a17, 0x403a1a, 0x403a20, 0x403a23, 0x403a26, 0x403a28, 0x403a30, 0x403a40,
  0x403a44, 0x403a46, 0x403a49, 0x403a4d, 0x403a4f, 0x403a54, 0x403a58, 0x403a5c, 0x403a5f]

def returnNodes : List Nat := [
  0x4004cc, 0x4006ac, 0x403a2d]

def fields : List Field :=
  [.reg .rax,.reg .rbx,.reg .rbp,.reg .r12,.reg .r13,.reg .r14,.reg .r15,
   .byte .rbp,.byte .r13,.zero]

def transferOK (pc : Nat) : Bool :=
  let a := action pc
  a.edges.all fun (next,guard) =>
    if nodes.contains next || returnNodes.contains next then
      checked fields (effect a.writes a.assignments) guard a.store.isSome (patterns pc) (patterns next)
    else
      (patterns pc).all (fun p => !compatible p guard || p.cleared == 6)

def storeOK (pc : Nat) : Bool :=
  let a := action pc
  (patterns pc).all fun p => match a.store with
    | none => decide (p.cleared ≤ 6)
    | some c => pc == c.reset && decide (p.cleared < 6) &&
        (p.values.lookup (.reg .rax) == some (BitVec.ofNat 64 (0x451080+4*p.cleared)))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem transfers : sources.all transferOK = true := by decide +kernel
theorem stores : sources.all storeOK = true := by decide +kernel

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
