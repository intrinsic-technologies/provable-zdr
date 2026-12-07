import ProvableZdr.Gate.Contracts.Wire.Store
import ProvableZdr.Gate.Contracts.Wire.Number

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess
open ProvableZdr.Gate.Contracts.Wire

inductive MainLoad where
  | at4009c7
  | at400a40
  | at400c54
  | at400d40
  | at400db6
  | at400e3e
  | at400e5a
  | at400ec3
  | at400f4c
  | at400f71
  | at400fc6
  | at40106f
  | at40115e
  | at401174
  | at401183

def MainLoad.pc : MainLoad → BitVec 64
  | .at4009c7 => 0x4009c7
  | .at400a40 => 0x400a40
  | .at400c54 => 0x400c54
  | .at400d40 => 0x400d40
  | .at400db6 => 0x400db6
  | .at400e3e => 0x400e3e
  | .at400e5a => 0x400e5a
  | .at400ec3 => 0x400ec3
  | .at400f4c => 0x400f4c
  | .at400f71 => 0x400f71
  | .at400fc6 => 0x400fc6
  | .at40106f => 0x40106f
  | .at40115e => 0x40115e
  | .at401174 => 0x401174
  | .at401183 => 0x401183

def MainLoad.opcode : MainLoad → UInt8
  | .at4009c7 => 0xbb
  | .at400a40 => 0xba
  | .at400c54 => 0xb8
  | .at400d40 => 0xba
  | .at400db6 => 0xba
  | .at400e3e => 0xba
  | .at400e5a => 0xba
  | .at400ec3 => 0xba
  | .at400f4c => 0xbf
  | .at400f71 => 0xba
  | .at400fc6 => 0xba
  | .at40106f => 0xba
  | .at40115e => 0xba
  | .at401174 => 0xba
  | .at401183 => 0xba

def MainLoad.immediate : MainLoad → BitVec 32
  | .at4009c7 => 0x10
  | .at400a40 => 0x1
  | .at400c54 => 0x100010
  | .at400d40 => 0x1
  | .at400db6 => 0x3
  | .at400e3e => 0x85
  | .at400e5a => 0x1d
  | .at400ec3 => 0x82
  | .at400f4c => 0x1
  | .at400f71 => 0x3641
  | .at400fc6 => 0x4
  | .at40106f => 0x8
  | .at40115e => 0x8
  | .at401174 => 0x100010
  | .at401183 => 0x3641

noncomputable def MainLoad.location : MainLoad → Control.Location
  | .at4009c7 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,5,25,Img.Fn.f_400980.b5 Img.place_f_400980⟩
  | .at400a40 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,13,50,Img.Fn.f_400980.b13 Img.place_f_400980⟩
  | .at400c54 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,51,150,Img.Fn.f_400980.b51 Img.place_f_400980⟩
  | .at400d40 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,74,200,Img.Fn.f_400980.b74 Img.place_f_400980⟩
  | .at400db6 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,81,223,Img.Fn.f_400980.b81 Img.place_f_400980⟩
  | .at400e3e => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,90,256,Img.Fn.f_400980.b90 Img.place_f_400980⟩
  | .at400e5a => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,92,262,Img.Fn.f_400980.b92 Img.place_f_400980⟩
  | .at400ec3 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,99,283,Img.Fn.f_400980.b99 Img.place_f_400980⟩
  | .at400f4c => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,108,317,Img.Fn.f_400980.b108 Img.place_f_400980⟩
  | .at400f71 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,111,326,Img.Fn.f_400980.b111 Img.place_f_400980⟩
  | .at400fc6 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,116,341,Img.Fn.f_400980.b116 Img.place_f_400980⟩
  | .at40106f => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,128,381,Img.Fn.f_400980.b128 Img.place_f_400980⟩
  | .at40115e => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,139,438,Img.Fn.f_400980.b139 Img.place_f_400980⟩
  | .at401174 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,141,442,Img.Fn.f_400980.b141 Img.place_f_400980⟩
  | .at401183 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,142,446,Img.Fn.f_400980.b142 Img.place_f_400980⟩

def MainLoad.nextPC (row : MainLoad) : BitVec 64 := row.pc + 5

theorem MainLoad.located (row : MainLoad) : Control.locate (row.nextPC) = some row.location := by
  cases row <;> kernel_rfl

theorem MainLoad.guard_at (row : MainLoad) {s : KernelState} (pc : s.RIP = row.nextPC) (i : StepInputs) :
    Control.guards s.RIP (attemptState s i.bits) row.location.body := by
  cases row with
  | at4009c7 =>
    change s.RIP = 0x4009cc at pc
    have p22 : Img.place_f_400980.pc Img.Fn.f_400980.code 22 = 0x4009b5 := rfl
    have p23 : Img.place_f_400980.pc Img.Fn.f_400980.code 23 = 0x4009be := rfl
    have p24 : Img.place_f_400980.pc Img.Fn.f_400980.code 24 = 0x4009c7 := rfl
    have p25 : Img.place_f_400980.pc Img.Fn.f_400980.code 25 = 0x4009cc := rfl
    have p26 : Img.place_f_400980.pc Img.Fn.f_400980.code 26 = 0x4009d1 := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b5,Control.guards,Lift.Guard,pc,p22,p23,p24,p25,p26]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 15,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at400a40 =>
    change s.RIP = 0x400a45 at pc
    have p49 : Img.place_f_400980.pc Img.Fn.f_400980.code 49 = 0x400a40 := rfl
    have p50 : Img.place_f_400980.pc Img.Fn.f_400980.code 50 = 0x400a45 := rfl
    have p51 : Img.place_f_400980.pc Img.Fn.f_400980.code 51 = 0x400a48 := rfl
    have p52 : Img.place_f_400980.pc Img.Fn.f_400980.code 52 = 0x400a4b := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b13,Control.guards,Lift.Guard,pc,p49,p50,p51,p52]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 7,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at400c54 =>
    change s.RIP = 0x400c59 at pc
    have p148 : Img.place_f_400980.pc Img.Fn.f_400980.code 148 = 0x400c4a := rfl
    have p149 : Img.place_f_400980.pc Img.Fn.f_400980.code 149 = 0x400c54 := rfl
    have p150 : Img.place_f_400980.pc Img.Fn.f_400980.code 150 = 0x400c59 := rfl
    have p151 : Img.place_f_400980.pc Img.Fn.f_400980.code 151 = 0x400c5e := rfl
    have p152 : Img.place_f_400980.pc Img.Fn.f_400980.code 152 = 0x400c62 := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b51,Control.guards,Lift.Guard,pc,p148,p149,p150,p151,p152]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 1,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at400d40 =>
    change s.RIP = 0x400d45 at pc
    have p197 : Img.place_f_400980.pc Img.Fn.f_400980.code 197 = 0x400d32 := rfl
    have p198 : Img.place_f_400980.pc Img.Fn.f_400980.code 198 = 0x400d39 := rfl
    have p199 : Img.place_f_400980.pc Img.Fn.f_400980.code 199 = 0x400d40 := rfl
    have p200 : Img.place_f_400980.pc Img.Fn.f_400980.code 200 = 0x400d45 := rfl
    have p201 : Img.place_f_400980.pc Img.Fn.f_400980.code 201 = 0x400d48 := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b74,Control.guards,Lift.Guard,pc,p197,p198,p199,p200,p201]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 1,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at400db6 =>
    change s.RIP = 0x400dbb at pc
    have p220 : Img.place_f_400980.pc Img.Fn.f_400980.code 220 = 0x400da8 := rfl
    have p221 : Img.place_f_400980.pc Img.Fn.f_400980.code 221 = 0x400daf := rfl
    have p222 : Img.place_f_400980.pc Img.Fn.f_400980.code 222 = 0x400db6 := rfl
    have p223 : Img.place_f_400980.pc Img.Fn.f_400980.code 223 = 0x400dbb := rfl
    have p224 : Img.place_f_400980.pc Img.Fn.f_400980.code 224 = 0x400dbe := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b81,Control.guards,Lift.Guard,pc,p220,p221,p222,p223,p224]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 1,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at400e3e =>
    change s.RIP = 0x400e43 at pc
    have p253 : Img.place_f_400980.pc Img.Fn.f_400980.code 253 = 0x400e30 := rfl
    have p254 : Img.place_f_400980.pc Img.Fn.f_400980.code 254 = 0x400e37 := rfl
    have p255 : Img.place_f_400980.pc Img.Fn.f_400980.code 255 = 0x400e3e := rfl
    have p256 : Img.place_f_400980.pc Img.Fn.f_400980.code 256 = 0x400e43 := rfl
    have p257 : Img.place_f_400980.pc Img.Fn.f_400980.code 257 = 0x400e45 := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b90,Control.guards,Lift.Guard,pc,p253,p254,p255,p256,p257]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 1,Component.flags,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> exact fun h => h
  | at400e5a =>
    change s.RIP = 0x400e5f at pc
    have p260 : Img.place_f_400980.pc Img.Fn.f_400980.code 260 = 0x400e53 := rfl
    have p261 : Img.place_f_400980.pc Img.Fn.f_400980.code 261 = 0x400e5a := rfl
    have p262 : Img.place_f_400980.pc Img.Fn.f_400980.code 262 = 0x400e5f := rfl
    have p263 : Img.place_f_400980.pc Img.Fn.f_400980.code 263 = 0x400e66 := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b92,Control.guards,Lift.Guard,pc,p260,p261,p262,p263]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 6,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at400ec3 =>
    change s.RIP = 0x400ec8 at pc
    have p280 : Img.place_f_400980.pc Img.Fn.f_400980.code 280 = 0x400eb5 := rfl
    have p281 : Img.place_f_400980.pc Img.Fn.f_400980.code 281 = 0x400ebc := rfl
    have p282 : Img.place_f_400980.pc Img.Fn.f_400980.code 282 = 0x400ec3 := rfl
    have p283 : Img.place_f_400980.pc Img.Fn.f_400980.code 283 = 0x400ec8 := rfl
    have p284 : Img.place_f_400980.pc Img.Fn.f_400980.code 284 = 0x400eca := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b99,Control.guards,Lift.Guard,pc,p280,p281,p282,p283,p284]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 1,Component.flags,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> exact fun h => h
  | at400f4c =>
    change s.RIP = 0x400f51 at pc
    have p316 : Img.place_f_400980.pc Img.Fn.f_400980.code 316 = 0x400f4c := rfl
    have p317 : Img.place_f_400980.pc Img.Fn.f_400980.code 317 = 0x400f51 := rfl
    have p318 : Img.place_f_400980.pc Img.Fn.f_400980.code 318 = 0x400f54 := rfl
    have p319 : Img.place_f_400980.pc Img.Fn.f_400980.code 319 = 0x400f56 := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b108,Control.guards,Lift.Guard,pc,p316,p317,p318,p319]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 6,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at400f71 =>
    change s.RIP = 0x400f76 at pc
    have p324 : Img.place_f_400980.pc Img.Fn.f_400980.code 324 = 0x400f6a := rfl
    have p325 : Img.place_f_400980.pc Img.Fn.f_400980.code 325 = 0x400f71 := rfl
    have p326 : Img.place_f_400980.pc Img.Fn.f_400980.code 326 = 0x400f76 := rfl
    have p327 : Img.place_f_400980.pc Img.Fn.f_400980.code 327 = 0x400f7d := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b111,Control.guards,Lift.Guard,pc,p324,p325,p326,p327]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 6,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at400fc6 =>
    change s.RIP = 0x400fcb at pc
    have p338 : Img.place_f_400980.pc Img.Fn.f_400980.code 338 = 0x400fb8 := rfl
    have p339 : Img.place_f_400980.pc Img.Fn.f_400980.code 339 = 0x400fbf := rfl
    have p340 : Img.place_f_400980.pc Img.Fn.f_400980.code 340 = 0x400fc6 := rfl
    have p341 : Img.place_f_400980.pc Img.Fn.f_400980.code 341 = 0x400fcb := rfl
    have p342 : Img.place_f_400980.pc Img.Fn.f_400980.code 342 = 0x400fce := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b116,Control.guards,Lift.Guard,pc,p338,p339,p340,p341,p342]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 1,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at40106f =>
    change s.RIP = 0x401074 at pc
    have p377 : Img.place_f_400980.pc Img.Fn.f_400980.code 377 = 0x40105c := rfl
    have p378 : Img.place_f_400980.pc Img.Fn.f_400980.code 378 = 0x401061 := rfl
    have p379 : Img.place_f_400980.pc Img.Fn.f_400980.code 379 = 0x401068 := rfl
    have p380 : Img.place_f_400980.pc Img.Fn.f_400980.code 380 = 0x40106f := rfl
    have p381 : Img.place_f_400980.pc Img.Fn.f_400980.code 381 = 0x401074 := rfl
    have p382 : Img.place_f_400980.pc Img.Fn.f_400980.code 382 = 0x40107b := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b128,Control.guards,Lift.Guard,pc,p377,p378,p379,p380,p381,p382]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 6,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at40115e =>
    change s.RIP = 0x401163 at pc
    have p434 : Img.place_f_400980.pc Img.Fn.f_400980.code 434 = 0x40114b := rfl
    have p435 : Img.place_f_400980.pc Img.Fn.f_400980.code 435 = 0x401150 := rfl
    have p436 : Img.place_f_400980.pc Img.Fn.f_400980.code 436 = 0x401157 := rfl
    have p437 : Img.place_f_400980.pc Img.Fn.f_400980.code 437 = 0x40115e := rfl
    have p438 : Img.place_f_400980.pc Img.Fn.f_400980.code 438 = 0x401163 := rfl
    have p439 : Img.place_f_400980.pc Img.Fn.f_400980.code 439 = 0x40116a := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b139,Control.guards,Lift.Guard,pc,p434,p435,p436,p437,p438,p439]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 6,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact fun h => h
  | at401174 =>
    change s.RIP = 0x401179 at pc
    have p441 : Img.place_f_400980.pc Img.Fn.f_400980.code 441 = 0x401174 := rfl
    have p442 : Img.place_f_400980.pc Img.Fn.f_400980.code 442 = 0x401179 := rfl
    have p443 : Img.place_f_400980.pc Img.Fn.f_400980.code 443 = 0x40117b := rfl
    have p444 : Img.place_f_400980.pc Img.Fn.f_400980.code 444 = 0x40117e := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b141,Control.guards,Lift.Guard,pc,p441,p442,p443,p444]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 7,Component.flags,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> exact fun h => h
  | at401183 =>
    change s.RIP = 0x401188 at pc
    have p445 : Img.place_f_400980.pc Img.Fn.f_400980.code 445 = 0x401183 := rfl
    have p446 : Img.place_f_400980.pc Img.Fn.f_400980.code 446 = 0x401188 := rfl
    have p447 : Img.place_f_400980.pc Img.Fn.f_400980.code 447 = 0x40118a := rfl
    have p448 : Img.place_f_400980.pc Img.Fn.f_400980.code 448 = 0x40118d := rfl
    simp [MainLoad.location,Img.Fn.f_400980.b142,Control.guards,Lift.Guard,pc,p445,p446,p447,p448]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c member addr
    change c ∈ [Component.reg 7,Component.flags,Component.rip] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> exact fun h => h

end ProvableZdr.Gate.Proof.GateCase
