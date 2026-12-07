import ProvableZdr.Llama2c.Main.Startup.AuxRandom
import LinuxUserProofs.Musl.Program
import ProvableZdr.Llama2c.Launch.Startup

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Spec.Llama2c

abbrev envp (raw : BitVec 64) := raw+112
abbrev auxp (raw : BitVec 64) := raw+120

/-- Auxv is a vector of machine words. Configuration values supplied as
    naturals are represented by exactly the low 64 bits written by the loader. -/
private def words (a : List (Nat × Nat)) := a.map fun (k,v) => (k,(BitVec.ofNat 64 v).toNat)
private def encoded (a : List (Nat × Nat)) := a.flatMap fun (k,v) => [k,v]

private theorem encodedLength (a : List (Nat × Nat)) : (encoded a).length=2*a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [encoded,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at *
    omega

private theorem encodedAt (a : List (Nat × Nat)) (i : Nat) (h : i<a.length) :
    (encoded a).getD (2*i) 0=a[i].1 ∧ (encoded a).getD (2*i+1) 0=a[i].2 := by
  induction a generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      have v := ih i (by simpa using h)
      simpa only [Nat.mul_succ,encoded,List.flatMap_cons,List.cons_append,List.nil_append,
        List.getD_cons_succ,List.getElem_cons_succ] using v

private def headerOk (e : Executable) := e.type==2 && phdrAddress e==0x400040 && e.phnum==6
private theorem header {p : Executable} (h : LinuxUserPrelude.readExecutable Img.elfBytes=.ok p) :
    p.type=2 ∧ phdrAddress p=0x400040 ∧ p.phnum=6 := by
  have checked : (LinuxUserPrelude.readExecutable Img.elfBytes).toOption.any headerOk=true := by decide +kernel
  rw [h] at checked
  simpa only [Except.toOption,Option.any,headerOk,Bool.and_eq_true,beq_iff_eq,and_assoc] using checked

structure Tables (m : KernelData) (raw : BitVec 64) (aux : List (Nat × Nat)) : Prop where
  range : raw.toNat+464≤Memory.userLimit
  env : PointersAt m (envp raw) []
  vector : AuxvAt m (auxp raw) aux
  count : aux.length=21
  plain : ¬LibcSecure aux
  headers : auxValue aux AT_PHDR=0x400040 ∧ auxValue aux AT_PHENT=56 ∧ auxValue aux AT_PHNUM=6
  page : auxValue aux AT_PAGESZ=4096
  random : ∀ e ∈ aux, e.1 = 25 → raw.toNat ≤ (BitVec.ofNat 64 e.2 + 8).toNat ∧
    Readable m (BitVec.ofNat 64 e.2 + 8) 8

private theorem layoutFields (p : Executable) (l : Launch) (b r x f : Nat)
    (base : phdrAddress p+b=0x400040) (num : p.phnum=6)
    (ids : l.uid=l.euid ∧ l.gid=l.egid ∧ l.secure=false) :
    let a := words (auxv p l b r x f)
    ¬LibcSecure a ∧ (auxValue a AT_PHDR=0x400040 ∧ auxValue a AT_PHENT=56 ∧ auxValue a AT_PHNUM=6) ∧
      auxValue a AT_PAGESZ=4096 := by
  obtain ⟨u,g,s⟩ := ids
  simp [words,LibcSecure,auxValue,auxv, AT_UID, AT_EUID, AT_GID, AT_EGID, AT_SECURE, AT_MINSIGSTKSZ,
    AT_HWCAP, AT_PAGESZ, AT_CLKTCK, AT_PHDR, AT_PHENT, AT_PHNUM, AT_BASE, AT_FLAGS, AT_ENTRY,
    AT_RANDOM, AT_HWCAP2, AT_EXECFN, AT_PLATFORM, AT_RSEQ_FEATURE_SIZE, AT_RSEQ_ALIGN,base,num,u,g,s,
    pageSize,BackingStore.pageSize,programHeaderSize,add64,wordModulus]

/-- The exact in-memory environment and auxiliary vector of every release
    process. Musl sees equal real and effective IDs and skips secure startup. -/
theorem tablesAtLaunch {s tid launch input}
    (h : Launch.Startup elfBytes s tid launch input) :
    ∃ a, Tables s.external (Boot.initialRsp s) a := by
  obtain ⟨p,ch,read,possible,load⟩ := h.loaded
  -- The release ELF has no `PT_INTERP`: no interpreter, and `AT_BASE` is zero.
  have static := elf_static read
  let l := layout p input launch ch
  let raw := Boot.initialRsp s
  let a := auxv p launch (bias p ch) l.random l.execfn l.platform
  let leading := [l.arguments.length]++l.argv++[0]++l.envp++[0]
  have argc : l.arguments.length=12 := by
    rw [show l.arguments.length=max 1 input.argv.length from layout_arguments_length ..,h.argv]; decide
  have argc' : l.argv.length=12 := (placeDown_length _ _).trans argc
  have envc : l.envp.length=0 := (placeDown_length _ _).trans (by rw [h.envp]; rfl)
  have pre : leading.length=15 := by simp [leading,argc',envc]
  have len : a.length=21 := rfl
  have noBias : (if p.interpreterHeader.isSome then ch.interpreterBias.getD 0 else 0) = 0 := by
    simp [static]
  have eq : l.table=leading++encoded a++[0,0] := by
    change [l.arguments.length] ++ l.argv ++ [0] ++ l.envp ++ [0] ++
      ((auxv p launch (bias p ch) l.random l.execfn l.platform
        (if p.interpreterHeader.isSome then ch.interpreterBias.getD 0 else 0)).flatMap
          (fun (type, value) => [type, value]) ++ [AT_NULL, 0]) = _
    rw [noBias]
    exact (List.append_assoc leading (encoded a) [0,0]).symm
  have tbl : l.table.length=59 := by rw [eq]; simp [pre,encodedLength,len]
  have full := table_readable_of_load p input launch ch tid s possible load static 0 472
    (by rw [flatMap_word_length]; change _≤l.table.length*8; omega)
  have bounds : raw.toNat+464≤Memory.userLimit := by
    have low := full.1
    change (raw+0).toNat+472≤Memory.userLimit at low
    rw [show raw+0=raw by bv_omega] at low; omega
  have val (j : Nat) (hj : j<44) : memLoad s.external (raw+BitVec.ofNat 64 (8*(15+j))) 64 =
      BitVec.ofNat 64 ((encoded a++[0,0]).getD j 0) := by
    have w := table_word_of_load p input launch ch tid s possible load static (15+j) (by change _<l.table.length; omega)
    change _=BitVec.ofNat 64 (l.table.getD _ 0) at w
    rw [eq,List.append_assoc] at w
    simpa only [←pre,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : leading.length≤leading.length+j),
      Nat.add_sub_cancel_left] using w
  have addr (j k : Nat) (eq : 120+k=8*(15+j)) : auxp raw+BitVec.ofNat 64 k=raw+BitVec.ofNat 64 (8*(15+j)) := by
    change (raw+BitVec.ofNat 64 120)+_ = _
    rw [BitVec.add_assoc,←BitVec.ofNat_add,eq]
  have auxRd := table_readable_of_load p input launch ch tid s possible load static 120 344
    (by rw [flatMap_word_length]; change _≤l.table.length*8; omega)
  obtain ⟨er,ez⟩ := environment_of_load p input launch ch tid s possible load static 0 (Nat.zero_le _)
  rw [h.argv] at er ez
  obtain ⟨ty,ph,num⟩ := header read
  have b := bias_eq_zero (program:=p) (by rw [ty]; decide) ch
  obtain ⟨plain,hdr,pg⟩ := layoutFields p launch (bias p ch) l.random l.execfn l.platform (by rw [b,Nat.add_zero,ph]) num h.ids
  have wl : (words a).length=21 := by simp [words,len]
  refine ⟨words a,bounds,⟨er,(fun i hi => by cases hi),?env⟩,⟨?rd,?pairs,?last⟩,wl,plain,hdr,pg,?rnd⟩
  case rnd =>
    intro e member key
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp member
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using randomAtLaunch possible load static hu key
  case env =>
    have zero := ez.mpr (by rw [h.envp]; rfl)
    change memLoad s.external (envp raw) 64=0 at zero
    simpa using zero
  case rd => rw [wl]; exact auxRd
  case pairs =>
    intro i hi
    have il : i<a.length := by simpa [words] using hi
    have e := encodedAt a i il
    have key : a[i].1≠0 ∧ a[i].1<2^64 := by
      have member := List.getElem_mem il
      change a[i]∈auxv p launch (bias p ch) l.random l.execfn l.platform at member
      simp only [auxv,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> dsimp only <;> decide
    have small : 2*i+1<(encoded a).length := by rw [encodedLength]; omega
    have even := val (2*i) (by omega)
    have odd := val (2*i+1) (by omega)
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega : 2*i<(encoded a).length),
      List.getElem?_append_left small] at even odd
    simp only [List.getD_eq_getElem?_getD] at e
    rw [e.1] at even
    rw [e.2] at odd
    simp only [words,List.getElem_map,BitVec.ofNat_toNat]
    refine ⟨key.1,key.2,(BitVec.ofNat 64 a[i].2).isLt,?_,?_⟩
    · rw [addr (2*i) _ (by omega)]; exact even
    · rw [addr (2*i+1) _ (by omega)]; exact odd
  case last =>
    have n : (encoded a).length=42 := by rw [encodedLength,len]
    have w := val 42 (by decide)
    have endWord : (encoded a++[0,0]).getD 42 0=0 := by
      rw [←n,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
    rw [endWord] at w
    rw [wl,addr 42 _ (by decide)]
    exact w

/-- Prologue stores below the raw process RSP preserve every auxiliary word
    and the empty environment. -/
theorem Tables.afterWrites {m n raw a W} (h : Tables m raw a) (inj : AllInjective m)
    (fr : KeptBytes m n W) (below : ∀ r∈W, r.1.toNat+r.2≤raw.toNat) : Tables n raw a := by
  have range := h.range
  have keep (d : Nat) (small : d+8≤464) :
      memLoad n (raw+BitVec.ofNat 64 d) 64=memLoad m (raw+BitVec.ofNat 64 d) 64 := by
    have pos := toNat_add_ofNat range (show d<464 by omega)
    apply fr.load_disj inj (by change (raw+BitVec.ofNat 64 d).toNat+8≤_; omega)
    intro r hr
    have lb := below r hr
    refine ⟨by omega,Or.inr ?_⟩
    change _≤(raw+BitVec.ofNat 64 d).toNat; omega
  have atAux (d : Nat) (small : 120+d+8≤464) : memLoad n (auxp raw+BitVec.ofNat 64 d) 64=
      memLoad m (auxp raw+BitVec.ofNat 64 d) 64 := by
    change memLoad _ ((raw+BitVec.ofNat 64 120)+_) _=memLoad _ ((raw+BitVec.ofNat 64 120)+_) _
    rw [BitVec.add_assoc,←BitVec.ofNat_add]; exact keep (120+d) small
  have count := h.count
  refine ⟨range,⟨fr.readable h.env.1,(fun _ hi => by cases hi),?_⟩,
    ⟨fr.readable h.vector.1,?_,?_⟩,count,h.plain,h.headers,h.page,fun e he key =>
      ⟨(h.random e he key).1,fr.readable (h.random e he key).2⟩⟩
  · have e := h.env.2.2
    simpa [envp] using (keep 112 (by decide)).trans (by simpa [envp] using e)
  · intro i hi
    obtain ⟨nz,kl,vl,k,v⟩ := h.vector.2.1 i hi
    exact ⟨nz,kl,vl,(atAux _ (by omega)).trans k,(atAux _ (by omega)).trans v⟩
  · exact (atAux _ (by omega)).trans h.vector.2.2

end ProvableZdr.Llama2c.Main.Startup
