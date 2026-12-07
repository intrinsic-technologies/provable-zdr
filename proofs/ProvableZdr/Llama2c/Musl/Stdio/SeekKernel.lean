import ProvableZdr.Llama2c.Musl.Stdio.Seek
import LinuxUserProofs.VM.ReadFile
import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.Musl.Stdio.Seek
open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- The checkpoint is an ordinary regular tmpfs description. Its current
position and exact file size fit a signed long. -/
structure Description (k : KernelData) where
  table : FileTable
  selected : k.currentFileTable?=some table
  file : FileContext k table
  descriptor : file.descriptor=3
  ordinary : file.openFile.hasFlag OpenFlags.O_PATH=false
  regular : file.metadata.kind=.regular
  tmpfs : file.metadata.fileSystemType=some .tmpfs
  maximum : file.metadata.maxBytes=.known (.exact Spec.Llama2c.maxLfsFileSize)
  size : Nat
  contents : (k.fileSystem.contents.get? file.file).bind FileContents.size?=some size
  sizeBound : size≤Spec.Llama2c.maxLfsFileSize
  offsetBound : file.openFile.offset≤Spec.Llama2c.maxLfsFileSize

def position {k} (d : Description k) (whence : BitVec 64) := if whence=1 then d.file.openFile.offset else d.size

def resulting {k} (d : Description k) (whence : BitVec 64) :=
  if whence=1 then k else k.setOpenFileOffset d.file.entry.openFileId d.file.openFile d.size

private theorem checked {n : Nat} (h : n≤Spec.Llama2c.maxLfsFileSize) :
    Lseek.checkedOffset Spec.Llama2c.maxLfsFileSize n 0=some n := by
  simp [Lseek.checkedOffset, show maxFileOffset = Spec.Llama2c.maxLfsFileSize from rfl, h]

/-- The two release seeks consume no oracle values. SEEK_CUR leaves the
description intact. SEEK_END sets precisely its offset to the known size. -/
theorem seekBody {k} (d : Description k) (args : RawArguments) (fd : args.arg1=3) (offset : args.arg2=0)
    (mode : args.arg3=1 ∨ args.arg3=2) (answers : List Answer) {growths cpu} :
    (Lseek.execute (Lseek.Arguments.decode args)).run ⟨k,answers,[],growths,cpu⟩=
      .ok (BitVec.ofNat 64 (position d args.arg3),⟨resulting d args.arg3,answers,[],growths,cpu⟩) := by
  let f := d.file
  have found := descriptorContext_run k d.table f.descriptor f.entry f.openFile ⟨k,answers,[],growths,cpu⟩
    f.descriptorPresent f.openFilePresent
  have num : (args.arg1.setWidth 32).toNat=f.descriptor := by rw [fd,d.descriptor]; rfl
  have file := fileContext_selected f
  have route : FileOperations.llseekRoute f.toDescriptorContext=.file := by
    simp only [FileOperations.llseekRoute,f.targetIsFile]
  have ok : gapOnDeviceNodeOrDevtmpfsFile "lseek" f.metadata=pure () := by
    simp only [gapOnDeviceNodeOrDevtmpfsFile,reachesDevtmpfsFile,show f.metadata.kind=.regular from d.regular,
      show f.metadata.fileSystemType=some .tmpfs from d.tmpfs]; rfl
  have high := checked d.sizeBound
  simp only [Lseek.execute,Lseek.Arguments.decode,getFileTable,StateT.run_bind,StateT.run_get,pure_bind,
    d.selected,StateT.run_pure,num,found,route,file,ok,offset]
  dsimp only [f]
  rcases mode with m|m
  · rw [m]
    simp only [d.ordinary,d.regular,position,resulting,↓reduceIte]
    rfl
  · rw [m]
    have width : (2 : BitVec 64)≠1 := by decide
    simp only [d.ordinary,d.regular,d.maximum, Recorded.require, Recorded.requireExcept, Recorded.known, liftRequire, StateT.run_bind, StateT.run_pure, pure_bind, d.contents,position,resulting,width,↓reduceIte]
    change (match Lseek.checkedOffset Spec.Llama2c.maxLfsFileSize d.size 0 with
      | none => applyEffect (.returning Errno.EINVAL.result k)
      | some n => if Spec.Llama2c.maxLfsFileSize<n then throw (Stop.gap "the lseek offset is between the file's block-mapped and extent-mapped limits") else
          applyEffect (.returning (BitVec.ofNat 64 n) (k.setOpenFileOffset f.entry.openFileId f.openFile n)) : SysM (BitVec 64)).run _=_
    simp only [high,Nat.not_lt_of_ge d.sizeBound,↓reduceIte]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Seek
