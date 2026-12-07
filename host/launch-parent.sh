#!/usr/bin/env bash
# Operator account: launch the parent instance (classic Nitro Enclaves enabled, AMD, SMT off).
#
#   host/launch-parent.sh [--subnet-id ID] [--security-group-ids ID[,ID...]] [--key-name NAME]
#                          [--instance-type m7a.2xlarge] [--core-count 8] [--enclave-cpus 2]
#                          [--enclave-mem-mib 10752] [--instance-profile NAME]
#                          [--ami AMI_ID | --ssm-parameter NAME] [--root-gib 16]
#                          [--nitro-cli-version VERSION] [--name zdr-gate-parent] [--wait]
#                          [--out-dir DIR] [--region R] [--profile P] [--dry-run]
#
# 1. Looks up the Amazon Linux 2023 x86_64 AMI from the public SSM parameter
#    /aws/service/ami-amazon-linux-latest/al2023-ami-kernel-default-x86_64 (unless --ami).
# 2. Writes DIR/user-data.sh: installs aws-nitro-enclaves-cli (pinned with --nitro-cli-version),
#    writes /etc/nitro_enclaves/allocator.yaml with cpu_count = --enclave-cpus and
#    memory_mib = --enclave-mem-mib, enables nitro-enclaves-allocator.service, and logs to
#    /var/log/zdr-parent-userdata.log.
# 3. aws ec2 run-instances --instance-type m7a.2xlarge --enclave-options Enabled=true
#    --cpu-options CoreCount=8,ThreadsPerCore=1
#    --metadata-options HttpTokens=required,HttpPutResponseHopLimit=1,HttpEndpoint=enabled
#    --user-data file://DIR/user-data.sh ... (and --iam-instance-profile Name=NAME with --instance-profile;
#    the gate needs no AWS API from the parent, so a profile is optional)
#    and prints the instance id. --wait also waits for instance-running and prints the CPU,
#    enclave and metadata options EC2 reports.
# The default --core-count 8 uses all 8 cores of an m7a.2xlarge (enclave 2, parent 6).
# m7a is SMT-off by construction (threads per core is always 1), so ThreadsPerCore=1 restates it.
# Every aws command is printed before it runs; --dry-run prints them (and writes user-data.sh) only.
set -euo pipefail
PROG=launch-parent
DRY_RUN=0
SUBNET='' SGS='' KEY_NAME='' ITYPE=m7a.2xlarge CORES=8 ENCLAVE_CPUS=2 ENCLAVE_MEM=10752 IPROFILE=''
AMI='' SSM_PARAM=/aws/service/ami-amazon-linux-latest/al2023-ami-kernel-default-x86_64 ROOT_GIB=16
NE_VERSION='' NAME=zdr-gate-parent WAIT=0 OUT=./zdr-parent-launch
REGION=${AWS_REGION:-${AWS_DEFAULT_REGION:-}} PROFILE=${AWS_PROFILE:-}
AWS_GLOBAL=()

usage() { sed -n '2,/^set -euo/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; }
die() { printf '%s: error: %s\n' "$PROG" "$*" >&2; exit 1; }
log() { printf '%s: %s\n' "$PROG" "$*" >&2; }
show() {  # print a command as copy-pasteable shell
  local a out=''
  for a in "$@"; do
    if [[ "$a" =~ ^[A-Za-z0-9_./:=@,+%-]+$ ]]; then out+=" $a"; else out+=" '${a//\'/\'\\\'\'}'"; fi
  done
  printf '+%s\n' "$out" >&2
}
aws_run() {
  show aws "${AWS_GLOBAL[@]}" "$@"
  [ "$DRY_RUN" = 1 ] && return 0
  aws "${AWS_GLOBAL[@]}" "$@"
}
need_arg() { if [ $# -lt 2 ] || [ -z "$2" ]; then die "$1 needs a value"; fi; }
is_uint() { [[ "$1" =~ ^[1-9][0-9]*$ ]]; }

while [ $# -gt 0 ]; do
  case "$1" in
    --subnet-id) need_arg "$@"; SUBNET=$2; shift 2 ;;
    --security-group-ids) need_arg "$@"; SGS=$2; shift 2 ;;
    --key-name) need_arg "$@"; KEY_NAME=$2; shift 2 ;;
    --instance-type) need_arg "$@"; ITYPE=$2; shift 2 ;;
    --core-count) need_arg "$@"; CORES=$2; shift 2 ;;
    --enclave-cpus) need_arg "$@"; ENCLAVE_CPUS=$2; shift 2 ;;
    --enclave-mem-mib) need_arg "$@"; ENCLAVE_MEM=$2; shift 2 ;;
    --instance-profile) need_arg "$@"; IPROFILE=$2; shift 2 ;;
    --ami) need_arg "$@"; AMI=$2; shift 2 ;;
    --ssm-parameter) need_arg "$@"; SSM_PARAM=$2; shift 2 ;;
    --root-gib) need_arg "$@"; ROOT_GIB=$2; shift 2 ;;
    --nitro-cli-version) need_arg "$@"; NE_VERSION=$2; shift 2 ;;
    --name) need_arg "$@"; NAME=$2; shift 2 ;;
    --wait) WAIT=1; shift ;;
    --out-dir) need_arg "$@"; OUT=$2; shift 2 ;;
    --region) need_arg "$@"; REGION=$2; shift 2 ;;
    --profile) need_arg "$@"; PROFILE=$2; shift 2 ;;
    --dry-run) DRY_RUN=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; die "unknown argument $1" ;;
  esac
done
for n in CORES ENCLAVE_CPUS ENCLAVE_MEM ROOT_GIB; do
  is_uint "${!n}" || die "$n must be a positive integer, got '${!n}'"
done
[ "$ENCLAVE_CPUS" -lt "$CORES" ] || die "--enclave-cpus ($ENCLAVE_CPUS) must leave the parent at least one core of --core-count ($CORES)"
case "$ITYPE" in
  m7a.*|c7a.*|m8a.*|c8a.*) ;;
  *) die "instance type $ITYPE is not an AMD 7a/8a family" ;;
esac
if [ -n "$AMI" ]; then [[ "$AMI" =~ ^ami-[0-9a-f]{8,17}$ ]] || die "bad AMI id $AMI"; fi
if [ -n "$NE_VERSION" ]; then [[ "$NE_VERSION" =~ ^[0-9][0-9A-Za-z.+~_-]*$ ]] || die "bad --nitro-cli-version $NE_VERSION"; fi
[[ "$NAME" =~ ^[A-Za-z0-9._-]{1,64}$ ]] || die "bad --name $NAME"
[ "$DRY_RUN" = 1 ] || command -v aws >/dev/null || die 'aws CLI not found'
[ -n "$REGION" ] && AWS_GLOBAL+=(--region "$REGION")
[ -n "$PROFILE" ] && AWS_GLOBAL+=(--profile "$PROFILE")
mkdir -p "$OUT"

# 1. AMI.
if [ -z "$AMI" ]; then
  AMI=$(aws_run ssm get-parameter --name "$SSM_PARAM" --query Parameter.Value --output text)
  if [ "$DRY_RUN" = 1 ]; then
    AMI='ami-<from SSM>'
  else
    [[ "$AMI" =~ ^ami-[0-9a-f]{8,17}$ ]] || die "SSM parameter $SSM_PARAM returned '$AMI'"
  fi
fi
log "AMI $AMI"

# 2. User data (runs as root at first boot).
pkg=aws-nitro-enclaves-cli
[ -n "$NE_VERSION" ] && pkg="aws-nitro-enclaves-cli-$NE_VERSION"
cat >"$OUT/user-data.sh" <<EOF
#!/bin/bash
# Generated by host/launch-parent.sh for $NAME.
set -euo pipefail
exec >>/var/log/zdr-parent-userdata.log 2>&1
dnf install -y $pkg jq
usermod -aG ne ec2-user
install -d -m 0755 /etc/nitro_enclaves
cat >/etc/nitro_enclaves/allocator.yaml <<'YAML'
---
# Written by host/launch-parent.sh user data: the enclave pool.
memory_mib: $ENCLAVE_MEM
cpu_count: $ENCLAVE_CPUS
YAML
systemctl enable --now nitro-enclaves-allocator.service
nitro-cli --version
nproc
echo zdr-parent-userdata-done
EOF
log "user data: $OUT/user-data.sh"

# 3. Launch.
args=(ec2 run-instances
  --image-id "$AMI"
  --instance-type "$ITYPE"
  --count 1
  --enclave-options Enabled=true
  --cpu-options "CoreCount=$CORES,ThreadsPerCore=1"
  --metadata-options "HttpTokens=required,HttpPutResponseHopLimit=1,HttpEndpoint=enabled"
  --user-data "file://$OUT/user-data.sh"
  --block-device-mappings "DeviceName=/dev/xvda,Ebs={VolumeSize=$ROOT_GIB,VolumeType=gp3,Encrypted=true,DeleteOnTermination=true}"
  --tag-specifications "ResourceType=instance,Tags=[{Key=Name,Value=$NAME},{Key=zdr,Value=gate-parent}]"
  --query 'Instances[0].InstanceId' --output text)
[ -n "$SUBNET" ] && args+=(--subnet-id "$SUBNET")
if [ -n "$SGS" ]; then
  IFS=, read -r -a sg_list <<<"$SGS"
  args+=(--security-group-ids "${sg_list[@]}")
fi
[ -n "$KEY_NAME" ] && args+=(--key-name "$KEY_NAME")
[ -n "$IPROFILE" ] && args+=(--iam-instance-profile "Name=$IPROFILE")
iid=$(aws_run "${args[@]}")
[ "$DRY_RUN" = 1 ] && iid='i-<new instance id>'
if [ "$DRY_RUN" = 0 ]; then
  [[ "$iid" =~ ^i-[0-9a-f]{8,17}$ ]] || die "run-instances returned '$iid'"
fi
printf '%s\n' "$iid" >"$OUT/instance-id.txt"
log "instance id: $iid"

if [ "$WAIT" = 1 ]; then
  aws_run ec2 wait instance-running --instance-ids "$iid"
  aws_run ec2 describe-instances --instance-ids "$iid" \
    --query 'Reservations[0].Instances[0].{Type:InstanceType,Cpu:CpuOptions,Enclave:EnclaveOptions,Metadata:MetadataOptions,Profile:IamInstanceProfile.Arn}' \
    --output json >"$OUT/describe-instance.json"
  [ "$DRY_RUN" = 1 ] || cat "$OUT/describe-instance.json" >&2
fi
printf '%s\n' "$iid"
