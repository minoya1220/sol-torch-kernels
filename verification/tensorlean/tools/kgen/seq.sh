#!/bin/bash
# usage: seq.sh logfile target...
cd /root/ext/tlA/sol && source ~/env.sh
log=$1; shift
for t in "$@"; do s=$(date +%s); timeout 3000 lake build $t > /tmp/gk/b_${t##*.}.log 2>&1; rc=$?; echo "$t rc=$rc $(( $(date +%s)-s ))s" >> $log; [ $rc -ne 0 ] && break; done
echo DONE >> $log
