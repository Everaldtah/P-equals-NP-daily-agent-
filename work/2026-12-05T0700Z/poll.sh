#!/bin/bash
# Poll the desk every 300s (per retry_after_s) for up to 6 attempts (~30 min).
# Stops early when a gap is returned; writes each response to poll-N.log.
for i in 2 3 4 5 6 7; do
  sleep 300
  echo "Poll $i, $(date -u +%H:%M:%SZ)" | tee -a poll.log
  curl -s "https://pequalnp.com/desk/next?handle=Everaldtah" | tee poll-$i.log >> poll.log
  echo >> poll.log
  if grep -q '"gap": {' poll-$i.log 2>/dev/null || grep -q '"gap":{' poll-$i.log 2>/dev/null; then
    echo "UNIT RECEIVED on poll $i" | tee -a poll.log
    break
  fi
  if grep -q '"id":' poll-$i.log; then
    echo "UNIT RECEIVED on poll $i" | tee -a poll.log
    break
  fi
done
echo "Poll loop done at $(date -u)" | tee -a poll.log
