---
description: 이 세션을 감시 목록에 등록한다. 주간 사용량이 기준에 닿으면 쉬는 순간 다른 계정으로 옮겨 이어서 진행한다.
allowed-tools: Bash(/usr/bin/python3:*)
---
아래 명령을 그대로 실행하고 출력 내용을 사용자에게 그대로 전해라.

```bash
/usr/bin/python3 -I "${CLAUDE_PLUGIN_ROOT}/bin/qs.py" register
```

등록이 성공하면 이 세션에서 할 일:
- 큰 작업을 하는 동안 작업 상태 메모(무엇을 끝냈고 다음에 무엇을 할지)를 파일로 계속 최신 상태로 둔다.
- 전환되면 `[claude-quota-switch 자동 메시지 · 사람이 쓴 말이 아님]` 으로 시작하는 메시지가 온다. 그 메시지를 받으면 상태 메모를 읽고 하던 작업을 이어서 한다.
