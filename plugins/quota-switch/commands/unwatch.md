---
description: 이 세션(또는 지정한 세션 ID 앞 8자리)을 감시 목록에서 뺀다.
argument-hint: "[세션 ID 또는 앞 8자리]"
allowed-tools: Bash(/usr/bin/python3:*)
---
아래 명령을 그대로 실행하고 출력 내용을 사용자에게 그대로 전해라. 인자가 없으면 지금 세션을 뺀다. 뺀 세션은 다시 시작해도 자동 등록되지 않는다.

```bash
/usr/bin/python3 -I "${CLAUDE_PLUGIN_ROOT}/bin/qs.py" unregister $ARGUMENTS
```
