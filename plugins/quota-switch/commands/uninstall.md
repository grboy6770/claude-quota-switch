---
description: 모든 Claude 계정에서 이 플러그인을 지우고 감시기를 내린다. --purge 를 주면 등록 목록·기록·설정까지 지운다.
argument-hint: "[--purge]"
allowed-tools: Bash(/usr/bin/python3:*)
---
아래 명령을 그대로 실행하고 출력 내용을 사용자에게 그대로 전해라.

```bash
/usr/bin/python3 -I "${CLAUDE_PLUGIN_ROOT}/bin/qs.py" uninstall $ARGUMENTS
```
