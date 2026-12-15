---
description: 1분마다 사용량을 확인하는 감시기(macOS launchd 사용자 에이전트)를 설치하거나 새 버전으로 바꾸고, Orca 의 모든 Claude 계정에 이 플러그인을 설치한다.
allowed-tools: Bash(/usr/bin/python3:*)
---
아래 명령을 그대로 실행하고 출력 내용을 사용자에게 그대로 전해라. 플러그인을 업데이트한 뒤에도 이 명령을 다시 실행해야 감시기가 새 버전으로 바뀐다.

```bash
/usr/bin/python3 -I "${CLAUDE_PLUGIN_ROOT}/bin/qs.py" install
```
