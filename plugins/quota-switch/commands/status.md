---
description: 감시기 설치 상태, 로그인 계정, 등록 세션과 단계, 최근 기록을 보여 준다. 계정별 주간 사용량도 함께 본다.
allowed-tools: Bash(/usr/bin/python3:*)
---
아래 두 명령을 차례로 실행하고 출력 내용을 사용자에게 그대로 전해라. 두 번째 명령은 활성 계정이 아닌 계정마다 짧은 확인 요청(haiku 1회, 약 $0.001)을 보낸다.

```bash
/usr/bin/python3 -I "${CLAUDE_PLUGIN_ROOT}/bin/qs.py" status
/usr/bin/python3 -I "${CLAUDE_PLUGIN_ROOT}/bin/qs.py" usage
```
