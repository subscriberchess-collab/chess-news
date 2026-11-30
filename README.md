# CCW ChessWire

1. Double-click `CCW-ChessWire.code-workspace` to open the project in VS Code.
2. Create and activate the virtual environment:
   ```powershell
   python -m venv .venv
   .\.venv\Scripts\Activate.ps1
   pip install -e .
   ```
3. Verify offline tests and previews:
   ```powershell
   python ccw_chesswire.py --self-test
   python ccw_chesswire.py --preview
   ```
4. Copy `.env.example` to `.env`, set `TELEGRAM_BOT_TOKEN`, `TELEGRAM_CHANNEL_ID`, and `OWNER_TELEGRAM_IDS`, then run:
   ```powershell
   python ccw_chesswire.py
   ```
