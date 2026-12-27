@echo off
setlocal
cd /d "%~dp0"
cl /nologo /W4 /TC /std:c11 /O2 /MT /LD core.c /Fe:retail.dll || exit /b 1
python test_studio.py || exit /b 1
python -m PyInstaller --noconfirm --clean --onefile --name %1Studio --add-binary "retail.dll:." --add-data "index.html:." --add-data "style.css:." --add-data "app.js:." app.py || exit /b 1
python smoke.py "dist\%1Studio.exe" || exit /b 1
