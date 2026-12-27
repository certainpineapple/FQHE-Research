@echo off
setlocal
cd /d "%~dp0"
if not defined VSCMD_VER call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul
if errorlevel 1 exit /b 1
for %%a in (exact10 upper) do (
  cl /nologo /std:c++20 /O2 /EHsc /utf-8 /LD %%a.cpp /Fe:%%a.dll
  if errorlevel 1 exit /b 1
)
endlocal
