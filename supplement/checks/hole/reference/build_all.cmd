@echo off
setlocal
cd /d "%~dp0"
where cl >nul 2>nul
if errorlevel 1 call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul
for %%a in (exact exact10 lift merge six cross) do (
  cl /nologo /std:c++20 /O2 /EHsc /utf-8 /LD %%a.cpp /Fe:%%a.dll
  if errorlevel 1 exit /b 1
)
cl /nologo /std:c++20 /O2 /EHsc /utf-8 certificate.cpp /Fe:certificate.exe
if errorlevel 1 exit /b 1
