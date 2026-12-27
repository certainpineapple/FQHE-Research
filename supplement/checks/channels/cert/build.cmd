@echo off
setlocal
cd /d "%~dp0"
where cl >nul 2>nul
if errorlevel 1 call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul
where cl >nul 2>nul
if errorlevel 1 exit /b 1
for %%a in (exact10 upper joint obstruction) do (
  cl /nologo /std:c++20 /O2 /EHsc /utf-8 /LD %%a.cpp /Fe:%%a.dll
  if errorlevel 1 exit /b 1
)
call ref\build_all.cmd
if errorlevel 1 exit /b 1
echo PASS compiled all C++20 libraries
endlocal
