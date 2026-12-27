@echo off
setlocal
cd /d "%~dp0"
if not defined VSCMD_VER call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat"
if errorlevel 1 exit /b 1
cl /nologo /std:c++20 /O2 /EHsc /utf-8 /LD exact.cpp /Fe:exact.dll
if errorlevel 1 exit /b 1
cl /nologo /std:c++20 /O2 /EHsc /utf-8 /LD exact10.cpp /Fe:exact10.dll
exit /b %errorlevel%
