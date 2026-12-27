@echo off
setlocal
cd /d "%~dp0"
where cl >nul 2>nul
if errorlevel 1 call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul
cl /nologo /std:c++20 /O2  /EHsc /utf-8 /LD check.cpp /Fe:check.dll




