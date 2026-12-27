@echo off
setlocal
where cl >nul 2>nul
if errorlevel 1 call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul
cl /nologo /std:c++20 /O2 /EHsc /utf-8 /LD spin.cpp /Fe:spin.dll
if errorlevel 1 exit /b 1
cl /nologo /std:c++20 /O2 /EHsc /utf-8 /LD jets.cpp /Fe:jets.dll
if errorlevel 1 exit /b 1
cl /nologo /std:c++20 /O2 /EHsc /utf-8 /LD jets6.cpp /Fe:jets6.dll
if errorlevel 1 exit /b 1
