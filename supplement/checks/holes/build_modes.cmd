@echo off
setlocal
set TMP=%CD%
set TEMP=%CD%
call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul || exit /b 1
cl /nologo /std:c++20 /O2 /EHsc /utf-8 /arch:AVX2 modes.cpp /Fe:modes.exe
endlocal

