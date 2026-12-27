@echo off
setlocal
call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >NUL
if errorlevel 1 exit /b 1
cl.exe /nologo /arch:AVX2 /fp:precise /O2 /LD rank.cpp /link /OUT:rank.dll
exit /b %errorlevel%
