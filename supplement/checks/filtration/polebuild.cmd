@echo off
setlocal
call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >NUL
if errorlevel 1 exit /b 1
cl.exe /nologo /std:c++17 /EHsc /O2 /DPOLE /LD north.cpp /Fopole.obj /link /OUT:pole.dll
exit /b %errorlevel%
