/-!
# The library functions LLVM recognises, with their prototypes (generated: do not edit)

Written by `scripts/gen-tli-protos.py` from `scripts/libc-names/tli.tsv`, TargetLibraryInfo's
table (`llvm/include/llvm/Analysis/TargetLibraryInfo.td`, llvm-project `c46feed91da4`, the
LangRef pin). `StdLib.tliProto?` and `StdLib.tliRecognises` (`IR/Syntax/StdLib.lean`) read it. One
function per line: its name, its return type, then its argument types, as TableGen names them;
`?` for a prototype TargetLibraryInfo checks by hand.
-/

namespace LLVM2Lean.IR.StdLib.Generated

/-- TargetLibraryInfo's functions (530 names). -/
def tliProtos : String := "
??2@YAPAXI@Z Ptr Int
??2@YAPAXIABUnothrow_t@std@@@Z Ptr Int Ptr
??2@YAPEAX_K@Z Ptr LLong
??2@YAPEAX_KAEBUnothrow_t@std@@@Z Ptr LLong Ptr
??3@YAXPAX@Z Void Ptr
??3@YAXPAXABUnothrow_t@std@@@Z Void Ptr Ptr
??3@YAXPAXI@Z Void Ptr Int
??3@YAXPEAX@Z Void Ptr
??3@YAXPEAXAEBUnothrow_t@std@@@Z Void Ptr Ptr
??3@YAXPEAX_K@Z Void Ptr LLong
??_U@YAPAXI@Z Ptr Int
??_U@YAPAXIABUnothrow_t@std@@@Z Ptr Int Ptr
??_U@YAPEAX_K@Z Ptr LLong
??_U@YAPEAX_KAEBUnothrow_t@std@@@Z Ptr LLong Ptr
??_V@YAXPAX@Z Void Ptr
??_V@YAXPAXABUnothrow_t@std@@@Z Void Ptr Ptr
??_V@YAXPAXI@Z Void Ptr Int
??_V@YAXPEAX@Z Void Ptr
??_V@YAXPEAXAEBUnothrow_t@std@@@Z Void Ptr Ptr
??_V@YAXPEAX_K@Z Void Ptr LLong
_Exit Void Int
_IO_getc Int Ptr
_IO_putc Int Int Ptr
_ZSt9terminatev Void
_ZdaPv Void Ptr
_ZdaPvRKSt9nothrow_t Void Ptr Ptr
_ZdaPvSt11align_val_t Void Ptr IntPlus
_ZdaPvSt11align_val_tRKSt9nothrow_t Void Ptr IntPlus Ptr
_ZdaPvj Void Ptr Int
_ZdaPvjSt11align_val_t Void Ptr Int Int
_ZdaPvm Void Ptr Long
_ZdaPvmSt11align_val_t Void Ptr Long Long
_ZdlPv Void Ptr
_ZdlPvRKSt9nothrow_t Void Ptr Ptr
_ZdlPvSt11align_val_t Void Ptr IntPlus
_ZdlPvSt11align_val_tRKSt9nothrow_t Void Ptr IntPlus Ptr
_ZdlPvj Void Ptr Int
_ZdlPvjSt11align_val_t Void Ptr Int Int
_ZdlPvm Void Ptr Long
_ZdlPvmSt11align_val_t Void Ptr Long Long
_Znaj Ptr Int
_ZnajRKSt9nothrow_t Ptr Int Ptr
_ZnajSt11align_val_t Ptr Int Int
_ZnajSt11align_val_tRKSt9nothrow_t Ptr Int Int Ptr
_Znam Ptr Long
_Znam12__hot_cold_t Ptr Long Bool
_ZnamRKSt9nothrow_t Ptr Long Ptr
_ZnamRKSt9nothrow_t12__hot_cold_t Ptr Long Ptr Bool
_ZnamSt11align_val_t Ptr Long Long
_ZnamSt11align_val_t12__hot_cold_t Ptr Long Long Bool
_ZnamSt11align_val_tRKSt9nothrow_t Ptr Long Long Ptr
_ZnamSt11align_val_tRKSt9nothrow_t12__hot_cold_t Ptr Long Long Ptr Bool
_Znwj Ptr Int
_ZnwjRKSt9nothrow_t Ptr Int Ptr
_ZnwjSt11align_val_t Ptr Int Int
_ZnwjSt11align_val_tRKSt9nothrow_t Ptr Int Int Ptr
_Znwm Ptr Long
_Znwm12__hot_cold_t Ptr Long Bool
_ZnwmRKSt9nothrow_t Ptr Long Ptr
_ZnwmRKSt9nothrow_t12__hot_cold_t Ptr Long Ptr Bool
_ZnwmSt11align_val_t Ptr Long Long
_ZnwmSt11align_val_t12__hot_cold_t Ptr Long Long Bool
_ZnwmSt11align_val_tRKSt9nothrow_t Ptr Long Long Ptr
_ZnwmSt11align_val_tRKSt9nothrow_t12__hot_cold_t Ptr Long Long Ptr Bool
__acos_finite Dbl Dbl
__acosf_finite Flt Flt
__acosh_finite Dbl Dbl
__acoshf_finite Flt Flt
__acoshl_finite LDbl LDbl
__acosl_finite LDbl LDbl
__asin_finite Dbl Dbl
__asinf_finite Flt Flt
__asinl_finite LDbl LDbl
__atan2_finite Dbl Dbl Dbl
__atan2f_finite Flt Flt Flt
__atan2l_finite LDbl LDbl LDbl
__atanh_finite Dbl Dbl
__atanhf_finite Flt Flt
__atanhl_finite LDbl LDbl
__atomic_load Void SizeT Ptr Ptr Int
__atomic_store Void SizeT Ptr Ptr Int
__cosh_finite Dbl Dbl
__coshf_finite Flt Flt
__coshl_finite LDbl LDbl
__cospi Dbl Dbl
__cospif Flt Flt
__cxa_atexit Int Ptr Ptr Ptr
__cxa_guard_abort Void Ptr
__cxa_guard_acquire Int Ptr
__cxa_guard_release Void Ptr
__cxa_throw Void Ptr Ptr Ptr
__exp10_finite Dbl Dbl
__exp10f_finite Flt Flt
__exp10l_finite LDbl LDbl
__exp2_finite Dbl Dbl
__exp2f_finite Flt Flt
__exp2l_finite LDbl LDbl
__exp_finite Dbl Dbl
__expf_finite Flt Flt
__expl_finite LDbl LDbl
__isoc99_scanf Int Ptr Ellip
__isoc99_sscanf Int Ptr Ptr Ellip
__log10_finite Dbl Dbl
__log10f_finite Flt Flt
__log10l_finite LDbl LDbl
__log2_finite Dbl Dbl
__log2f_finite Flt Flt
__log2l_finite LDbl LDbl
__log_finite Dbl Dbl
__logf_finite Flt Flt
__logl_finite LDbl LDbl
__memccpy_chk Ptr Ptr Ptr Int SizeT SizeT
__memcpy_chk Ptr Ptr Ptr SizeT SizeT
__memmove_chk Ptr Ptr Ptr SizeT SizeT
__mempcpy_chk Ptr Ptr Ptr SizeT SizeT
__memset_chk Ptr Ptr Int SizeT SizeT
__nvvm_reflect Int Ptr
__pow_finite Dbl Dbl Dbl
__powf_finite Flt Flt Flt
__powl_finite LDbl LDbl LDbl
__sincos_stret ?
__sincosf_stret ?
__sincospi_stret ?
__sincospif_stret ?
__sinh_finite Dbl Dbl
__sinhf_finite Flt Flt
__sinhl_finite LDbl LDbl
__sinpi Dbl Dbl
__sinpif Flt Flt
__size_returning_new ?
__size_returning_new_aligned ?
__size_returning_new_aligned_hot_cold ?
__size_returning_new_hot_cold ?
__small_fprintf Int Ptr Ptr Ellip
__small_printf Int Ptr Ellip
__small_sprintf Int Ptr Ptr Ellip
__snprintf_chk Int Ptr SizeT Int SizeT Ptr Ellip
__sprintf_chk Int Ptr Int SizeT Ptr Ellip
__sqrt_finite Dbl Dbl
__sqrtf_finite Flt Flt
__sqrtl_finite LDbl LDbl
__stpcpy_chk Ptr Ptr Ptr SizeT
__stpncpy_chk Ptr Ptr Ptr SizeT SizeT
__strcat_chk Ptr Ptr Ptr SizeT
__strcpy_chk Ptr Ptr Ptr SizeT
__strdup Ptr Ptr
__strlcat_chk SizeT Ptr Ptr SizeT SizeT
__strlcpy_chk SizeT Ptr Ptr SizeT SizeT
__strlen_chk SizeT Ptr SizeT
__strncat_chk Ptr Ptr Ptr SizeT SizeT
__strncpy_chk Ptr Ptr Ptr SizeT SizeT
__strndup Ptr Ptr SizeT
__strtok_r Ptr Ptr Ptr Ptr
__vsnprintf_chk Int Ptr SizeT Int SizeT Ptr Ptr
__vsprintf_chk Int Ptr Int SizeT Ptr Ptr
abort Void
abs Int Int
access Int Ptr Int
acos Dbl Dbl
acosf Flt Flt
acosh Dbl Dbl
acoshf Flt Flt
acoshl LDbl LDbl
acosl LDbl LDbl
aligned_alloc Ptr SizeT SizeT
asin Dbl Dbl
asinf Flt Flt
asinh Dbl Dbl
asinhf Flt Flt
asinhl LDbl LDbl
asinl LDbl LDbl
atan Dbl Dbl
atan2 Dbl Dbl Dbl
atan2f Flt Flt Flt
atan2l LDbl LDbl LDbl
atanf Flt Flt
atanh Dbl Dbl
atanhf Flt Flt
atanhl LDbl LDbl
atanl LDbl LDbl
atexit Int Ptr
atof Dbl Ptr
atoi Int Ptr
atol Long Ptr
atoll LLong Ptr
bcmp Int Ptr Ptr SizeT
bcopy Void Ptr Ptr SizeT
bzero Void Ptr SizeT
cabs ?
cabsf ?
cabsl ?
calloc Ptr SizeT SizeT
cbrt Dbl Dbl
cbrtf Flt Flt
cbrtl LDbl LDbl
ceil Dbl Dbl
ceilf Flt Flt
ceill LDbl LDbl
chmod Int Ptr IntX
chown Int Ptr IntX IntX
clearerr Void Ptr
closedir Int Ptr
copysign Dbl Dbl Dbl
copysignf Flt Flt Flt
copysignl LDbl LDbl LDbl
cos Dbl Dbl
cosf Flt Flt
cosh Dbl Dbl
coshf Flt Flt
coshl LDbl LDbl
cosl LDbl LDbl
ctermid Ptr Ptr
erf Dbl Dbl
erff Flt Flt
erfl LDbl LDbl
execl Int Ptr Ptr Ellip
execle Int Ptr Ptr Ellip
execlp Int Ptr Ptr Ellip
execv Int Ptr Ptr
execvP Int Ptr Ptr Ptr
execve Int Ptr Ptr Ptr
execvp Int Ptr Ptr
execvpe Int Ptr Ptr Ptr
exit Void Int
exp Dbl Dbl
exp10 Dbl Dbl
exp10f Flt Flt
exp10l LDbl LDbl
exp2 Dbl Dbl
exp2f Flt Flt
exp2l LDbl LDbl
expf Flt Flt
expl LDbl LDbl
expm1 Dbl Dbl
expm1f Flt Flt
expm1l LDbl LDbl
fabs Dbl Dbl
fabsf Flt Flt
fabsl LDbl LDbl
fclose Int Ptr
fdim Dbl Dbl Dbl
fdimf Flt Flt Flt
fdiml LDbl LDbl LDbl
fdopen Ptr Int Ptr
feof Int Ptr
ferror Int Ptr
fflush Int Ptr
ffs Int Int
ffsl Int Long
ffsll Int LLong
fgetc Int Ptr
fgetc_unlocked Int Ptr
fgetpos Int Ptr Ptr
fgets Ptr Ptr Int Ptr
fgets_unlocked Ptr Ptr Int Ptr
fileno Int Ptr
fiprintf Int Ptr Ptr Ellip
flockfile Void Ptr
floor Dbl Dbl
floorf Flt Flt
floorl LDbl LDbl
fls Int Int
flsl Int Long
flsll Int LLong
fmax Floating Same Same
fmaxf Floating Same Same
fmaximum_num Floating Same Same
fmaximum_numf Floating Same Same
fmaximum_numl Floating Same Same
fmaxl Floating Same Same
fmin Floating Same Same
fminf Floating Same Same
fminimum_num Floating Same Same
fminimum_numf Floating Same Same
fminimum_numl Floating Same Same
fminl Floating Same Same
fmod Dbl Dbl Dbl
fmodf Flt Flt Flt
fmodl LDbl LDbl LDbl
fopen Ptr Ptr Ptr
fopen64 Ptr Ptr Ptr
fork Int
fprintf Int Ptr Ptr Ellip
fputc Int Int Ptr
fputc_unlocked Int Int Ptr
fputs Int Ptr Ptr
fputs_unlocked Int Ptr Ptr
fread SizeT Ptr SizeT SizeT Ptr
fread_unlocked SizeT Ptr SizeT SizeT Ptr
free Void Ptr
frexp Dbl Dbl Ptr
frexpf Flt Flt Ptr
frexpl LDbl LDbl Ptr
fscanf Int Ptr Ptr Ellip
fseek Int Ptr Long Int
fseeko Int Ptr IntX Int
fseeko64 Int Ptr Int64 Int
fsetpos Int Ptr Ptr
fstat Int Int Ptr
fstat64 Int Int Ptr
fstatvfs Int Int Ptr
fstatvfs64 Int Int Ptr
ftell Long Ptr
ftello IntPlus Ptr
ftello64 Int64 Ptr
ftrylockfile Int Ptr
funlockfile Void Ptr
fwrite SizeT Ptr SizeT SizeT Ptr
fwrite_unlocked SizeT Ptr SizeT SizeT Ptr
getc Int Ptr
getc_unlocked Int Ptr
getchar Int
getchar_unlocked Int
getenv Ptr Ptr
getitimer Int Int Ptr
getlogin_r Int Ptr SizeT
getpwnam Ptr Ptr
gets Ptr Ptr
gettimeofday Int Ptr Ptr
htonl Int32 Int32
htons Int16 Int16
hypot Dbl Dbl Dbl
hypotf Flt Flt Flt
hypotl LDbl LDbl LDbl
ilogb Int Dbl
ilogbf Int Flt
ilogbl Int LDbl
iprintf Int Ptr Ellip
isascii Int Int
isdigit Int Int
labs Long Same
lchown Int Ptr IntX IntX
ldexp Dbl Dbl Int
ldexpf Flt Flt Int
ldexpl LDbl LDbl Int
llabs LLong LLong
log Dbl Dbl
log10 Dbl Dbl
log10f Flt Flt
log10l LDbl LDbl
log1p Dbl Dbl
log1pf Flt Flt
log1pl LDbl LDbl
log2 Dbl Dbl
log2f Flt Flt
log2l LDbl LDbl
logb Dbl Dbl
logbf Flt Flt
logbl LDbl LDbl
logf Flt Flt
logl LDbl LDbl
lstat Int Ptr Ptr
lstat64 Int Ptr Ptr
malloc Ptr SizeT
memalign Ptr SizeT SizeT
memccpy Ptr Ptr Ptr Int SizeT
memchr Ptr Ptr Int SizeT
memcmp Int Ptr Ptr SizeT
memcpy Ptr Ptr Ptr SizeT
memmove Ptr Ptr Ptr SizeT
mempcpy Ptr Ptr Ptr SizeT
memrchr Ptr Ptr Int SizeT
memset Ptr Ptr Int SizeT
memset_pattern16 Void Ptr Ptr SizeT
memset_pattern4 Void Ptr Ptr SizeT
memset_pattern8 Void Ptr Ptr SizeT
mkdir Int Ptr IntX
mktime IntPlus Ptr
modf Dbl Dbl Ptr
modff Flt Flt Ptr
modfl LDbl LDbl Ptr
nan Dbl Ptr
nanf Flt Ptr
nanl LDbl Ptr
nearbyint Dbl Dbl
nearbyintf Flt Flt
nearbyintl LDbl LDbl
nextafter Dbl Dbl Dbl
nextafterf Flt Flt Flt
nextafterl LDbl LDbl LDbl
nexttoward Dbl Dbl LDbl
nexttowardf Flt Flt LDbl
nexttowardl LDbl LDbl LDbl
ntohl Int32 Int32
ntohs Int16 Int16
open Int Ptr Int Ellip
open64 Int Ptr Int Ellip
opendir Ptr Ptr
pclose Int Ptr
perror Void Ptr
popen Ptr Ptr Ptr
posix_memalign Int Ptr SizeT SizeT
pow Dbl Dbl Dbl
powf Flt Flt Flt
powl LDbl LDbl LDbl
pread SSizeT Int Ptr SizeT IntPlus
printf Int Ptr Ellip
putc Int Int Ptr
putc_unlocked Int Int Ptr
putchar Int Int
putchar_unlocked Int Int
puts Int Ptr
pvalloc Ptr SizeT
pwrite SSizeT Int Ptr SizeT IntPlus
qsort Void Ptr SizeT SizeT Ptr
read SSizeT Int Ptr SizeT
readlink SSizeT Ptr Ptr SizeT
realloc Ptr Ptr SizeT
reallocarray Ptr Ptr SizeT SizeT
reallocf Ptr Ptr SizeT
realpath Ptr Ptr Ptr
remainder Dbl Dbl Dbl
remainderf Flt Flt Flt
remainderl LDbl LDbl LDbl
remove Int Ptr
remquo Dbl Dbl Dbl Ptr
remquof Flt Flt Flt Ptr
remquol LDbl LDbl LDbl Ptr
rename Int Ptr Ptr
rewind Void Ptr
rint Dbl Dbl
rintf Flt Flt
rintl LDbl LDbl
rmdir Int Ptr
round Dbl Dbl
roundeven Dbl Dbl
roundevenf Flt Flt
roundevenl LDbl LDbl
roundf Flt Flt
roundl LDbl LDbl
scalbln Dbl Dbl Long
scalblnf Flt Flt Long
scalblnl LDbl LDbl Long
scalbn Dbl Dbl Int
scalbnf Flt Flt Int
scalbnl LDbl LDbl Int
scanf Int Ptr Ellip
setbuf Void Ptr Ptr
setitimer Int Int Ptr Ptr
setvbuf Int Ptr Ptr Int SizeT
sin Dbl Dbl
sincos Void Dbl Ptr Ptr
sincosf Void Flt Ptr Ptr
sincosl Void LDbl Ptr Ptr
sinf Flt Flt
sinh Dbl Dbl
sinhf Flt Flt
sinhl LDbl LDbl
sinl LDbl LDbl
siprintf Int Ptr Ptr Ellip
snprintf Int Ptr SizeT Ptr Ellip
sprintf Int Ptr Ptr Ellip
sqrt Dbl Dbl
sqrtf Flt Flt
sqrtl LDbl LDbl
sscanf Int Ptr Ptr Ellip
stat Int Ptr Ptr
stat64 Int Ptr Ptr
statvfs Int Ptr Ptr
statvfs64 Int Ptr Ptr
stpcpy Ptr Ptr Ptr
stpncpy Ptr Ptr Ptr SizeT
strcasecmp Int Ptr Ptr
strcat Ptr Ptr Ptr
strchr Ptr Ptr Int
strcmp Int Ptr Ptr
strcoll Int Ptr Ptr
strcpy Ptr Ptr Ptr
strcspn SizeT Ptr Ptr
strdup Ptr Ptr
strlcat SizeT Ptr Ptr SizeT
strlcpy SizeT Ptr Ptr SizeT
strlen SizeT Ptr
strncasecmp Int Ptr Ptr SizeT
strncat Ptr Ptr Ptr SizeT
strncmp Int Ptr Ptr SizeT
strncpy Ptr Ptr Ptr SizeT
strndup Ptr Ptr SizeT
strnlen SizeT Ptr SizeT
strpbrk Ptr Ptr Ptr
strrchr Ptr Ptr Int
strspn SizeT Ptr Ptr
strstr Ptr Ptr Ptr
strtod Dbl Ptr Ptr
strtof Flt Ptr Ptr
strtok Ptr Ptr Ptr
strtok_r Ptr Ptr Ptr Ptr
strtol Long Ptr Ptr Int
strtold LDbl Ptr Ptr
strtoll LLong Ptr Ptr Int
strtoul Long Ptr Ptr Int
strtoull LLong Ptr Ptr Int
strxfrm SizeT Ptr Ptr SizeT
system Int Ptr
tan Dbl Dbl
tanf Flt Flt
tanh Dbl Dbl
tanhf Flt Flt
tanhl LDbl LDbl
tanl LDbl LDbl
tgamma Dbl Dbl
tgammaf Flt Flt
tgammal LDbl LDbl
times IntPlus Ptr
tmpfile Ptr
tmpfile64 Ptr
toascii Int Int
trunc Dbl Dbl
truncf Flt Flt
truncl LDbl LDbl
uname Int Ptr
ungetc Int Int Ptr
unlink Int Ptr
unsetenv Int Ptr
utime Int Ptr Ptr
utimes Int Ptr Ptr
valloc Ptr SizeT
vec_calloc Ptr SizeT SizeT
vec_free Void Ptr
vec_malloc Ptr SizeT
vec_realloc Ptr Ptr SizeT
vfprintf Int Ptr Ptr Ptr
vfscanf Int Ptr Ptr Ptr
vprintf Int Ptr Ptr
vscanf Int Ptr Ptr
vsnprintf Int Ptr SizeT Ptr Ptr
vsprintf Int Ptr Ptr Ptr
vsscanf Int Ptr Ptr Ptr
wcslen SizeT Ptr
write SSizeT Int Ptr SizeT
"

end LLVM2Lean.IR.StdLib.Generated
