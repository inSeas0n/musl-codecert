/* Thin compatibility shim to compile unmodified musl v1.2.6 multibyte & iconv C11 units
 * cleanly under WSL2 glibc/gcc ASan+UBSan without symbol collisions or editing third_party/musl. */
#ifndef MUSL_CODECERT_COMPAT_SHIM_H
#define MUSL_CODECERT_COMPAT_SHIM_H

#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

#ifndef hidden
#define hidden __attribute__((__visibility__("hidden")))
#endif

#ifndef weak_alias
#define weak_alias(old, new) extern __typeof(old) new __attribute__((__weak__, __alias__(#old)))
#endif

/* Prevent musl's internal locale_impl.h from pulling pthread_impl.h/libc.h. */
#define _LOCALE_IMPL_H
typedef int musl_fake_locale_t;
#define locale_t musl_fake_locale_t
static musl_fake_locale_t musl_shim_current_locale __attribute__((__unused__)) = 1;
#define UTF8_LOCALE ((musl_fake_locale_t)1)
#define CURRENT_LOCALE (musl_shim_current_locale)
#define CURRENT_UTF8 (1)

#undef MB_CUR_MAX
#define MB_CUR_MAX 4

/* Provide musl's iconv_t without conflicting with glibc <iconv.h>. */
#define _ICONV_H
typedef void *musl_iconv_t;
#define iconv_t musl_iconv_t

/* Namespace musl symbols so they never collide with glibc / ASan runtime. */
#define __fsmu8 musl_fsmu8
#define mbrtowc musl_mbrtowc
#define mbtowc musl_mbtowc
#define wcrtomb musl_wcrtomb
#define wctomb musl_wctomb
#define wcsnrtombs musl_wcsnrtombs
#define iconv_open musl_iconv_open
#define iconv musl_iconv
#define iconv_close musl_iconv_close

extern size_t musl_mbrtowc(wchar_t *restrict wc, const char *restrict src, size_t n, mbstate_t *restrict st);
extern int musl_mbtowc(wchar_t *restrict wc, const char *restrict src, size_t n);
extern size_t musl_wcrtomb(char *restrict s, wchar_t wc, mbstate_t *restrict st);
extern int musl_wctomb(char *s, wchar_t wc);
extern size_t musl_wcsnrtombs(char *restrict dst, const wchar_t **restrict wcs, size_t wn, size_t n, mbstate_t *restrict st);
extern musl_iconv_t musl_iconv_open(const char *to, const char *from);
extern size_t musl_iconv(musl_iconv_t cd, char **restrict in, size_t *restrict inb, char **restrict out, size_t *restrict outb);

#endif
