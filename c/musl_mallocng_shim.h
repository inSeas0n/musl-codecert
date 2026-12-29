/* Thin glue override to compile unmodified musl v1.2.6 mallocng (meta.h, malloc.c, free.c)
 * cleanly under WSL2 gcc ASan+UBSan on real Linux mmap pages without colliding with glibc malloc. */
#ifndef MUSL_CODECERT_MALLOCNG_SHIM_H
#define MUSL_CODECERT_MALLOCNG_SHIM_H

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include <errno.h>
#include <limits.h>
#include <setjmp.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

/* Suppress upstream glue.h while preserving 100% of meta.h, malloc.c, and free.c verbatim. */
#define MALLOC_GLUE_H

#define size_classes musl_ng_size_classes
#define ctx musl_ng_context
#define alloc_meta musl_ng_alloc_meta
#define is_allzero musl_ng_is_allzero
#define dump_heap musl_ng_dump_heap

#define malloc musl_ng_malloc
#define realloc musl_ng_realloc
#define free musl_ng_free

#define USE_MADV_FREE 0
#define PAGESIZE 4096
#define MT 0
#define RDLOCK_IS_EXCLUSIVE 1

extern volatile int musl_ng_trap_active;
extern jmp_buf musl_ng_trap_jmp;

static inline void musl_ng_crash_handler(void)
{
	if (musl_ng_trap_active) {
		longjmp(musl_ng_trap_jmp, 1);
	}
	abort();
}

#define a_crash() musl_ng_crash_handler()
#undef assert
#define assert(x) do { if (!(x)) a_crash(); } while (0)

/* Force mallocng to use real Linux mmap() instead of touching glibc/ASan brk(). */
static inline uintptr_t musl_ng_fake_brk(uintptr_t p)
{
	(void)p;
	return (uintptr_t)-1;
}
#define brk(p) musl_ng_fake_brk((uintptr_t)(p))

static inline int musl_ng_cas(volatile int *p, int t, int s)
{
	return __sync_val_compare_and_swap(p, t, s);
}
static inline void musl_ng_or(volatile int *p, int v)
{
	(void)__sync_fetch_and_or(p, v);
}
static inline int musl_ng_clz32(uint32_t x)
{
	return __builtin_clz(x);
}
static inline int musl_ng_ctz32(uint32_t x)
{
	return __builtin_ctz(x);
}
#define a_cas(p, t, s) musl_ng_cas((p), (int)(t), (int)(s))
#define a_or(p, v) musl_ng_or((p), (int)(v))
#define a_clz_32(x) musl_ng_clz32((uint32_t)(x))
#define a_ctz_32(x) musl_ng_ctz32((uint32_t)(x))

static inline uint64_t get_random_secret(void)
{
	return UINT64_C(0x517cc1b727220a95);
}

#define LOCK_OBJ_DEF static int musl_ng_lock_dummy __attribute__((__unused__)) = 0

static inline void rdlock(void) {}
static inline void wrlock(void) {}
static inline void unlock(void) {}
static inline void upgradelock(void) {}
static inline void resetlock(void) {}

extern void *musl_ng_malloc(size_t n);
extern void musl_ng_free(void *p);

#endif
