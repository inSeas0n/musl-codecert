/* Thin shim to compile unmodified musl v1.2.6 src/network/{dn_expand,dns_parse}.c
 * cleanly under WSL2 gcc ASan+UBSan without colliding with glibc libresolv. */
#ifndef MUSL_CODECERT_NET_SHIM_H
#define MUSL_CODECERT_NET_SHIM_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#define _RESOLV_H
#define LOOKUP_H

#define __dn_expand musl_dn_expand
#define dn_expand musl_dn_expand_alias
#define __dns_parse musl_dns_parse

#define weak_alias(old, new) extern __typeof(old) new __attribute__((__weak__, __alias__("musl_dn_expand")))

extern int musl_dn_expand(const unsigned char *base, const unsigned char *end,
                          const unsigned char *src, char *dest, int space);
extern int musl_dns_parse(const unsigned char *r, int rlen,
                          int (*callback)(void *, int, const void *, int, const void *, int),
                          void *ctx);

#endif
