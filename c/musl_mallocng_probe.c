/* White-box probe linking directly against compiled musl v1.2.6 mallocng (meta.h, malloc.c, free.c). */
#include "musl_mallocng_shim.h"
#include "meta.h"

volatile int musl_ng_trap_active = 0;
jmp_buf musl_ng_trap_jmp;

static int sc_index_from_units(uint32_t sc_units)
{
	for (int i = 0; i < 48; i++) {
		if ((uint32_t)size_classes[i] == sc_units) {
			return i;
		}
	}
	return -1;
}

/* Exercises LIVE musl v1.2.6 get_meta() on an mmap-backed meta_area + group.
 * Returns 1 if get_meta() accepts, 0 if get_meta() traps via assert()/a_crash(). */
int musl_ng_probe_free_masks(uint32_t avail, uint32_t freed, uint32_t idx, uint32_t last_idx)
{
	if (last_idx >= 32u || idx >= 32u) {
		return 0;
	}
	void *area_raw = mmap(NULL, 4096u, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
	if (area_raw == MAP_FAILED) {
		return 0;
	}
	void *grp_raw = mmap(NULL, 4096u, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
	if (grp_raw == MAP_FAILED) {
		munmap(area_raw, 4096u);
		return 0;
	}

	if (!ctx.init_done) {
		ctx.secret = get_random_secret();
		ctx.init_done = 1;
	}
	struct meta_area *area = (struct meta_area *)area_raw;
	area->check = ctx.secret;
	area->next = NULL;
	area->nslots = 1;
	struct meta *m = &area->slots[0];
	memset(m, 0, sizeof(*m));

	struct group *g = (struct group *)grp_raw;
	memset(g, 0, 4096u);
	g->meta = m;
	g->active_idx = (unsigned char)last_idx;

	m->mem = g;
	m->avail_mask = (int)avail;
	m->freed_mask = (int)freed;
	m->last_idx = last_idx;
	m->freeable = 1;
	m->sizeclass = 0; /* 1 unit (16 B) per slot -> up to 32 slots fit well inside 4096 B */
	m->maplen = 1;

	unsigned char *p = g->storage + (size_t)idx * UNIT;
	p[-4] = 0;
	p[-3] = (unsigned char)(idx & 31u);
	*(uint16_t *)(p - 2) = (uint16_t)idx;

	int accepted = 0;
	musl_ng_trap_active = 1;
	if (setjmp(musl_ng_trap_jmp) == 0) {
		struct meta *got = get_meta(p);
		if (got == m) {
			accepted = 1;
		}
	} else {
		accepted = 0;
	}
	musl_ng_trap_active = 0;

	munmap(grp_raw, 4096u);
	munmap(area_raw, 4096u);
	return accepted;
}

/* Exercises LIVE musl v1.2.6 get_meta() slot-index & offset bounds checks (B4). */
int musl_ng_probe_slot_bounds(uint32_t idx, uint32_t last_idx, uint32_t off,
                              uint32_t sc_units, uint32_t map_units)
{
	int sc = sc_index_from_units(sc_units);
	if (sc < 0 || last_idx >= 32u || idx >= 32u || map_units == 0u || (map_units % 256u) != 0u) {
		return 0;
	}
	size_t map_pages = map_units / 256u;
	size_t alloc_bytes = (off + 2u) * UNIT;
	volatile size_t grp_bytes = map_pages * 4096u;
	if (alloc_bytes > grp_bytes) {
		grp_bytes = ((alloc_bytes + 4095u) / 4096u) * 4096u;
	}

	void *area_raw = mmap(NULL, 4096u, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
	if (area_raw == MAP_FAILED) {
		return 0;
	}
	void *grp_raw = mmap(NULL, grp_bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
	if (grp_raw == MAP_FAILED) {
		munmap(area_raw, 4096u);
		return 0;
	}

	if (!ctx.init_done) {
		ctx.secret = get_random_secret();
		ctx.init_done = 1;
	}
	struct meta_area *area = (struct meta_area *)area_raw;
	area->check = ctx.secret;
	area->next = NULL;
	area->nslots = 1;
	struct meta *m = &area->slots[0];
	memset(m, 0, sizeof(*m));

	struct group *g = (struct group *)grp_raw;
	memset(g, 0, grp_bytes);
	g->meta = m;
	g->active_idx = (unsigned char)last_idx;

	m->mem = g;
	m->avail_mask = 0;
	m->freed_mask = 0;
	m->last_idx = last_idx;
	m->freeable = 1;
	m->sizeclass = (uintptr_t)sc;
	m->maplen = map_pages;

	unsigned char *p = g->storage + (size_t)off * UNIT;
	p[-4] = 0;
	p[-3] = (unsigned char)(idx & 31u);
	*(uint16_t *)(p - 2) = (uint16_t)off;

	volatile int accepted = 0;
	musl_ng_trap_active = 1;
	if (setjmp(musl_ng_trap_jmp) == 0) {
		struct meta *got = get_meta(p);
		if (got == m) {
			accepted = 1;
		}
	} else {
		accepted = 0;
	}
	musl_ng_trap_active = 0;

	munmap(grp_raw, grp_bytes);
	munmap(area_raw, 4096u);
	return (int)accepted;
}

/* Exercises LIVE musl v1.2.6 size_classes[] and size_to_class() from meta.h + malloc.c (B5). */
int musl_ng_probe_size_class_fit(size_t req, int sc)
{
	if (sc < 0 || sc >= 48) {
		return 0;
	}
	size_t cap = (size_t)UNIT * (size_t)size_classes[sc] - (size_t)IB;
	return (req <= cap) ? 1 : 0;
}

int musl_ng_call_size_to_class(size_t req)
{
	return size_to_class(req);
}

size_t musl_ng_size_class_cap(int sc)
{
	if (sc < 0 || sc >= 48) {
		return 0;
	}
	return (size_t)UNIT * (size_t)size_classes[sc] - (size_t)IB;
}

/* End-to-end live musl_ng_malloc + musl_ng_free + double-free freed_mask trap test (B3 witness).
 * Preserves p2's header across the first free so the second free reaches get_meta()'s
 * freed_mask assertion and free.c's !(mask&self) assertion without NULL meta dereference.
 * Returns 1 if double-free was trapped cleanly by musl mallocng, 0 if double-free slipped through. */
int musl_ng_test_live_double_free_caught(void)
{
	unsigned char *p1 = (unsigned char *)musl_ng_malloc(64);
	unsigned char *p2 = (unsigned char *)musl_ng_malloc(64);
	unsigned char *p3 = (unsigned char *)musl_ng_malloc(64);
	if (!p1 || !p2 || !p3) {
		return 0;
	}
	unsigned char saved_b4 = p2[-4];
	unsigned char saved_b3 = p2[-3];
	uint16_t saved_off = *(uint16_t *)(p2 - 2);

	musl_ng_free(p2);

	/* Restore slot framing so second free resolves the real group/meta and tests freed_mask. */
	p2[-4] = saved_b4;
	p2[-3] = saved_b3;
	*(uint16_t *)(p2 - 2) = saved_off;

	volatile int trapped = 0;
	musl_ng_trap_active = 1;
	if (setjmp(musl_ng_trap_jmp) == 0) {
		musl_ng_free(p2);
		trapped = 0;
	} else {
		trapped = 1;
	}
	musl_ng_trap_active = 0;

	if (trapped) {
		musl_ng_free(p1);
		musl_ng_free(p3);
	}
	return (int)trapped;
}
