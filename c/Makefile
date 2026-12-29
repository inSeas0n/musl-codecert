# WSL2 / Linux C11 ASan+UBSan Build & Parity Makefile for MuslCodeCert (musl v1.2.6)
CC := gcc
MUSL_DIR ?= ../third_party/musl
BUILD_DIR ?= build

SAN_FLAGS := -fsanitize=address,undefined -fno-omit-frame-pointer
HARNESS_CFLAGS := -std=c11 -O1 -g -Wall -Wextra -Werror -Werror=implicit-function-declaration $(SAN_FLAGS)
MUSL_CFLAGS := -std=c11 -O1 -g -Wall -Wextra -Werror -Werror=implicit-function-declaration \
	-Wno-parentheses -Wno-unused-parameter -Wno-sign-compare -Wno-implicit-fallthrough \
	-Wno-pointer-sign -Wno-type-limits -Wno-shift-negative-value -Wno-missing-braces $(SAN_FLAGS)
LDFLAGS := $(SAN_FLAGS) -lm

MUSL_OBJS := \
	$(BUILD_DIR)/internal.o \
	$(BUILD_DIR)/mbrtowc.o \
	$(BUILD_DIR)/mbtowc.o \
	$(BUILD_DIR)/wcrtomb.o \
	$(BUILD_DIR)/wctomb.o \
	$(BUILD_DIR)/wcsnrtombs.o \
	$(BUILD_DIR)/iconv.o \
	$(BUILD_DIR)/mallocng_malloc.o \
	$(BUILD_DIR)/mallocng_free.o \
	$(BUILD_DIR)/mallocng_probe.o \
	$(BUILD_DIR)/dn_expand.o \
	$(BUILD_DIR)/dns_parse.o

BIN := $(BUILD_DIR)/golden_vectors_parity
LDSO_SLICE := $(BUILD_DIR)/ldso_atsecure_slice.inc

.PHONY: all compile test_asan clean

all: compile

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

$(LDSO_SLICE): $(MUSL_DIR)/ldso/dynlink.c extract_ldso_slice.py | $(BUILD_DIR)
	python3 extract_ldso_slice.py "$(MUSL_DIR)/ldso/dynlink.c" "$(LDSO_SLICE)"

$(BUILD_DIR)/internal.o: $(MUSL_DIR)/src/multibyte/internal.c musl_compat_shim.h locale_impl.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_compat_shim.h -I$(MUSL_DIR)/src/multibyte -c $< -o $@

$(BUILD_DIR)/mbrtowc.o: $(MUSL_DIR)/src/multibyte/mbrtowc.c musl_compat_shim.h locale_impl.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_compat_shim.h -I$(MUSL_DIR)/src/multibyte -c $< -o $@

$(BUILD_DIR)/mbtowc.o: $(MUSL_DIR)/src/multibyte/mbtowc.c musl_compat_shim.h locale_impl.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_compat_shim.h -I$(MUSL_DIR)/src/multibyte -c $< -o $@

$(BUILD_DIR)/wcrtomb.o: $(MUSL_DIR)/src/multibyte/wcrtomb.c musl_compat_shim.h locale_impl.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_compat_shim.h -I$(MUSL_DIR)/src/multibyte -c $< -o $@

$(BUILD_DIR)/wctomb.o: $(MUSL_DIR)/src/multibyte/wctomb.c musl_compat_shim.h locale_impl.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_compat_shim.h -I$(MUSL_DIR)/src/multibyte -c $< -o $@

$(BUILD_DIR)/wcsnrtombs.o: $(MUSL_DIR)/src/multibyte/wcsnrtombs.c musl_compat_shim.h locale_impl.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_compat_shim.h -I$(MUSL_DIR)/src/multibyte -c $< -o $@

$(BUILD_DIR)/iconv.o: $(MUSL_DIR)/src/locale/iconv.c musl_compat_shim.h locale_impl.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_compat_shim.h -I$(MUSL_DIR)/src/locale -I$(MUSL_DIR)/src/multibyte -c $< -o $@

$(BUILD_DIR)/mallocng_malloc.o: $(MUSL_DIR)/src/malloc/mallocng/malloc.c $(MUSL_DIR)/src/malloc/mallocng/meta.h musl_mallocng_shim.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_mallocng_shim.h -I$(MUSL_DIR)/src/malloc/mallocng -c $< -o $@

$(BUILD_DIR)/mallocng_free.o: $(MUSL_DIR)/src/malloc/mallocng/free.c $(MUSL_DIR)/src/malloc/mallocng/meta.h musl_mallocng_shim.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_mallocng_shim.h -I$(MUSL_DIR)/src/malloc/mallocng -c $< -o $@

$(BUILD_DIR)/mallocng_probe.o: musl_mallocng_probe.c $(MUSL_DIR)/src/malloc/mallocng/meta.h musl_mallocng_shim.h | $(BUILD_DIR)
	$(CC) $(HARNESS_CFLAGS) -Wno-sign-compare -I. -I$(MUSL_DIR)/src/malloc/mallocng -c $< -o $@

$(BUILD_DIR)/dn_expand.o: $(MUSL_DIR)/src/network/dn_expand.c musl_net_shim.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_net_shim.h -I$(MUSL_DIR)/src/network -c $< -o $@

$(BUILD_DIR)/dns_parse.o: $(MUSL_DIR)/src/network/dns_parse.c musl_net_shim.h lookup.h | $(BUILD_DIR)
	$(CC) $(MUSL_CFLAGS) -I. -include musl_net_shim.h -I$(MUSL_DIR)/src/network -c $< -o $@

$(BIN): golden_vectors_parity.c $(LDSO_SLICE) $(MUSL_OBJS) | $(BUILD_DIR)
	$(CC) $(HARNESS_CFLAGS) -I. -I$(BUILD_DIR) golden_vectors_parity.c $(MUSL_OBJS) $(LDFLAGS) -o $@

compile: $(BIN)

test_asan: $(BIN)
	ASAN_OPTIONS="detect_leaks=0:abort_on_error=1:halt_on_error=1" \
	UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
	./$(BIN) --self-test --vectors ../artifacts/golden_vectors.json

clean:
	rm -rf $(BUILD_DIR)
