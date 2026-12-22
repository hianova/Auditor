.PHONY: all build release test setup unsetup fleet verify clean

SHELL := /bin/zsh
CC ?= clang

# Portable libz3 discovery: Z3_PREFIX > pkg-config > /opt/homebrew > /usr/local > system
ifdef Z3_PREFIX
  Z3_CFLAGS := -I$(Z3_PREFIX)/include
  Z3_LDFLAGS := -L$(Z3_PREFIX)/lib -Wl,-rpath,$(Z3_PREFIX)/lib -lz3
else ifeq ($(shell pkg-config --exists z3 2>/dev/null && echo yes),yes)
  Z3_CFLAGS := $(shell pkg-config --cflags z3)
  Z3_LDFLAGS := $(shell pkg-config --libs z3)
else ifneq ($(wildcard /opt/homebrew/include/z3.h),)
  Z3_CFLAGS := -I/opt/homebrew/include
  Z3_LDFLAGS := -L/opt/homebrew/lib -Wl,-rpath,/opt/homebrew/lib -lz3
else ifneq ($(wildcard /usr/local/include/z3.h),)
  Z3_CFLAGS := -I/usr/local/include
  Z3_LDFLAGS := -L/usr/local/lib -Wl,-rpath,/usr/local/lib -lz3
else
  Z3_CFLAGS :=
  Z3_LDFLAGS := -lz3
endif

CFLAGS := -std=c17 -O2 -Wall -Wextra -Werror -Icsrc $(Z3_CFLAGS)
LDFLAGS := $(Z3_LDFLAGS) -lpthread
TARGET_BIN := build/auditor
TEST_BIN := build/test_auditor
HDRS := csrc/auditor.h
SRCS := $(wildcard csrc/*.c)
LIB_SRCS := $(filter-out csrc/aud_cli.c,$(SRCS))

all: release

build: $(TARGET_BIN)

release: $(TARGET_BIN)

$(TARGET_BIN): $(SRCS) $(HDRS)
	@mkdir -p build
	$(CC) $(CFLAGS) $(SRCS) $(LDFLAGS) -o $(TARGET_BIN)

$(TEST_BIN): tests/test_auditor.c $(LIB_SRCS) $(HDRS)
	@mkdir -p build
	$(CC) $(CFLAGS) tests/test_auditor.c $(LIB_SRCS) $(LDFLAGS) -o $(TEST_BIN)

test: $(TEST_BIN) release
	"./$(TEST_BIN)"

setup: release
	install -d "$(HOME)/.local/bin"
	rm -f "$(HOME)/.local/bin/auditor"
	install -m 0755 "$(TARGET_BIN)" "$(HOME)/.local/bin/auditor"

unsetup:
	rm -f "$(HOME)/.local/bin/auditor"

fleet: release
	"$(TARGET_BIN)" fleet --root ..

verify: release
	"$(TARGET_BIN)" bug csrc --check-nsw --strict
	$(MAKE) test

clean:
	rm -rf build
