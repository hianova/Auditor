#ifndef AUD_WASM_STDIO_H
#define AUD_WASM_STDIO_H

#include <stdarg.h>
#include <stddef.h>

int vsnprintf(char *dst, size_t cap, const char *fmt, va_list ap);
int snprintf(char *dst, size_t cap, const char *fmt, ...) __attribute__((format(printf, 3, 4)));

#endif
