#ifndef AUD_WASM_STDLIB_H
#define AUD_WASM_STDLIB_H

#include <stddef.h>

_Noreturn void abort(void);
void *malloc(size_t n);
void *calloc(size_t count, size_t size);
void *realloc(void *ptr, size_t n);
void free(void *ptr);

void qsort(void *base, size_t nmemb, size_t size, int (*cmp)(const void *, const void *));

double strtod(const char *s, char **endptr);
unsigned long strtoul(const char *s, char **endptr, int base);
long long strtoll(const char *s, char **endptr, int base);
unsigned long long strtoull(const char *s, char **endptr, int base);

#endif
