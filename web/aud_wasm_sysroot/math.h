#ifndef AUD_WASM_MATH_H
#define AUD_WASM_MATH_H

#define HUGE_VAL (__builtin_huge_val())
#define INFINITY (__builtin_inff())
#define NAN (__builtin_nanf(""))

double fabs(double x);
double floor(double x);
double ceil(double x);
double log2(double x);

#endif
