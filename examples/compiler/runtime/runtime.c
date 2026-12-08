/* The Joscript runtime (design/compiler.md, "The runtime"). Trusted: not proven.
   Calls the compiled program, prints its result or its runtime error. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t jos_main(void) __asm__("_jos_main");
extern const int64_t jos_result_type __asm__("_jos_result_type");

/* called by compiled code on a runtime error; never returns */
void jos_error(int64_t code) __asm__("_jos_error");
void jos_error(int64_t code) {
  const char *name = code == 1 ? "overflow" : code == 2 ? "division by zero" : code == 4 ? "out of memory" : "unknown error";
  fflush(stdout);
  fprintf(stderr, "runtime error: %s\n", name);
  exit((int)code);
}

int main(void) {
  uint64_t v = jos_main();
  switch (jos_result_type) {
  case 0: printf("%llu\n", (unsigned long long)(v >> 1)); break; /* a natural n is 2n+1 */
  case 1: printf("%s\n", v == 3 ? "true" : "false"); break;
  case 2: printf("()\n"); break;
  default: fprintf(stderr, "bad result type\n"); return 5;
  }
  return 0;
}
