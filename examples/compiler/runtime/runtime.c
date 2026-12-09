/* The Joscript runtime (design/compiler.md, "The runtime"). Trusted: not proven.
   Calls the compiled program, prints its result or its runtime error. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include <pthread.h>

/* the compiled program: its arguments are the stack limit (it stops with out of memory rather than
   let its stack grow below it) and the heap, from its first word up to its end (it stops with out
   of memory rather than allocate past the end) */
extern uint64_t jos_main(uint64_t stack_limit, uint64_t heap, uint64_t heap_end) __asm__("_jos_main");

/* the heap's size: JOS_HEAP_MB megabytes (default 256) */
static uint64_t heap_bytes(void) {
  const char *s = getenv("JOS_HEAP_MB");
  long mb = s ? atol(s) : 256;
  if (mb <= 0) mb = 256;
  return (uint64_t)mb * 1024 * 1024;
}

/* room kept below the limit for the runtime's own calls (printing an error) */
#define MARGIN (256 * 1024)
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
  pthread_t self = pthread_self();
  uint64_t top = (uint64_t)pthread_get_stackaddr_np(self); /* the stack grows down from here */
  uint64_t size = (uint64_t)pthread_get_stacksize_np(self);
  uint64_t hb = heap_bytes();
  uint64_t *heap = malloc(hb);
  if (!heap) { fprintf(stderr, "runtime error: out of memory\n"); return 4; }
  uint64_t v = jos_main(top - size + MARGIN, (uint64_t)heap, (uint64_t)heap + hb);
  switch (jos_result_type) {
  case 0: printf("%llu\n", (unsigned long long)(v >> 1)); break; /* a natural n is 2n+1 */
  case 1: printf("%s\n", v == 3 ? "true" : "false"); break;
  case 2: printf("()\n"); break;
  default: fprintf(stderr, "bad result type\n"); return 5;
  }
  return 0;
}
