/*
Test/c/m10_reserve.c (10d-fix-3 step 5, testing only, at eval/m10/fix3/reserve.c until 10d-fix-4; linked into the executable `m10_spawncheck` alone, not into the
library): reserve private writable memory that is never touched, as `eval/m10/fix2/forktest.py` does, so that the
process's accountable memory (its VmData) exceeds the machine's memory and swap while almost nothing is resident.
Compiled like SolveBySat/c/spawn.c by the toolchain's clang (no system headers): mmap is declared here, with Linux's
constants.
*/
#include <lean/lean.h>

extern void *mmap(void *addr, unsigned long length, int prot, int flags, int fd, long offset);
extern int *__errno_location(void);

#define M_PROT_READ 1
#define M_PROT_WRITE 2
#define M_MAP_PRIVATE 0x02
#define M_MAP_ANONYMOUS 0x20

/* Reserve `gib` GiB; 0 on success, else the errno of mmap. */
LEAN_EXPORT uint32_t m10_reserve(uint32_t gib) {
  void *p = mmap(0, (unsigned long)gib << 30, M_PROT_READ | M_PROT_WRITE, M_MAP_PRIVATE | M_MAP_ANONYMOUS, -1, 0);
  if (p == (void *)-1) return (uint32_t)*__errno_location();
  return 0;
}
