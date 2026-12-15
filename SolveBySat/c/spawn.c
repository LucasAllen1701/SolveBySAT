/*
SolveBySat/c/spawn.c: start the SAT solver without a fork (M10_PLAN 7.7, 10d-fix-3).

Lean 4.36's `IO.Process.spawn` starts a process with `fork` and `execvp`. With `vm.overcommit_memory = 0`, Linux
refuses that fork with ENOMEM once the Lean process has reserved more memory than the machine has memory and swap
(finding 3, `eval/m10/fix2/forktest.txt`). `posix_spawn` starts the child without copying the parent (glibc and musl
use `clone(CLONE_VM | CLONE_VFORK)`, macOS a system call), so nothing is charged for the parent's reserved memory.

The file is compiled by Lake with the Lean toolchain's own `clang` and flags (`buildLeanO` in `lakefile.lean`), which
see `lean/lean.h` and the compiler's built-in headers but no system C headers. So it declares the few POSIX functions it
uses itself, with each platform's constants; nothing needs to be installed. On a platform it does not know (Windows, or
any other than Linux and macOS) it builds stubs, `solve_by_sat_spawn_available` returns false, and the tactic uses
`IO.Process.spawn` (`runSolverCore` in `SolveBySat/Solver.lean`).

The functions, for Lean through `@[extern]`:
- `solve_by_sat_spawn(cmd, args, outPath, errPath)`: start `cmd` with `args` (looked up on `PATH` as `execvp` does),
  standard input from /dev/null, standard output and standard error written to the two files; return the pid;
- `solve_by_sat_try_wait(pid)`: `waitpid` without blocking; `none` while the child runs, else its exit status (128 +
  the signal when a signal ended it, as Lean's `IO.Process.Child.wait` does);
- `solve_by_sat_kill(pid, sig)`: send a signal.
Errors come back as Lean IO errors with the system's message, except a child that cannot be executed (the program is
missing or not executable), which gives Lean's own message for that case, `could not execute external process 'cmd'`.
*/
#include <lean/lean.h>

#if defined(__linux__) || defined(__APPLE__)
#define SBS_HAVE_SPAWN 1
#else
#define SBS_HAVE_SPAWN 0
#endif

#if SBS_HAVE_SPAWN

typedef int sbs_pid_t;
#if defined(__APPLE__)
typedef unsigned short sbs_mode_t;
#else
typedef unsigned int sbs_mode_t;
#endif

/* An opaque `posix_spawn_file_actions_t`: 80 bytes in glibc and musl on 64-bit Linux, a pointer on macOS. */
typedef union {
  char bytes[512];
  long double align1;
  void *align2;
} sbs_file_actions;

extern int posix_spawnp(sbs_pid_t *pid, const char *file, const void *file_actions, const void *attrp,
                        char *const argv[], char *const envp[]);
extern int posix_spawn_file_actions_init(void *file_actions);
extern int posix_spawn_file_actions_destroy(void *file_actions);
extern int posix_spawn_file_actions_addopen(void *file_actions, int fd, const char *path, int oflag, sbs_mode_t mode);
extern sbs_pid_t waitpid(sbs_pid_t pid, int *status, int options);
extern int kill(sbs_pid_t pid, int sig);
extern void *malloc(unsigned long size);
extern void free(void *p);

#if defined(__APPLE__)
extern char ***_NSGetEnviron(void);
extern int *__error(void);
#define SBS_ENVIRON (*_NSGetEnviron())
#define SBS_ERRNO (*__error())
#define SBS_O_CREAT 0x200
#define SBS_O_TRUNC 0x400
#define SBS_ELOOP 62
#define SBS_ENAMETOOLONG 63
#else
extern char **environ;
extern int *__errno_location(void);
#define SBS_ENVIRON environ
#define SBS_ERRNO (*__errno_location())
#define SBS_O_CREAT 0100
#define SBS_O_TRUNC 01000
#define SBS_ELOOP 40
#define SBS_ENAMETOOLONG 36
#endif
#define SBS_O_RDONLY 0
#define SBS_O_WRONLY 1
#define SBS_WNOHANG 1
#define SBS_EINTR 4
/* the errors of an `exec` that cannot run the program (the same numbers on Linux and macOS, but ELOOP and
   ENAMETOOLONG) */
#define SBS_ENOENT 2
#define SBS_E2BIG 7
#define SBS_ENOEXEC 8
#define SBS_EACCES 13
#define SBS_ENOTDIR 20
#define SBS_ETXTBSY 26

static int sbs_is_exec_error(int e) {
  return e == SBS_ENOENT || e == SBS_E2BIG || e == SBS_ENOEXEC || e == SBS_EACCES || e == SBS_ENOTDIR ||
         e == SBS_ETXTBSY || e == SBS_ELOOP || e == SBS_ENAMETOOLONG;
}

LEAN_EXPORT uint8_t solve_by_sat_spawn_available(lean_obj_arg unit) {
  (void)unit;
  return 1;
}

LEAN_EXPORT lean_obj_res solve_by_sat_spawn(b_lean_obj_arg cmd, b_lean_obj_arg args, b_lean_obj_arg out_path,
                                           b_lean_obj_arg err_path, lean_obj_arg world) {
  (void)world;
  size_t n = lean_array_size(args);
  char **argv = (char **)malloc((n + 2) * sizeof(char *));
  if (argv == 0) return lean_io_result_mk_error(lean_decode_io_error(12, NULL));
  argv[0] = (char *)lean_string_cstr(cmd);
  for (size_t i = 0; i < n; i++) argv[i + 1] = (char *)lean_string_cstr(lean_array_get_core(args, i));
  argv[n + 1] = 0;
  sbs_file_actions fa;
  int r = posix_spawn_file_actions_init(&fa);
  if (r != 0) {
    free(argv);
    return lean_io_result_mk_error(lean_decode_io_error(r, NULL));
  }
  r = posix_spawn_file_actions_addopen(&fa, 0, "/dev/null", SBS_O_RDONLY, 0);
  if (r == 0)
    r = posix_spawn_file_actions_addopen(&fa, 1, lean_string_cstr(out_path), SBS_O_WRONLY | SBS_O_CREAT | SBS_O_TRUNC,
                                         0600);
  if (r == 0)
    r = posix_spawn_file_actions_addopen(&fa, 2, lean_string_cstr(err_path), SBS_O_WRONLY | SBS_O_CREAT | SBS_O_TRUNC,
                                         0600);
  sbs_pid_t pid = 0;
  if (r == 0) r = posix_spawnp(&pid, lean_string_cstr(cmd), &fa, 0, argv, SBS_ENVIRON);
  posix_spawn_file_actions_destroy(&fa);
  free(argv);
  if (r != 0) {
    if (sbs_is_exec_error(r)) {
      /* Lean's own message when `execvp` fails in its child (IO.Process.spawn) */
      lean_object *s1 = lean_mk_string("could not execute external process '");
      lean_object *s2 = lean_string_append(s1, cmd);
      lean_object *s3 = lean_string_push(s2, '\'');
      return lean_io_result_mk_error(lean_mk_io_user_error(s3));
    }
    return lean_io_result_mk_error(lean_decode_io_error(r, NULL));
  }
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)pid));
}

LEAN_EXPORT lean_obj_res solve_by_sat_try_wait(uint32_t pid, lean_obj_arg world) {
  (void)world;
  int status = 0;
  sbs_pid_t r;
  do {
    r = waitpid((sbs_pid_t)pid, &status, SBS_WNOHANG);
  } while (r < 0 && SBS_ERRNO == SBS_EINTR);
  if (r < 0) return lean_io_result_mk_error(lean_decode_io_error(SBS_ERRNO, NULL));
  if (r == 0) return lean_io_result_mk_ok(lean_box(0));
  /* the traditional encoding, the same on Linux and macOS */
  uint32_t code;
  if ((status & 0x7f) == 0)
    code = (uint32_t)((status >> 8) & 0xff);
  else
    code = 128 + (uint32_t)(status & 0x7f);
  lean_object *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, lean_box_uint32(code));
  return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res solve_by_sat_kill(uint32_t pid, uint32_t sig, lean_obj_arg world) {
  (void)world;
  if (kill((sbs_pid_t)pid, (int)sig) != 0) return lean_io_result_mk_error(lean_decode_io_error(SBS_ERRNO, NULL));
  return lean_io_result_mk_ok(lean_box(0));
}

#else /* no posix_spawn here: the tactic uses IO.Process.spawn */

static lean_obj_res sbs_unsupported(void) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("solve_by_sat: posix_spawn is not available")));
}

LEAN_EXPORT uint8_t solve_by_sat_spawn_available(lean_obj_arg unit) {
  (void)unit;
  return 0;
}

LEAN_EXPORT lean_obj_res solve_by_sat_spawn(b_lean_obj_arg cmd, b_lean_obj_arg args, b_lean_obj_arg out_path,
                                           b_lean_obj_arg err_path, lean_obj_arg world) {
  (void)cmd; (void)args; (void)out_path; (void)err_path; (void)world;
  return sbs_unsupported();
}

LEAN_EXPORT lean_obj_res solve_by_sat_try_wait(uint32_t pid, lean_obj_arg world) {
  (void)pid; (void)world;
  return sbs_unsupported();
}

LEAN_EXPORT lean_obj_res solve_by_sat_kill(uint32_t pid, uint32_t sig, lean_obj_arg world) {
  (void)pid; (void)sig; (void)world;
  return sbs_unsupported();
}

#endif
