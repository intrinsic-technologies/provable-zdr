#include <dirent.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <unistd.h>
static int check_limits(void) {
  const struct {
    int resource;
    rlim_t value;
  } limits[] = {{RLIMIT_STACK, 16UL << 20},
                {RLIMIT_CORE, 0},
                {RLIMIT_NOFILE, 5},
                {RLIMIT_AS, 12UL << 30},
                {RLIMIT_DATA, 5UL << 30}};
  for (size_t i = 0; i < sizeof(limits) / sizeof(limits[0]); i++) {
    struct rlimit result;
    if (getrlimit(limits[i].resource, &result) ||
        result.rlim_cur != limits[i].value ||
        result.rlim_max != limits[i].value)
      return 0;
  }
  return 1;
}
static int check_fds(void) {
  DIR *dir = opendir("/proc/self/fd");
  if (!dir)
    return 0;
  struct dirent *entry;
  while ((entry = readdir(dir))) {
    if (entry->d_name[0] == '.')
      continue;
    int fd = atoi(entry->d_name);
    if (fd > 2 && fd != dirfd(dir)) {
      closedir(dir);
      return 0;
    }
  }
  return closedir(dir) == 0;
}
int main(int argc, char **argv, char **env) {
  char sys[512], mode[512];
  const char *tail[] = {"-z", "/t", "-m", "chat", "-t",
                        "0",  "-s", "1",  "-n",   "512"};
  if (argc != 12 || strcmp(argv[0], "runq") || env[0] || !check_limits() ||
      !check_fds())
    return 12;
  for (int i = 0; i < 10; i++)
    if (strcmp(argv[i + 2], tail[i]))
      return 12;
  if (!fgets(sys, sizeof(sys), stdin) || !fgets(mode, sizeof(mode), stdin) ||
      fgetc(stdin) != EOF)
    return 3;
  if (!strcmp(mode, "ok\n")) {
    fputs(sys, stdout);
    fflush(stdout);
    fputs(mode, stderr);
    return 0;
  }
  if (!strcmp(mode, "error\n"))
    return 1;
  if (!strcmp(mode, "other\n"))
    return 3;
  if (!strcmp(mode, "crash\n"))
    raise(SIGSEGV);
  if (!strcmp(mode, "late\n"))
    pause();
  if (!strcmp(mode, "long\n"))
    for (int i = 0; i < 16000; i++)
      putchar('x');
  return 0;
}
