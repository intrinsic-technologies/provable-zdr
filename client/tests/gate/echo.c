/* Native runq stand-in. Check argv, then copy the two lines to the merged pipes. */
#include <signal.h>
#include <stdio.h>
#include <unistd.h>
#include <string.h>

int main(int argc, char **argv) {
    const char *tail[] = {"-m", "chat", "-t", "0", "-s", "1", "-n", "512"};
    if (argc != 12 || strcmp(argv[0], "runq") || strcmp(argv[2], "-z")) return 2;
    for (int i = 0; i < 8; i++)
        if (strcmp(argv[i + 4], tail[i])) return 2;
    /* Catch a replay accidentally reading the guest's already-truncated model. */
    FILE *model = fopen(argv[1], "rb");
    if (!model) return 2;
    int marker = fgetc(model);
    fclose(model);
    if (marker != 'Z') return 2;
    char line[512];
    if (!fgets(line, sizeof line, stdin)) return 1;
    if (!strcmp(line, "silent\n")) return 0;
    if (!strcmp(line, "long\n")) {
        for (int i = 0; i < 65536; ++i)
            if (putchar('x') == EOF) return 1;
        return 0;
    }
    if (fputs(line, stdout) < 0 || fflush(stdout)) return 1;
    if (!fgets(line, sizeof line, stdin) || getchar() != EOF) return 1;
    if (!strcmp(line, "exit1\n")) return 1;
    if (!strcmp(line, "other\n")) return 2;
    if (!strcmp(line, "signal\n")) raise(SIGTERM);
    if (!strcmp(line, "wait\n")) pause();
    if (fputs(line, stderr) < 0) return 1;
    return 0;
}
