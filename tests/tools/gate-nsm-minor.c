// Measurement-only PID 1. Read the registered dev_t and report it on parent port 5000.
#include <fcntl.h>
#include <stdio.h>
#include <sys/mount.h>
#include <sys/statfs.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

int main(void) {
    struct { unsigned short family, reserved; unsigned port, cid; char pad[4]; }
        parent = {40, 0, 5000, 3, {0}};
    mkdir("/sys", 0700);
    if (mount("sysfs", "/sys", "sysfs", 0, 0)) goto stop;
    int fd = open("/sys/class/misc/nsm/dev", O_RDONLY);
    char dev[32];
    ssize_t n = read(fd, dev, sizeof(dev));
    int sock = socket(40, SOCK_STREAM, 0);
    struct statfs fs;
    struct stat st;
    if (n > 0 && (size_t)n < sizeof(dev) && !statfs("/", &fs) && !stat("/", &st)
        && !connect(sock, (void *)&parent, sizeof(parent))) {
        dev[n-1] = 0; // sysfs dev attribute ends with a newline.
        dprintf(sock, "%s %lx %llu %o\n", dev, (unsigned long)fs.f_type,
                (unsigned long long)fs.f_blocks * fs.f_bsize, st.st_mode & 0777);
    }
    close(sock);
stop:
    for (;;) pause();
}
