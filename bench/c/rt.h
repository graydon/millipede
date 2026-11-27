/* A freestanding runtime for the C versions of the benchmark programs: the entry point, and
   read, write and exit as raw Linux system calls on x86-64, aarch64 and riscv64. The program
   defines `int cmain(void)`, whose result is the exit status. */
typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long u64;

#if defined(__x86_64__)
#define SYS_read 0
#define SYS_write 1
static inline long sys3(long n, long a, long b, long c) {
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "0"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory");
  return r;
}
__asm__(".globl _start\n_start:\n xor %ebp,%ebp\n and $-16,%rsp\n call cmain\n mov %eax,%edi\n"
        " mov $60,%eax\n syscall\n");
#elif defined(__aarch64__)
#define SYS_read 63
#define SYS_write 64
static inline long sys3(long n, long a, long b, long c) {
  register long x8 __asm__("x8") = n;
  register long x0 __asm__("x0") = a;
  register long x1 __asm__("x1") = b;
  register long x2 __asm__("x2") = c;
  __asm__ volatile("svc 0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2) : "memory");
  return x0;
}
__asm__(".globl _start\n_start:\n bl cmain\n mov x8,#93\n svc 0\n");
#elif defined(__riscv)
#define SYS_read 63
#define SYS_write 64
static inline long sys3(long n, long a, long b, long c) {
  register long a7 __asm__("a7") = n;
  register long a0 __asm__("a0") = a;
  register long a1 __asm__("a1") = b;
  register long a2 __asm__("a2") = c;
  __asm__ volatile("ecall" : "+r"(a0) : "r"(a7), "r"(a1), "r"(a2) : "memory");
  return a0;
}
__asm__(".globl _start\n_start:\n call cmain\n li a7,93\n ecall\n");
#else
#error "unsupported architecture"
#endif

static inline long sys_read(int fd, void *buf, u64 n) { return sys3(SYS_read, fd, (long)buf, (long)n); }
static inline long sys_write(int fd, const void *buf, u64 n) { return sys3(SYS_write, fd, (long)buf, (long)n); }
