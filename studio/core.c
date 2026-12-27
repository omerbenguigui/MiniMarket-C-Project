// Integer cents and hundredths of an hour. The caller bounds all inputs.
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef int64_t Money;
API Money payroll(Money rate, Money regular, Money overtime, Money premium,
                  Money bonus) {
  return (rate * (regular * 100 + overtime * premium) + 5000) / 10000 + bonus;
}
API Money line_price(Money price, Money count, Money pair, Money threshold,
                     Money discount) {
  Money billed = pair ? count - count / 2 : count;
  return (price * billed * (count >= threshold ? 100 - discount : 100) + 50) /
         100;
}
// Differences of cumulative allocations make partial refunds sum to the exact
// charge.
API Money portion(Money total, Money start, Money count, Money units) {
  return total * (start + count) / units - total * start / units;
}
API Money trend(Money recent, Money prior, Money older) {
  Money sum = 3 * recent + 2 * prior + older;
  return (sum + (sum < 0 ? -3 : 3)) / 6;
}
