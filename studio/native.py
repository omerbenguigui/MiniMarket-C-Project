import ctypes as c
import sys
from pathlib import Path

base = Path(__file__).resolve().parent
lib = c.CDLL(str(base / ("retail.dll" if sys.platform == "win32" else "retail.so")))


def function(name, count):
    f = getattr(lib, name)
    f.argtypes = [c.c_int64] * count
    f.restype = c.c_int64
    return f


payroll = function("payroll", 5)
line_price = function("line_price", 5)
portion = function("portion", 4)
trend = function("trend", 3)
